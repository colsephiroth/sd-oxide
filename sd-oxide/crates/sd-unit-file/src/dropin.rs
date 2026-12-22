// SPDX-License-Identifier: LGPL-2.1-or-later
//! Writing drop-ins: where a drop-in of a unit goes and what is escaped in
//! the setting it holds, ported from systemd v263's `src/shared/dropin.c`
//! (`drop_in_file()`, `write_drop_in()`), `src/core/unit.c`
//! (`unit_escape_setting()`, `unit_concat_strv()`,
//! `unit_escape_line_continuations()`) and the escapes of
//! `src/basic/escape.c` they use (`xescape()`, `cescape()`,
//! `shell_escape()`). Reading drop-ins is in `resolve.rs` and `lookup.rs`.
//!
//! Everything but [`write_drop_in`] and what it calls to reach the file
//! system sits in `verus!`. [Verus] proves that none of it panics (every
//! index in bounds, no arithmetic overflow, every loop ends) and what
//! `docs/properties/dropin.md` lists: the name of a drop-in cannot leave
//! the unit's drop-in directory, and the bytes an escape may put out.
//! That the escapes give what v263's give is compared, not proved, by
//! `tests/dropin_differential.rs`.
//!
//! Strings are bytes here. Upstream's are C strings, so a NUL byte is
//! something only this port can be handed: it is escaped like any other
//! control character and never ends a string.
//!
//! Not here: `unit_write_setting()` itself, which chooses the directory
//! from the manager's lookup paths and writes into a transient unit's file
//! while that is being made.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds.
// The other lints ask for forms Verus does not take in `verus!`.
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::needless_range_loop,
    clippy::byte_char_slices,
    clippy::assign_op_pattern,
    clippy::len_zero
)]

use crate::command::filename_is_valid;
#[cfg(verus_keep_ghost)]
use crate::command::filename_is_valid_spec;
use crate::facts;
use crate::install::{self, errno};
use crate::lookup::to_path;
use crate::path;
use crate::specifier;
use sd_verified::bytes::append;
use sd_verified::hex::hexchar;
#[cfg(verus_keep_ghost)]
use sd_verified::hex::lemma_nibbles;
use sd_verified::num::push_number;
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digit_spec, digits_spec, lemma_digits_round_trip};
use sd_verified::utf8::char_len;
use std::fs::{self, OpenOptions, Permissions};
use std::io::Write;
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use vstd::prelude::*;

const ENOSYS: i32 = 38;

verus! {

pub const EINVAL: i32 = 22;

/// How a setting is escaped beyond specifiers: the three bits of
/// `UnitWriteFlags` of which upstream allows at most one (it asserts
/// that), as the one choice they are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Escape {
    /// None of them.
    None,
    /// `UNIT_ESCAPE_EXEC_SYNTAX_ENV`: every `$` doubled, then as
    /// [`Escape::ExecSyntax`].
    ExecSyntaxEnv,
    /// `UNIT_ESCAPE_EXEC_SYNTAX`: a backslash before `"` and `\`, control
    /// characters as C escapes.
    ExecSyntax,
    /// `UNIT_ESCAPE_C`: C escapes.
    C,
}

/// Whether `c` is one of `bad`.
pub fn contains(bad: &[u8], c: u8) -> (r: bool)
    ensures
        r == bad@.contains(c),
{
    let mut i = 0;
    while i < bad.len()
        invariant
            i <= bad.len(),
            forall|k: int| 0 <= k < i ==> bad@[k] != c,
        decreases bad.len() - i,
    {
        if bad[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// What [`xescape`] lets through as it is.
pub open spec fn xescape_plain(c: u8, bad: Seq<u8>) -> bool {
    0x20 <= c < 127 && c != b'\\' && !bad.contains(c)
}

/// The bytes [`xescape`] can put out: one it lets through, or one of
/// `\xHH`.
pub open spec fn xescape_out(c: u8, bad: Seq<u8>) -> bool {
    xescape_plain(c, bad) || c == b'\\' || c == b'x' || (b'0' <= c <= b'9') || (b'a' <= c <= b'f')
}

/// `xescape()`: control characters, bytes from 127 on, the backslash and
/// every byte of `bad` become `\xHH`. Upstream's width limit is not
/// needed: `xescape()` passes none.
// port: src/basic/escape.c xescape_full partial
pub fn xescape(s: &[u8], bad: &[u8]) -> (v: Vec<u8>)
    ensures
        forall|k: int| 0 <= k < v.len() ==> xescape_out(#[trigger] v[k], bad@),
        s.len() <= v.len() <= 4 * s.len(),
{
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i <= v.len() <= 4 * i,
            forall|k: int| 0 <= k < v.len() ==> xescape_out(#[trigger] v[k], bad@),
        decreases s.len() - i,
    {
        let c = s[i];
        if c < 0x20 || c >= 127 || c == b'\\' || contains(bad, c) {
            proof {
                lemma_nibbles(c);
            }
            v.push(b'\\');
            v.push(b'x');
            v.push(hexchar(c >> 4));
            v.push(hexchar(c & 15));
        } else {
            v.push(c);
        }
        i += 1;
    }
    v
}

/// `octchar()`
// port: src/basic/hexdecoct.c octchar tested=dropin_differential
pub fn octchar(n: u8) -> (r: u8)
    ensures
        b'0' <= r <= b'7',
{
    assert(n & 7 < 8) by (bit_vector);
    b'0' + (n & 7)
}

/// `cescape_char()`: the short escapes of C, octal for the other control
/// characters and for bytes from 127 on. Adds one to four bytes.
// port: src/basic/escape.c cescape_char tested=dropin_differential
pub fn cescape_char(c: u8, out: &mut Vec<u8>)
    ensures
        old(out).len() < final(out).len() <= old(out).len() + 4,
        final(out)@.subrange(0, old(out).len() as int) == old(out)@,
        forall|k: int| old(out).len() <= k < final(out).len() ==> 0x20 <= #[trigger] final(out)[k] < 127,
{
    let ghost before = out@;
    let short: u8 = if c == 7 {
        b'a'
    } else if c == 8 {
        b'b'
    } else if c == 12 {
        b'f'
    } else if c == b'\n' {
        b'n'
    } else if c == b'\r' {
        b'r'
    } else if c == b'\t' {
        b't'
    } else if c == 11 {
        b'v'
    } else if c == b'\\' || c == b'"' || c == b'\'' {
        c
    } else {
        0
    };
    if short != 0 {
        out.push(b'\\');
        out.push(short);
    } else if c < 0x20 || c >= 127 {
        out.push(b'\\');
        out.push(octchar(c >> 6));
        out.push(octchar(c >> 3));
        out.push(octchar(c));
    } else {
        out.push(c);
    }
    assert(out@.subrange(0, before.len() as int) =~= before);
}

/// `cescape()`
// port: src/basic/escape.c cescape_length tested=dropin_differential
pub fn cescape(s: &[u8]) -> (v: Vec<u8>)
    ensures
        s.len() <= v.len() <= 4 * s.len(),
        forall|k: int| 0 <= k < v.len() ==> 0x20 <= #[trigger] v[k] < 127,
{
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i <= v.len() <= 4 * i,
            forall|k: int| 0 <= k < v.len() ==> 0x20 <= #[trigger] v[k] < 127,
        decreases s.len() - i,
    {
        let ghost before = v@;
        cescape_char(s[i], &mut v);
        proof {
            assert forall|k: int| 0 <= k < v.len() implies 0x20 <= #[trigger] v[k] < 127 by {
                if k < before.len() {
                    assert(v@.subrange(0, before.len() as int)[k] == before[k]);
                }
            }
        }
        i += 1;
    }
    v
}

/// `char_is_cc()`
pub fn char_is_cc(c: u8) -> (r: bool)
    ensures
        r == (c < 0x20 || c == 127),
{
    c < 0x20 || c == 127
}

/// `shell_escape()`: control characters and what is not UTF-8 as C
/// escapes, a backslash before the backslash and before every byte of
/// `bad`. Characters of more than one byte stay.
// port: src/basic/escape.c shell_escape tested=dropin_differential
// port: src/basic/escape.c strcpy_backslash_escaped tested=dropin_differential
pub fn shell_escape(s: &[u8], bad: &[u8]) -> (v: Vec<u8>)
    ensures
        s.len() <= v.len() <= 4 * s.len(),
{
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i <= v.len() <= 4 * i,
        decreases s.len() - i,
    {
        let c = s[i];
        let l = char_len(s, i);
        if char_is_cc(c) || l == 0 {
            cescape_char(c, &mut v);
            i += 1;
        } else if l == 1 {
            if c == b'\\' || contains(bad, c) {
                v.push(b'\\');
            }
            v.push(c);
            i += 1;
        } else {
            let end = i + l;
            while i < end
                invariant
                    i <= end <= s.len(),
                    i <= v.len() <= 4 * i,
                decreases end - i,
            {
                v.push(s[i]);
                i += 1;
            }
        }
    }
    v
}

/// `strreplace(s, "$", "$$")`
pub fn double_dollars(s: &[u8]) -> (v: Vec<u8>)
    ensures
        s.len() <= v.len() <= 2 * s.len(),
{
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i <= v.len() <= 2 * i,
        decreases s.len() - i,
    {
        if s[i] == b'$' {
            v.push(b'$');
        }
        v.push(s[i]);
        i += 1;
    }
    v
}

/// `unit_escape_setting()`: `s` as it has to stand in a unit file to be
/// read back as `s`. With `specifiers` (`UNIT_ESCAPE_SPECIFIERS`) every
/// `%` is doubled first; then the syntax of command lines, or C escapes,
/// or nothing, as `escape` says.
// port: src/core/unit.c unit_escape_setting tested=dropin_differential
pub fn unit_escape_setting(s: &[u8], specifiers: bool, escape: Escape) -> (v: Vec<u8>) {
    let t: Vec<u8> = if specifiers {
        specifier::escape(s)
    } else {
        sd_verified::bytes::to_vec(s)
    };
    let quote: [u8; 1] = [b'"'];
    match escape {
        Escape::None => t,
        Escape::ExecSyntaxEnv => {
            let d = double_dollars(t.as_slice());
            shell_escape(d.as_slice(), quote.as_slice())
        },
        Escape::ExecSyntax => shell_escape(t.as_slice(), quote.as_slice()),
        Escape::C => cescape(t.as_slice()),
    }
}

/// `unit_concat_strv()`: every string escaped and in double quotes, with a
/// space between them, as a command line for `ExecStart=`.
// port: src/core/unit.c unit_concat_strv tested=dropin_differential
pub fn unit_concat_strv(l: &[Vec<u8>], specifiers: bool, escape: Escape) -> (v: Vec<u8>) {
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
        decreases l.len() - i,
    {
        let p = unit_escape_setting(l[i].as_slice(), specifiers, escape);
        if i > 0 {
            v.push(b' ');
        }
        v.push(b'"');
        append(&mut v, p.as_slice());
        v.push(b'"');
        i += 1;
    }
    v
}

/// `unit_escape_line_continuations()`: a space after a backslash that
/// would otherwise end a line, or the value, and so join it with the next
/// line when the file is read. Both `\n` and `\r` end a line.
// port: src/core/unit.c unit_escape_line_continuations tested=dropin_differential
pub fn unit_escape_line_continuations(s: &[u8]) -> (v: Vec<u8>)
    ensures
        s.len() <= v.len() <= 2 * s.len() + 1,
{
    let mut v: Vec<u8> = Vec::new();
    let mut escaped = false;
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i <= v.len() <= 2 * i,
        decreases s.len() - i,
    {
        let c = s[i];
        if c == b'\n' || c == b'\r' {
            if escaped {
                v.push(b' ');
            }
            escaped = false;
        } else {
            escaped = !escaped && c == b'\\';
        }
        v.push(c);
        i += 1;
    }
    if escaped {
        v.push(b' ');
    }
    v
}

/// Where a drop-in goes.
pub struct DropIn {
    /// `DIR/UNIT.d`
    pub unit_dir: Vec<u8>,
    /// `DIR/UNIT.d/LEVEL-NAME.conf`
    pub path: Vec<u8>,
}

/// The drop-in directory of `unit` below `dir`: `DIR/UNIT.d`.
pub open spec fn unit_dir_spec(dir: Seq<u8>, unit: Seq<u8>) -> Seq<u8> {
    path::join_spec(dir, unit + seq![b'.', b'd'])
}

/// What a drop-in's file name starts with: the level in decimal and a dash,
/// or nothing.
pub open spec fn level_prefix(level: Option<u32>) -> Seq<u8> {
    match level {
        Some(l) => digits_spec(l as int, 10).push(b'-'),
        None => Seq::empty(),
    }
}

/// `s` is the name of a file in a directory, and one that a drop-in of this
/// level has: the prefix, something, and `.conf`. So it is not empty and
/// neither `.` nor `..`.
pub open spec fn is_drop_in_name(s: Seq<u8>, level: Option<u32>) -> bool {
    let conf = seq![b'.', b'c', b'o', b'n', b'f'];
    let prefix = level_prefix(level);
    &&& prefix.len() + conf.len() < s.len()
    &&& s.subrange(0, prefix.len() as int) == prefix
    &&& s.subrange(s.len() - conf.len(), s.len() as int) == conf
    &&& forall|k: int| 0 <= k < s.len() ==> s[k] != b'/' && s[k] != 0
}

/// `drop_in_file()`: the directory and the path of the drop-in `name` of
/// `unit` below `dir`. `name` is escaped (`/`, `.`, the backslash, and
/// what is not printable ASCII), so that whatever it is, the file is
/// directly in the unit's drop-in directory: what follows `unit_dir` and a
/// slash is one file name. `level` is the number the file name
/// starts with, `None` for none (upstream's `UINT_MAX`). `EINVAL` for a
/// name that is empty or, escaped, longer than a file name may be.
// port: src/shared/dropin.c drop_in_file tested=dropin_differential
pub fn drop_in_file(dir: &[u8], unit: &[u8], level: Option<u32>, name: &[u8]) -> (r: Result<DropIn, i32>)
    ensures
        match r {
            Ok(d) => {
                let n = d.unit_dir.len() as int;
                &&& d.unit_dir@ == unit_dir_spec(dir@, unit@)
                &&& n < d.path.len()
                &&& d.path@.subrange(0, n) == d.unit_dir@
                &&& d.path@[n] == b'/'
                &&& is_drop_in_name(d.path@.subrange(n + 1, d.path.len() as int), level)
            },
            Err(e) => e == EINVAL,
        },
{
    let bad: [u8; 2] = [b'/', b'.'];
    let n = xescape(name, bad.as_slice());
    if !filename_is_valid(n.as_slice()) {
        return Err(EINVAL);
    }
    let mut unit_d: Vec<u8> = Vec::new();
    append(&mut unit_d, unit);
    unit_d.push(b'.');
    unit_d.push(b'd');
    assert(unit_d@ =~= unit@ + seq![b'.', b'd']);
    let unit_dir = path::join(dir, unit_d.as_slice());

    // What follows the directory and its slash.
    let mut file: Vec<u8> = Vec::new();
    if let Some(l) = level {
        push_number(&mut file, l as u64, 10);
        file.push(b'-');
        proof {
            lemma_digits_round_trip(l as int, 10);
        }
    }
    let ghost prefix = level_prefix(level);
    assert(file@ =~= prefix);
    append(&mut file, n.as_slice());
    let conf: [u8; 5] = [b'.', b'c', b'o', b'n', b'f'];
    append(&mut file, conf.as_slice());

    let mut path: Vec<u8> = Vec::new();
    append(&mut path, unit_dir.as_slice());
    path.push(b'/');
    append(&mut path, file.as_slice());
    proof {
        assert(filename_is_valid_spec(n@));
        assert(conf@ =~= seq![b'.', b'c', b'o', b'n', b'f']);
        assert(file@ =~= prefix + n@ + conf@);
        assert(file@.subrange(0, prefix.len() as int) =~= prefix);
        assert(file@.subrange(file.len() - 5, file.len() as int) =~= conf@);
        assert forall|k: int| 0 <= k < file.len() implies file@[k] != b'/' && file@[k] != 0 by {
            if k < prefix.len() {
                assert(file@[k] == prefix[k]);
            } else if k < prefix.len() + n.len() {
                assert(file@[k] == n@[k - prefix.len()]);
                assert(xescape_out(n[k - prefix.len()], bad@));
            } else {
                assert(file@[k] == conf@[k - prefix.len() - n.len()]);
            }
        }
        assert(path@ =~= unit_dir@ + seq![b'/'] + file@);
        assert(path@.subrange(0, unit_dir.len() as int) =~= unit_dir@);
        assert(path@.subrange(unit_dir.len() + 1, path.len() as int) =~= file@);
    }
    Ok(DropIn { unit_dir, path })
}

} // verus!

/// `fchmod_umask()` for the mode 0644: the mode that a file gets which is
/// made under this umask.
fn file_mode(umask: u32) -> Permissions {
    Permissions::from_mode(0o644 & !umask)
}

/// `write_string_file()` with `CREATE|ATOMIC|MKDIR_0755`: the directories
/// above, then a temporary file `.#NAME` and sixteen random hex digits
/// next to the target, the text and a newline if it has none, and a rename
/// over the target. The temporary file is removed when anything fails after
/// it was made; if one of that name is there already, that one is not ours
/// and stays.
///
/// Until it is complete only the owner may read the temporary file. It then
/// gets `0644` less the umask, which is not always what the kernel would
/// have given it: where the directory has a default ACL the kernel leaves
/// the umask out.
///
/// The umask comes from `/proc`, which upstream does not need for it. Where
/// it cannot be read nothing is written and the error is `ENOSYS`: a guess
/// could let too many read the file, and leaving it to the owner alone would
/// go unnoticed.
// port: src/basic/fileio.c write_string_file_full_label partial
// port: src/basic/fileio.c write_string_file_atomic_at partial
// port: src/basic/fs-util.c fchmod_umask partial
// port: src/basic/tmpfile-util.c fopen_temporary_at partial
// port: src/basic/tmpfile-util.c fopen_temporary_internal partial
fn write_string_file_atomic(path: &[u8], data: &[u8]) -> Result<(), i32> {
    let mode = file_mode(facts::umask().ok_or(ENOSYS)?);
    install::mkdir_parents(path)?;
    let temporary = install::temporary_path(path)?;
    let temporary = to_path(&temporary);
    // O_CREAT|O_EXCL, which follows no symlink.
    let mut file =
        OpenOptions::new().write(true).create_new(true).mode(0o600).open(temporary).map_err(|e| errno(&e))?;
    let mut write = || {
        file.write_all(data)?;
        if data.last() != Some(&b'\n') {
            file.write_all(b"\n")?;
        }
        file.set_permissions(mode.clone())?;
        fs::rename(temporary, to_path(path))
    };
    write().map_err(|e| {
        let _ = fs::remove_file(temporary);
        errno(&e)
    })
}

/// `write_drop_in()`: `data` as the drop-in `name` of `unit` below `dir`,
/// written so that a reader sees the old file or the new one and never a
/// part. The file gets `0644` less the umask, new directories exactly
/// `0755`, whatever the umask.
///
/// Upstream also gives the file the security label the policy has for it
/// (`WRITE_STRING_FILE_LABEL`: SELinux and SMACK). That is left out: the
/// file has the label the kernel gives a new file there.
// port: src/shared/dropin.c write_drop_in tested=dropin_differential
pub fn write_drop_in(dir: &[u8], unit: &[u8], level: Option<u32>, name: &[u8], data: &[u8]) -> Result<(), i32> {
    let d = drop_in_file(dir, unit, level, name)?;
    write_string_file_atomic(&d.path, data)
}
