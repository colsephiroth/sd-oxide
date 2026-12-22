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
use crate::specifier;
use sd_verified::bytes::append;
use sd_verified::hex::hexchar;
#[cfg(verus_keep_ghost)]
use sd_verified::hex::lemma_nibbles;
use sd_verified::utf8::char_len;
use std::io::Write;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Component, Path};
use vstd::prelude::*;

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

/// The decimal digits of `n`.
pub fn decimal(n: u32) -> (v: Vec<u8>)
    ensures
        1 <= v.len() <= 10,
        forall|k: int| 0 <= k < v.len() ==> b'0' <= #[trigger] v[k] <= b'9',
{
    // Ten digits hold every u32; filled from the last one.
    let mut digits: [u8; 10] = [b'0';10];
    let mut m = n;
    let mut i: usize = 10;
    while i > 0
        invariant
            i <= 10,
            forall|k: int| 0 <= k < 10 ==> b'0' <= #[trigger] digits[k] <= b'9',
        decreases i,
    {
        i -= 1;
        digits[i] = b'0' + (m % 10) as u8;
        m = m / 10;
    }
    // Without the zeros in front, but for the last digit.
    let mut start: usize = 0;
    while start < 9 && digits[start] == b'0'
        invariant
            start <= 9,
        decreases 9 - start,
    {
        start += 1;
    }
    let mut v: Vec<u8> = Vec::new();
    let mut j = start;
    while j < 10
        invariant
            start <= j <= 10,
            v.len() == j - start,
            forall|k: int| 0 <= k < 10 ==> b'0' <= #[trigger] digits[k] <= b'9',
            forall|k: int| 0 <= k < v.len() ==> b'0' <= #[trigger] v[k] <= b'9',
        decreases 10 - j,
    {
        v.push(digits[j]);
        j += 1;
    }
    v
}

/// `path_join()` of two parts: a slash between them unless the first ends
/// in one or the second starts with one, and an empty part left out.
// port: src/basic/path-util.c path_extend_internal partial
pub fn path_join(a: &[u8], b: &[u8]) -> (v: Vec<u8>)
    ensures
        a.len() > 0 && b.len() > 0 && a@[a.len() - 1] != b'/' && b@[0] != b'/' ==> v@ == a@ + seq![b'/'] + b@,
{
    let mut v: Vec<u8> = Vec::new();
    append(&mut v, a);
    if b.len() == 0 {
        return v;
    }
    if a.len() > 0 && a[a.len() - 1] != b'/' && b[0] != b'/' {
        v.push(b'/');
    }
    append(&mut v, b);
    proof {
        if a.len() > 0 && a@[a.len() - 1] != b'/' && b@[0] != b'/' {
            assert(v@ =~= a@ + seq![b'/'] + b@);
        }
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

/// No slash in `s` from `from` on.
pub open spec fn no_slash_from(s: Seq<u8>, from: int) -> bool {
    forall|k: int| from <= k < s.len() ==> s[k] != b'/'
}

/// `drop_in_file()`: the directory and the path of the drop-in `name` of
/// `unit` below `dir`. `name` is escaped (`/`, `.`, the backslash, and
/// what is not printable ASCII), so that whatever it is, the file is
/// directly in the unit's drop-in directory: nothing after the slash that
/// follows `unit_dir` is a slash. `level` is the number the file name
/// starts with, `None` for none (upstream's `UINT_MAX`). `EINVAL` for a
/// name that is empty or, escaped, longer than a file name may be.
// port: src/shared/dropin.c drop_in_file tested=dropin_differential
pub fn drop_in_file(dir: &[u8], unit: &[u8], level: Option<u32>, name: &[u8]) -> (r: Result<DropIn, i32>)
    ensures
        match r {
            Ok(d) => {
                &&& d.unit_dir.len() < d.path.len()
                &&& d.path@.subrange(0, d.unit_dir.len() as int) == d.unit_dir@
                &&& d.path@[d.unit_dir.len() as int] == b'/'
                &&& no_slash_from(d.path@, d.unit_dir.len() + 1)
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
    let unit_dir = path_join(dir, unit_d.as_slice());

    // What follows the directory and its slash.
    let mut tail: Vec<u8> = Vec::new();
    if let Some(l) = level {
        let digits = decimal(l);
        append(&mut tail, digits.as_slice());
        tail.push(b'-');
    }
    assert(no_slash_from(tail@, 0));
    let ghost prefix = tail@;
    append(&mut tail, n.as_slice());
    proof {
        assert(filename_is_valid_spec(n@));
        assert forall|k: int| 0 <= k < tail.len() implies tail@[k] != b'/' by {
            if k >= prefix.len() {
                assert(tail@[k] == n@[k - prefix.len()]);
            } else {
                assert(tail@[k] == prefix[k]);
            }
        }
    }
    let ghost named = tail@;
    tail.push(b'.');
    tail.push(b'c');
    tail.push(b'o');
    tail.push(b'n');
    tail.push(b'f');
    proof {
        assert forall|k: int| 0 <= k < tail.len() implies tail@[k] != b'/' by {
            if k < named.len() {
                assert(tail@[k] == named[k]);
            }
        }
    }

    let mut path: Vec<u8> = Vec::new();
    append(&mut path, unit_dir.as_slice());
    path.push(b'/');
    let ghost head = path@;
    append(&mut path, tail.as_slice());
    proof {
        assert(head =~= unit_dir@ + seq![b'/']);
        assert(path@ =~= unit_dir@ + seq![b'/'] + tail@);
        assert(path@.subrange(0, unit_dir.len() as int) =~= unit_dir@);
        assert forall|k: int| unit_dir.len() + 1 <= k < path.len() implies path@[k] != b'/' by {
            assert(path@[k] == tail@[k - unit_dir.len() - 1]);
        }
    }
    Ok(DropIn { unit_dir, path })
}

} // verus!

fn errno(e: &std::io::Error) -> i32 {
    e.raw_os_error().unwrap_or(5)
}

fn os(p: &[u8]) -> &Path {
    Path::new(std::ffi::OsStr::from_bytes(p))
}

/// `mkdirat_parents()` with `0755`: the directories above `path` that are
/// not there. Each new one is made and then set to exactly `0755`,
/// whatever the umask (`mkdirat_safe_internal()` calls
/// `chmod_and_chown_at()`). A path with a `..` in it or with a component
/// longer than a file name may be is refused with `ENOTDIR`
/// (`path_is_safe()`), and so is a parent that is there and is not a
/// directory. What is in the way further up is found by the
/// `mkdir()` below it.
// port: src/basic/mkdir.c mkdirat_parents_internal partial
// port: src/basic/mkdir.c mkdirat_safe_internal partial
fn mkdir_parents(path: &Path) -> Result<(), i32> {
    const ENOTDIR: i32 = 20;
    // path_is_safe(): no "..", no component longer than a file name may
    // be, and not longer than a path may be.
    let too_long = path.as_os_str().len() >= 4096 || path.components().any(|c| c.as_os_str().len() > 255);
    if too_long || path.components().any(|c| c == Component::ParentDir) {
        return Err(ENOTDIR);
    }
    let Some(parent) = path.parent() else {
        return Ok(());
    };
    if parent.as_os_str().is_empty() {
        return Ok(());
    }
    match std::fs::metadata(parent) {
        Ok(m) if m.is_dir() => return Ok(()),
        Ok(_) => return Err(ENOTDIR),
        Err(_) => {}
    }
    let mut prefix = std::path::PathBuf::new();
    for c in parent.components() {
        prefix.push(c);
        if !matches!(c, Component::Normal(_)) {
            continue;
        }
        match std::fs::DirBuilder::new().mode(0o755).create(&prefix) {
            Ok(()) => std::fs::set_permissions(&prefix, std::fs::Permissions::from_mode(0o755)).map_err(|e| errno(&e))?,
            // Whatever it is: if it is no directory, the next step says so.
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(errno(&e)),
        }
    }
    Ok(())
}

/// Sixteen hex digits that cannot be guessed, as `tempfn_random()` takes
/// them from `random_u64()`. From the kernel; if that cannot be read, from
/// the clock and the process, which is still a name of its own.
fn random_suffix() -> String {
    let mut bytes = [0u8; 8];
    let read = std::fs::File::open("/dev/urandom").and_then(|mut f| std::io::Read::read_exact(&mut f, &mut bytes));
    if read.is_err() {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let mixed = (nanos as u64) ^ (u64::from(std::process::id()) << 32);
        bytes = mixed.to_le_bytes();
    }
    format!("{:016x}", u64::from_le_bytes(bytes))
}

/// `write_string_file()` with `CREATE|ATOMIC|MKDIR_0755`: the directories
/// above, then a temporary file `.#NAME` and sixteen random hex digits
/// next to the target, made new, the text and a newline if it has none,
/// and a rename over the target. The temporary file is removed when
/// anything fails.
///
/// One step is done another way, with the same file at the end. Upstream
/// makes the temporary file for the owner alone and widens it to `0644`
/// less the umask before the rename (`fchmod_umask()`), which needs the
/// umask, and a process cannot ask for its umask without setting it.
/// Here the file is made with `0644` and the kernel takes the umask off.
/// So while it is being written, the temporary file can be read by whom
/// the finished one can be read by. A caller that writes a secret must
/// not use this.
// port: src/basic/fileio.c write_string_file_full_label partial
// port: src/basic/fileio.c write_string_file_atomic_at partial
// port: src/basic/tmpfile-util.c tempfn_random partial
fn write_string_file_atomic(path: &Path, data: &[u8]) -> Result<(), i32> {
    mkdir_parents(path)?;
    let Some(file_name) = path.file_name() else {
        return Err(21); // EISDIR, as for a path that ends in a slash.
    };
    // tempfn_build(): the name is cut, wherever that falls, to what
    // leaves room for the two bytes in front and the sixteen behind, and
    // a path too long to be one is refused before anything is made.
    const NAME_MAX: usize = 255;
    const PATH_MAX: usize = 4096;
    let name = file_name.as_bytes();
    let kept = &name[..name.len().min(NAME_MAX - 2 - 16)];
    let mut tmp_name = b".#".to_vec();
    tmp_name.extend_from_slice(kept);
    tmp_name.extend_from_slice(random_suffix().as_bytes());
    if path.as_os_str().len() - name.len() + tmp_name.len() >= PATH_MAX {
        return Err(EINVAL);
    }
    let tmp_name = std::ffi::OsString::from_vec(tmp_name);
    let tmp = path.with_file_name(tmp_name);

    let written = (|| {
        let mut f = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o644).open(&tmp).map_err(|e| errno(&e))?;
        f.write_all(data).map_err(|e| errno(&e))?;
        if data.last() != Some(&b'\n') {
            f.write_all(b"\n").map_err(|e| errno(&e))?;
        }
        f.flush().map_err(|e| errno(&e))?;
        std::fs::rename(&tmp, path).map_err(|e| errno(&e))
    })();
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    written
}

/// `write_drop_in()`: `data` as the drop-in `name` of `unit` below `dir`,
/// written so that a reader sees the old file or the new one and never a
/// part. The file gets `0644` less the umask, new directories `0755` less
/// the umask.
// port: src/shared/dropin.c write_drop_in tested=dropin_differential
pub fn write_drop_in(dir: &[u8], unit: &[u8], level: Option<u32>, name: &[u8], data: &[u8]) -> Result<(), i32> {
    let d = drop_in_file(dir, unit, level, name)?;
    write_string_file_atomic(os(&d.path), data)
}
