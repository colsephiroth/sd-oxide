// SPDX-License-Identifier: LGPL-2.1-or-later
//! The decisions of systemd v263's `src/libsystemd/sd-device/sd-device.c`
//! that need no file: what a line of a `uevent` file sets, which values a
//! property may have, what a device's name, number and id are, and how a
//! path under the device is written. [`crate::sd_device`] reads the files
//! and the links and calls these.
//!
//! Strings are bytes without a NUL, as C sees them: a caller that read a
//! file passes what is in front of its first NUL ([`c_str`]).
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics;
//! - [`property_name_is_valid`]: a name is valid exactly when it is not
//!   empty and has only letters, digits, `_` and `.`;
//!   [`property_is_valid`]: a value is valid exactly when it is empty, or
//!   UTF-8 without control characters ([`string_is_safe`]);
//! - [`lines`]: the lines are in their order, have no line end in them and
//!   leave out nothing but line ends; [`split_line`] finds the first `=`,
//!   and only a line without one has none;
//! - [`mangle_devname`]: a device node's name starts with `/dev/` and has
//!   more after it;
//! - [`parse_devnum`]: a device number has a major from 1 to 4095 and a
//!   minor of at most 1048575, and a major that is written in decimal
//!   comes out as it is, or as no device number when it is 0;
//!   [`parse_devmode`]: a mode has no bits above 07777;
//!   [`parse_ifindex`]: an interface index is above zero;
//!   [`parse_diskseq`]: a disk sequence number is above zero;
//! - [`sysname`]: the digits counted at the end are fewer than the name
//!   is long;
//! - [`c_str`] is what is in front of the first NUL, all of it;
//!   [`stripped`] is that without the `\n` and `\r` at its end, and with
//!   nothing else taken away.
//!
//! Not proved: that the values and the choice between the errno values
//! are upstream's. That is what `device_differential` tests against the
//! library of 263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds.
#![forbid(unsafe_code)]
#![allow(
    clippy::indexing_slicing,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::nonminimal_bool,
    clippy::needless_return,
    clippy::question_mark,
    clippy::len_zero,
    clippy::collapsible_match,
    clippy::single_match,
    clippy::byte_char_slices,
    clippy::manual_map,
    clippy::type_complexity,
    clippy::vec_init_then_push
)]

use sd_unit_file::command::filename_is_valid;
use sd_unit_file::parse::{parse_uid, safe_atoi, safe_atou, AtoFlags};
use sd_unit_file::path::{
    extract_filename, find_first_component, find_last_component, is_normalized, is_valid, simplify, startswith_at,
    Component,
};
#[cfg(verus_keep_ghost)]
use sd_unit_file::parse::plain_decimal;
use sd_verified::bytes::{append, bytes_eq, ends_with, push_range, to_vec};
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digits_value, lemma_digits_value_nonneg};
use sd_verified::num::number;
use sd_verified::utf8::utf8_valid;
#[cfg(verus_keep_ghost)]
use sd_verified::utf8::utf8_valid_spec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const ENOENT: i32 = 2;

pub const ENXIO: i32 = 6;

pub const EBADF: i32 = 9;

pub const ENOMEM: i32 = 12;

pub const EBUSY: i32 = 16;

pub const ENODEV: i32 = 19;

pub const ENOTDIR: i32 = 20;

pub const EINVAL: i32 = 22;

pub const EFBIG: i32 = 27;

pub const ELOOP: i32 = 40;

pub const ENOANO: i32 = 55;
/// `ERANGE`
pub const ERANGE: i32 = 34;
/// `ETOOMANYREFS`
pub const ETOOMANYREFS: i32 = 109;
pub const ENODATA: i32 = 61;

pub const EREMOTE: i32 = 66;

pub const EADDRNOTAVAIL: i32 = 99;

pub const ESTALE: i32 = 116;

/// `CHASE_MAX`: how many steps a path may take to resolve.
pub const CHASE_MAX: usize = 128;

/// `READ_VIRTUAL_BYTES_MAX`: the largest attribute that is read.
pub const READ_VIRTUAL_BYTES_MAX: u64 = 4 * 1024 * 1024 - 2;

/// `DEVNUM_MAJOR_MAX`
pub const MAJOR_MAX: u32 = 0xFFF;

/// `DEVNUM_MINOR_MAX`
pub const MINOR_MAX: u32 = 0xF_FFFF;

// ---------------------------------------------------------------------------
// Strings.
// ---------------------------------------------------------------------------
/// Whether C takes the first `n` bytes of `s` for the string in it: none
/// of them is NUL, and the next one is, if there is one.
pub open spec fn c_str_ends(s: Seq<u8>, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& forall|k: int| 0 <= k < n ==> s[k] != 0
    &&& n < s.len() ==> s[n] == 0
}

/// `NEWLINE`
pub open spec fn line_end(c: u8) -> bool {
    c == b'\n' || c == b'\r'
}

/// What C takes for the string in a buffer: the bytes in front of the
/// first NUL.
pub fn c_str(s: &[u8]) -> (r: &[u8])
    ensures
        r@ == s@.subrange(0, r.len() as int),
        c_str_ends(s@, r.len() as int),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|k: int| 0 <= k < i ==> s[k] != 0,
        decreases s.len() - i,
    {
        if s[i] == 0 {
            return slice_subrange(s, 0, i);
        }
        i += 1;
    }
    assert(s@ =~= s@.subrange(0, s.len() as int));
    s
}

/// `delete_trailing_chars(s, NEWLINE)` on what C takes for the string in
/// `s`: the attribute's value as a string, without the line ends after
/// it.
// port: src/basic/string-util.c delete_trailing_chars partial
pub fn stripped(s: &[u8]) -> (r: &[u8])
    ensures
        r@ == s@.subrange(0, r.len() as int),
        r.len() > 0 ==> !line_end(r[r.len() - 1]),
        exists|n: int| #[trigger]
            c_str_ends(s@, n) && r.len() <= n && forall|k: int|
                r.len() <= k < n ==> #[trigger] line_end(s[k]),
{
    let c = c_str(s);
    let mut n: usize = c.len();
    while n > 0 && (c[n - 1] == b'\n' || c[n - 1] == b'\r')
        invariant
            n <= c.len(),
            c@ == s@.subrange(0, c.len() as int),
            c_str_ends(s@, c.len() as int),
            forall|k: int| n <= k < c.len() ==> #[trigger] line_end(s[k]),
        decreases n,
    {
        assert(c@[n - 1] == s@[n - 1]);
        n -= 1;
    }
    let r = slice_subrange(c, 0, n);
    assert(r@ =~= s@.subrange(0, n as int));
    r
}

/// Where `needle` first is in `hay`.
pub fn find(hay: &[u8], needle: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i + needle.len() <= hay.len(),
{
    if needle.len() > hay.len() {
        return None;
    }
    let last = hay.len() - needle.len();
    let mut i: usize = 0;
    while i <= last
        invariant
            last + needle.len() == hay.len(),
        decreases last + 1 - i,
    {
        if bytes_eq(slice_subrange(hay, i, i + needle.len()), needle) {
            return Some(i);
        }
        if i == last {
            return None;
        }
        i += 1;
    }
    None
}

/// A byte that `string_is_safe()` lets through.
pub open spec fn safe_char(c: u8, newlines: bool) -> bool {
    c >= b' ' && c != 0x7f || c == b'\n' && newlines
}

/// `string_is_safe()` with `STRING_ALLOW_BACKSLASHES`,
/// `STRING_ALLOW_QUOTES` and `STRING_ALLOW_GLOBS`, which both callers
/// here pass: valid UTF-8 without control characters. `empty` is
/// `STRING_ALLOW_EMPTY`, `newlines` is `STRING_ALLOW_NEWLINES`.
// port: src/basic/string-util.c string_is_safe partial
pub fn string_is_safe(s: &[u8], empty: bool, newlines: bool) -> (r: bool)
    ensures
        r == if s.len() == 0 {
            empty
        } else {
            utf8_valid_spec(s@, 0) && forall|k: int| 0 <= k < s.len() ==> #[trigger] safe_char(s[k], newlines)
        },
{
    if s.len() == 0 {
        return empty;
    }
    if !utf8_valid(s) {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] safe_char(s[k], newlines),
        decreases s.len() - i,
    {
        let c = s[i];
        if (c < b' ' && c != b'\n') || c == 0x7f {
            assert(!safe_char(s[i as int], newlines));
            return false;
        }
        if c == b'\n' && !newlines {
            assert(!safe_char(s[i as int], newlines));
            return false;
        }
        i += 1;
    }
    true
}

/// A byte that the name of a property may have.
pub open spec fn name_char(c: u8) -> bool {
    b'a' <= c <= b'z' || b'A' <= c <= b'Z' || b'0' <= c <= b'9' || c == b'_' || c == b'.'
}

/// What the name of a property is: not empty, and of [`name_char`]s.
pub open spec fn property_name_spec(name: Seq<u8>) -> bool {
    name.len() > 0 && forall|k: int| 0 <= k < name.len() ==> #[trigger] name_char(name[k])
}

/// `device_property_name_is_valid()`: letters, digits, `_` and `.`, and at
/// least one.
// port: src/libsystemd/sd-device/sd-device.c device_property_name_is_valid tested=device_differential
pub fn property_name_is_valid(name: &[u8]) -> (r: bool)
    ensures
        r == property_name_spec(name@),
{
    if name.len() == 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < name.len()
        invariant
            i <= name.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] name_char(name[k]),
        decreases name.len() - i,
    {
        let c = name[i];
        let ok = (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') || c == b'_' || c
            == b'.';
        if !ok {
            assert(!name_char(name[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

/// `property_is_valid()`: a valid name, and a value that is empty (which
/// removes the property) or safe to write into the database.
// port: src/libsystemd/sd-device/sd-device.c property_is_valid tested=device_differential
pub fn property_is_valid(key: &[u8], value: &[u8]) -> (r: bool)
    ensures
        r == (property_name_spec(key@) && (value.len() == 0 || utf8_valid_spec(value@, 0) && forall|k: int|
            0 <= k < value.len() ==> #[trigger] safe_char(value[k], false))),
{
    if !property_name_is_valid(key) {
        return false;
    }
    if value.len() == 0 {
        return true;
    }
    string_is_safe(value, false, false)
}

// ---------------------------------------------------------------------------
// Paths.
// ---------------------------------------------------------------------------
/// `path_join(a, b)` for a non-empty `a`: one slash between the two,
/// whatever `a` ends and `b` starts with. With an empty `b`, `a` as it
/// is.
// port: src/basic/path-util.c path_extend_internal partial
pub fn path_join(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    ensures
        r.len() >= a.len(),
{
    let mut out = to_vec(a);
    if b.len() == 0 {
        return out;
    }
    let mut i: usize = 0;
    while i < b.len() && b[i] == b'/'
        invariant
            i <= b.len(),
        decreases b.len() - i,
    {
        i += 1;
    }
    if a.len() == 0 || a[a.len() - 1] != b'/' {
        out.push(b'/');
    }
    push_range(&mut out, b, i, b.len());
    out
}

/// `path_startswith(path, prefix)`: what is left of `path` after the
/// components of `prefix`.
pub fn path_startswith<'a>(path: &'a [u8], prefix: &[u8]) -> (r: Option<&'a [u8]>)
    ensures
        r matches Some(rest) ==> rest.len() <= path.len(),
{
    match startswith_at(path, prefix) {
        Some(i) => Some(slice_subrange(path, i, path.len())),
        None => None,
    }
}

/// How far two paths are the same.
pub enum Common {
    /// All of `from` is in `to`: what `to` has more, or `.`.
    Same(Vec<u8>),
    /// `from` has a component that `to` lacks: where `from` goes on after
    /// it, and where the rest of `to` starts.
    Differ { from_next: usize, to_start: usize },
}

fn common(from: &[u8], to: &[u8]) -> (r: Result<Common, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
        r matches Ok(Common::Differ { from_next, to_start }) ==> from_next <= from.len() && to_start <= to.len(),
{
    let mut f: usize = 0;
    let mut t: usize = 0;
    while f <= from.len()
        invariant
            t <= to.len(),
        decreases from.len() + 1 - f,
    {
        let cf = find_first_component(from, f, true);
        let ct = find_first_component(to, t, true);
        match cf {
            Component::Invalid => return Err(EINVAL),
            Component::End { next: _ } => {
                match ct {
                    Component::Invalid => return Err(EINVAL),
                    Component::End { next: _ } => {
                        let mut out = Vec::new();
                        out.push(b'.');
                        return Ok(Common::Same(out));
                    },
                    Component::Found { start, len: _, next: _ } => {
                        let out = simplify(slice_subrange(to, start, to.len()));
                        if !is_valid(out.as_slice()) {
                            return Err(EINVAL);
                        }
                        return Ok(Common::Same(out));
                    },
                }
            },
            Component::Found { start: fs, len: fl, next: fnext } => {
                match ct {
                    Component::Invalid => return Err(EINVAL),
                    Component::End { next: _ } => {
                        return Ok(Common::Differ { from_next: fnext, to_start: to.len() });
                    },
                    Component::Found { start: ts, len: tl, next: tnext } => {
                        if fl != tl || !bytes_eq(slice_subrange(from, fs, fs + fl), slice_subrange(to, ts, ts + tl)) {
                            return Ok(Common::Differ { from_next: fnext, to_start: ts });
                        }
                        if fnext <= f {
                            return Err(EINVAL);
                        }
                        f = fnext;
                        t = tnext;
                    },
                }
            },
        }
    }
    Err(EINVAL)
}

/// `path_make_relative()`: how to get from the directory `from` to `to`,
/// both absolute. `.` when they are the same.
// port: src/basic/path-util.c path_make_relative tested=device_differential
pub fn make_relative(from: &[u8], to: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if from.len() == 0 || from[0] != b'/' || to.len() == 0 || to[0] != b'/' {
        return Err(EINVAL);
    }
    let (mut f, t_start) = match common(from, to) {
        Err(e) => return Err(e),
        Ok(Common::Same(out)) => return Ok(out),
        Ok(Common::Differ { from_next, to_start }) => (from_next, to_start),
    };
    // `from` has components that `to` lacks: one `..` for each.
    let mut parents: usize = 1;
    let mut more = true;
    while more
        invariant
            f <= from.len(),
            1 <= parents,
        decreases from.len() - f, more as int,
    {
        match find_first_component(from, f, false) {
            Component::Invalid => return Err(EINVAL),
            Component::End { next: _ } => {
                more = false;
            },
            Component::Found { start: _, len: _, next } => {
                // No path has that many components.
                if next <= f || parents == usize::MAX {
                    return Err(EINVAL);
                }
                f = next;
                parents += 1;
            },
        }
    }
    let rest = slice_subrange(to, t_start, to.len());
    if rest.len() == 0 && parents > 4096 / 3 {
        return Err(EINVAL);
    }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < parents
        invariant
            k <= parents,
        decreases parents - k,
    {
        if k > 0 {
            out.push(b'/');
        }
        out.push(b'.');
        out.push(b'.');
        k += 1;
    }
    if rest.len() == 0 {
        return Ok(out);
    }
    out.push(b'/');
    append(&mut out, rest);
    let out = simplify(out.as_slice());
    if !is_valid(out.as_slice()) {
        return Err(EINVAL);
    }
    Ok(out)
}

/// The key of an attribute in the cache, which is the same for two paths
/// exactly when `path_compare()` takes them for the same: both are
/// absolute or both are not, and they have the same components. Repeated
/// slashes, slashes at the end and `.` make no difference. `..` is a
/// component like any other, also at the start of an absolute path, where
/// [`simplify`] would drop it. From a component on that is longer than a
/// name may be, the paths are compared as they are written.
pub fn cache_key(path: &[u8]) -> (r: Vec<u8>)
    ensures
        r.len() > 0 && r[0] == b'/' <==> path.len() > 0 && path[0] == b'/',
{
    let mut out: Vec<u8> = Vec::new();
    let absolute = path.len() > 0 && path[0] == b'/';
    if absolute {
        out.push(b'/');
    }
    let mut at: usize = 0;
    while at < path.len()
        invariant
            at <= path.len(),
            absolute == (path.len() > 0 && path[0] == b'/'),
            absolute ==> out.len() > 0 && out[0] == b'/',
            !absolute && at > 0 ==> out.len() > 0 && out[0] != b'/',
            !absolute && at == 0 ==> out.len() == 0,
        decreases path.len() - at,
    {
        let (start, end, next) = match find_first_component(path, at, true) {
            Component::End { next: _ } => return out,
            Component::Invalid => (at, path.len(), path.len()),
            Component::Found { start, len, next } => (start, start + len, next),
        };
        if at > 0 {
            out.push(b'/');
        }
        push_range(&mut out, path, start, end);
        at = next;
    }
    out
}

// ---------------------------------------------------------------------------
// The values of a uevent file.
// ---------------------------------------------------------------------------
/// Whether the byte at `i` is in one of the lines.
pub open spec fn in_a_line(lines: Seq<(usize, usize)>, i: int) -> bool {
    exists|k: int| 0 <= k < lines.len() && (#[trigger] lines[k]).0 <= i < lines[k].1
}

/// The lines of a uevent file: `strv_split_newlines_full()` with
/// `EXTRACT_RETAIN_ESCAPE`, which is what stands between `\n` and `\r`
/// characters, empty lines left out. Each is given as where it starts and
/// ends in `s`.
// port: src/basic/strv.c strv_split_newlines_full partial
pub fn lines(s: &[u8]) -> (r: Vec<(usize, usize)>)
    ensures
        forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]).0 < r[k].1 <= s.len(),
        forall|j: int, k: int| 0 <= j < k < r.len() ==> (#[trigger] r[j]).1 < (#[trigger] r[k]).0,
        forall|i: int| 0 <= i < s.len() ==> #[trigger] in_a_line(r@, i) == !line_end(s[i]),
{
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    let mut start: usize = 0;
    while i < s.len()
        invariant
            start <= i <= s.len(),
            forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).0 < out[k].1 < start,
            forall|j: int, k: int| 0 <= j < k < out.len() ==> (#[trigger] out[j]).1 < (#[trigger] out[k]).0,
            forall|k: int| 0 <= k < start ==> #[trigger] in_a_line(out@, k) == !line_end(s[k]),
            forall|k: int| start <= k < i ==> !line_end(#[trigger] s[k]),
        decreases s.len() - i,
    {
        if s[i] == b'\n' || s[i] == b'\r' {
            if start < i {
                push_line(&mut out, start, i);
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < s.len() {
        push_line(&mut out, start, s.len());
    }
    out
}

/// Adds a line after all the others.
fn push_line(out: &mut Vec<(usize, usize)>, start: usize, end: usize)
    requires
        start < end,
        forall|k: int| 0 <= k < old(out).len() ==> (#[trigger] old(out)[k]).1 < start,
    ensures
        final(out)@ == old(out)@.push((start, end)),
        forall|i: int| #[trigger] in_a_line(final(out)@, i) == (in_a_line(old(out)@, i) || start <= i < end),
{
    let ghost before = out@;
    out.push((start, end));
    assert forall|i: int| #[trigger] in_a_line(out@, i) == (in_a_line(before, i) || start <= i < end) by {
        if in_a_line(before, i) {
            let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]).0 <= i < before[k].1;
            assert(out@[k] == before[k]);
        }
        if start <= i < end {
            assert(out@[before.len() as int] == (start, end));
        }
        if in_a_line(out@, i) {
            let k = choose|k: int| 0 <= k < out@.len() && (#[trigger] out@[k]).0 <= i < out@[k].1;
            if k < before.len() {
                assert(before[k] == out@[k]);
            }
        }
    }
}

/// What a key of a uevent file is to the device.
#[derive(Clone, Copy)]
pub enum Key {
    Subsystem,
    Devtype,
    Ifindex,
    Devname,
    Devuid,
    Devgid,
    Devmode,
    Diskseq,
    Driver,
    Major,
    Minor,
    /// A property and nothing else.
    Other,
}

/// The dispatch of `handle_uevent_line()`.
// port: src/libsystemd/sd-device/sd-device.c handle_uevent_line tested=device_differential
pub fn uevent_key(key: &[u8]) -> (r: Key) {
    if bytes_eq(key, &[b'S', b'U', b'B', b'S', b'Y', b'S', b'T', b'E', b'M']) {
        Key::Subsystem
    } else if bytes_eq(key, &[b'D', b'E', b'V', b'T', b'Y', b'P', b'E']) {
        Key::Devtype
    } else if bytes_eq(key, &[b'I', b'F', b'I', b'N', b'D', b'E', b'X']) {
        Key::Ifindex
    } else if bytes_eq(key, &[b'D', b'E', b'V', b'N', b'A', b'M', b'E']) {
        Key::Devname
    } else if bytes_eq(key, &[b'D', b'E', b'V', b'U', b'I', b'D']) {
        Key::Devuid
    } else if bytes_eq(key, &[b'D', b'E', b'V', b'G', b'I', b'D']) {
        Key::Devgid
    } else if bytes_eq(key, &[b'D', b'E', b'V', b'M', b'O', b'D', b'E']) {
        Key::Devmode
    } else if bytes_eq(key, &[b'D', b'I', b'S', b'K', b'S', b'E', b'Q']) {
        Key::Diskseq
    } else if bytes_eq(key, &[b'D', b'R', b'I', b'V', b'E', b'R']) {
        Key::Driver
    } else if bytes_eq(key, &[b'M', b'A', b'J', b'O', b'R']) {
        Key::Major
    } else if bytes_eq(key, &[b'M', b'I', b'N', b'O', b'R']) {
        Key::Minor
    } else {
        Key::Other
    }
}

/// Where the first `=` of a uevent line is. A line without one is ignored.
pub fn split_line(line: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < line.len() && line[i as int] == b'=' && forall|k: int|
            0 <= k < i ==> line[k] != b'=',
        r is None ==> forall|k: int| 0 <= k < line.len() ==> line[k] != b'=',
{
    let mut i: usize = 0;
    while i < line.len()
        invariant
            i <= line.len(),
            forall|k: int| 0 <= k < i ==> line[k] != b'=',
        decreases line.len() - i,
    {
        if line[i] == b'=' {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn plain() -> (f: AtoFlags) {
    AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false }
}

/// `mangle_devname()`: the device node of a `DEVNAME=`, which is a path
/// under `/dev` or relative to it.
// port: src/libsystemd/sd-device/sd-device.c mangle_devname tested=device_differential
pub fn mangle_devname(p: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
        r matches Ok(v) ==> v.len() > 5 && v[0] == b'/' && v[1] == b'd' && v[2] == b'e' && v[3] == b'v' && v[4]
            == b'/',
{
    let dev = [b'/', b'd', b'e', b'v', b'/'];
    if !is_normalized(p) || p.len() == 0 || p[p.len() - 1] == b'/' {
        return Err(EINVAL);
    }
    if p[0] == b'/' {
        match startswith_at(p, &dev) {
            None => return Err(EINVAL),
            Some(i) => {
                if i >= p.len() {
                    return Err(EINVAL);
                }
            },
        }
        if p.len() <= 5 || p[1] != b'd' || p[2] != b'e' || p[3] != b'v' || p[4] != b'/' {
            // A normalized path under /dev starts with these bytes.
            return Err(EINVAL);
        }
        return Ok(to_vec(p));
    }
    let mut out = to_vec(&dev);
    append(&mut out, p);
    Ok(out)
}

/// `device_set_devmode()`: the mode of the device node.
// port: src/libsystemd/sd-device/sd-device.c device_set_devmode partial
pub fn parse_devmode(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r matches Ok(m) ==> m <= 0o7777,
{
    match safe_atou(s, 0, &plain(), 0xFFFF_FFFF) {
        Err(e) => Err(e),
        Ok(v) => {
            if v > 0o7777 {
                Err(EINVAL)
            } else {
                Ok(v as u32)
            }
        },
    }
}

/// `device_set_devnum()`: major and minor of a device node. `Ok(None)`
/// for major 0, which is no device node and sets nothing.
// port: src/libsystemd/sd-device/sd-device.c device_set_devnum tested=device_differential
pub fn parse_devnum(major: &[u8], minor: Option<&[u8]>) -> (r: Result<Option<(u32, u32)>, i32>)
    ensures
        r matches Ok(Some((maj, min))) ==> 1 <= maj <= MAJOR_MAX && min <= MINOR_MAX,
        plain_decimal(major@) ==> {
            let v = digits_value(major@, 0, major.len() as int, 10);
            &&& v == 0 <==> r == Ok::<Option<(u32, u32)>, i32>(None)
            &&& r matches Ok(Some((maj, _))) ==> maj == v
            &&& 1 <= v <= MAJOR_MAX && minor is None ==> r == Ok::<Option<(u32, u32)>, i32>(Some((v as u32, 0u32)))
        },
{
    proof {
        lemma_digits_value_nonneg(major@, 0, major.len() as int, 10);
    }
    let maj = match safe_atou(major, 0, &plain(), 0xFFFF_FFFF) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    if maj == 0 {
        return Ok(None);
    }
    if maj > MAJOR_MAX as u64 {
        return Err(EINVAL);
    }
    let mut min: u64 = 0;
    match minor {
        None => {},
        Some(m) => {
            min = match safe_atou(m, 0, &plain(), 0xFFFF_FFFF) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            if min > MINOR_MAX as u64 {
                return Err(EINVAL);
            }
        },
    }
    Ok(Some((maj as u32, min as u32)))
}

/// `device_set_diskseq()`
// port: src/libsystemd/sd-device/sd-device.c device_set_diskseq tested=device_differential
pub fn parse_diskseq(s: &[u8]) -> (r: Result<u64, i32>)
    ensures
        r matches Ok(v) ==> v > 0,
{
    match safe_atou(s, 0, &plain(), u64::MAX) {
        Err(e) => Err(e),
        Ok(v) => {
            if v == 0 {
                Err(EINVAL)
            } else {
                Ok(v)
            }
        },
    }
}

/// `parse_ifindex()`
// port: src/basic/parse-util.c parse_ifindex tested=device_differential
pub fn parse_ifindex(s: &[u8]) -> (r: Result<i32, i32>)
    ensures
        r matches Ok(v) ==> v > 0,
{
    match safe_atoi(s, -0x8000_0000, 0x7FFF_FFFF) {
        Err(e) => Err(e),
        Ok(v) => {
            if v <= 0 {
                Err(EINVAL)
            } else {
                Ok(v as i32)
            }
        },
    }
}

/// `device_set_devuid()` and `device_set_devgid()`: the owner of the
/// device node.
// port: src/libsystemd/sd-device/device-private.c device_set_devuid partial
// port: src/libsystemd/sd-device/device-private.c device_set_devgid partial
pub fn parse_devid(s: &[u8]) -> (r: Result<u32, i32>) {
    parse_uid(s)
}

// ---------------------------------------------------------------------------
// Names.
// ---------------------------------------------------------------------------
/// `device_set_sysname_and_sysnum()`: the device's name, which is the
/// last component of its path with `/` for each `!`, and how many of its
/// last characters are its number: the digits at its end, none when it
/// is digits only.
// port: src/libsystemd/sd-device/sd-device.c device_set_sysname_and_sysnum tested=device_differential
pub fn sysname(devpath: &[u8]) -> (r: Result<(Vec<u8>, usize), i32>)
    ensures
        r matches Ok((name, digits)) ==> name.len() > 0 && digits < name.len(),
{
    let (start, len) = match extract_filename(devpath) {
        Err(e) => return Err(e),
        Ok(range) => range,
    };
    if start + len < devpath.len() {
        // O_DIRECTORY: a slash, or a slash and a dot, after the name.
        return Err(EINVAL);
    }
    let mut name: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            start + len <= devpath.len(),
            name.len() == i,
        decreases len - i,
    {
        let c = devpath[start + i];
        name.push(if c == b'!' { b'/' } else { c });
        i += 1;
    }
    let mut n: usize = 0;
    while n < name.len() && b'0' <= name[name.len() - 1 - n] && name[name.len() - 1 - n] <= b'9'
        invariant
            n <= name.len(),
        decreases name.len() - n,
    {
        n += 1;
    }
    if n == name.len() {
        n = 0;
    }
    Ok((name, n))
}

/// The last component of a device path as it is, for the device id:
/// `path_extract_filename()`, with `EINVAL` for a path that names a
/// directory.
pub fn devpath_filename(devpath: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Ok(name) ==> name.len() > 0,
{
    let (start, len) = match extract_filename(devpath) {
        Err(e) => return Err(e),
        Ok(range) => range,
    };
    if start + len < devpath.len() {
        return Err(EINVAL);
    }
    Ok(to_vec(slice_subrange(devpath, start, start + len)))
}

/// Whether a device path is a driver's: it has a `/drivers/` in it or
/// ends in `/drivers`. Where that starts.
pub fn drivers_at(devpath: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= devpath.len(),
{
    let inner = [b'/', b'd', b'r', b'i', b'v', b'e', b'r', b's', b'/'];
    let end = [b'/', b'd', b'r', b'i', b'v', b'e', b'r', b's'];
    match find(devpath, &inner) {
        Some(i) => Some(i),
        None => {
            if ends_with(devpath, &end) {
                Some(devpath.len() - end.len())
            } else {
                None
            }
        },
    }
}

/// `device_set_drivers_subsystem()`: the subsystem a driver belongs to,
/// which is the component in front of `drivers` in its path.
// port: src/libsystemd/sd-device/sd-device.c device_set_drivers_subsystem tested=device_differential
pub fn drivers_subsystem(devpath: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
        r matches Ok(s) ==> s.len() > 0,
{
    let at = match drivers_at(devpath) {
        None => return Err(EINVAL),
        Some(i) => i,
    };
    let head = slice_subrange(devpath, 0, at);
    match find_last_component(head, false) {
        Err(_) => Err(EINVAL),
        Ok(None) => Err(EINVAL),
        Ok(Some((start, len))) => Ok(to_vec(slice_subrange(head, start, start + len))),
    }
}

/// The subsystem of a device that has no `subsystem` link, by its path.
#[derive(Clone, Copy)]
pub enum Implicit {
    /// Under `/module/`.
    Module,
    /// A driver.
    Drivers,
    /// Under `/class/` or `/bus/`.
    Subsystem,
    None,
}

/// The implicit names of `sd_device_get_subsystem()`.
// port: src/libsystemd/sd-device/sd-device.c sd_device_get_subsystem tested=device_differential
pub fn implicit_subsystem(devpath: &[u8]) -> (r: Implicit) {
    let module = [b'/', b'm', b'o', b'd', b'u', b'l', b'e', b'/'];
    let class = [b'/', b'c', b'l', b'a', b's', b's', b'/'];
    let bus = [b'/', b'b', b'u', b's', b'/'];
    if under(devpath, &module) {
        return Implicit::Module;
    }
    if drivers_at(devpath).is_some() {
        return Implicit::Drivers;
    }
    if under(devpath, &class) || under(devpath, &bus) {
        return Implicit::Subsystem;
    }
    Implicit::None
}

/// `!isempty(path_startswith(path, prefix))`
fn under(path: &[u8], prefix: &[u8]) -> (r: bool) {
    match startswith_at(path, prefix) {
        Some(i) => i < path.len(),
        None => false,
    }
}

/// `sd_device_get_device_id()` for a device node: `b259:131072`,
/// `c254:0`.
// port: src/libsystemd/sd-device/sd-device.c sd_device_get_device_id tested=device_differential
pub fn id_of_devnum(block: bool, major: u32, minor: u32) -> (r: Vec<u8>) {
    let mut out: Vec<u8> = Vec::new();
    out.push(if block { b'b' } else { b'c' });
    let maj = number(major as u64, 10);
    append(&mut out, maj.as_slice());
    out.push(b':');
    let min = number(minor as u64, 10);
    append(&mut out, min.as_slice());
    out
}

/// The id of a network interface: `n3`.
pub fn id_of_ifindex(ifindex: i32) -> (r: Vec<u8>)
    requires
        ifindex > 0,
{
    let mut out: Vec<u8> = Vec::new();
    out.push(b'n');
    let n = number(ifindex as u64, 10);
    append(&mut out, n.as_slice());
    out
}

/// The id of any other device: `+pci:0000:00:1f.2`, and for a driver
/// `+drivers:pci:ahci`.
pub fn id_of_name(driver_subsystem: Option<&[u8]>, subsystem: &[u8], name: &[u8]) -> (r: Vec<u8>) {
    let mut out: Vec<u8> = Vec::new();
    out.push(b'+');
    match driver_subsystem {
        Some(d) => {
            append(&mut out, &[b'd', b'r', b'i', b'v', b'e', b'r', b's', b':']);
            append(&mut out, d);
        },
        None => {
            append(&mut out, subsystem);
        },
    }
    out.push(b':');
    append(&mut out, name);
    out
}

/// The last check of `sd_device_get_device_id()`: an id is a file name,
/// since the database keeps a file under it.
pub fn id_checked(id: Vec<u8>) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if filename_is_valid(id.as_slice()) {
        Ok(id)
    } else {
        Err(EINVAL)
    }
}

// ---------------------------------------------------------------------------
// The udev database.
// ---------------------------------------------------------------------------
/// One entry of a database file: the character before the colon, and
/// where its value starts and ends.
#[derive(Clone, Copy)]
pub struct DbLine {
    pub key: u8,
    pub start: usize,
    pub end: usize,
}

/// What ends an entry: a newline, a carriage return or a NUL.
pub open spec fn db_line_end(c: u8) -> bool {
    c == b'\n' || c == b'\r' || c == 0
}

/// `strchr(NEWLINE, c)`: true for the two line ends, and for a NUL, which
/// `strchr()` finds at the end of the string it searches.
fn ends_line(c: u8) -> (r: bool)
    ensures
        r == db_line_end(c),
{
    c == b'\n' || c == b'\r' || c == 0
}

/// The entries of a database file under `/run/udev/data`, as
/// `device_read_db_internal_filename()` walks it: one character, a colon,
/// and a value up to the end of the line. A line whose second character
/// is no colon is skipped. The first character after the colon belongs
/// to the value whatever it is, so `E:` and an end of line is an entry
/// whose value starts with that line end and goes on to the next one. An
/// entry at the end of the file with no line end after it is not one.
// port: src/libsystemd/sd-device/sd-device.c device_read_db_internal_filename partial
pub fn db_lines(db: &[u8]) -> (r: Vec<DbLine>)
    ensures
        forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]).start < r[k].end < db.len(),
        forall|k: int| 0 <= k < r.len() ==> db_line_end(db[(#[trigger] r[k]).end as int]),
        forall|k: int, j: int|
            0 <= k < r.len() && (#[trigger] r[k]).start < j < r[k].end ==> !db_line_end(#[trigger] db[j]),
{
    let mut out: Vec<DbLine> = Vec::new();
    // 0: before a key, 1: after it, 2: before a value, 3: in one, 4: in a
    // line that is skipped.
    let mut state: u8 = 0;
    let mut key: u8 = 0;
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i < db.len()
        invariant
            i <= db.len(),
            state == 3 ==> start < i && forall|j: int| start < j < i ==> !db_line_end(#[trigger] db[j]),
            forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).start < out[k].end < db.len(),
            forall|k: int| 0 <= k < out.len() ==> db_line_end(db[(#[trigger] out[k]).end as int]),
            forall|k: int, j: int|
                0 <= k < out.len() && (#[trigger] out[k]).start < j < out[k].end ==> !db_line_end(#[trigger] db[j]),
        decreases db.len() - i,
    {
        let c = db[i];
        if state == 0 {
            if !ends_line(c) {
                key = c;
                state = 1;
            }
        } else if state == 1 {
            state = if c == b':' { 2 } else { 4 };
        } else if state == 2 {
            start = i;
            state = 3;
        } else if state == 3 {
            if ends_line(c) {
                out.push(DbLine { key, start, end: i });
                state = 0;
            }
        } else if ends_line(c) {
            state = 0;
        }
        i += 1;
    }
    out
}

/// A letter, a digit, `-` or `_`.
pub open spec fn tag_char(c: u8) -> bool {
    b'a' <= c && c <= b'z' || b'A' <= c && c <= b'Z' || b'0' <= c && c <= b'9' || c == b'-' || c == b'_'
}

/// `is_valid_tag()`: letters, digits, `-` and `_`, and a file name.
// port: src/libsystemd/sd-device/sd-device.c is_valid_tag tested=device_differential
pub fn is_valid_tag(tag: &[u8]) -> (r: bool)
    ensures
        r ==> tag.len() > 0 && forall|k: int| 0 <= k < tag.len() ==> tag_char(#[trigger] tag[k]),
{
    let mut i: usize = 0;
    while i < tag.len()
        invariant
            i <= tag.len(),
            forall|k: int| 0 <= k < i ==> tag_char(#[trigger] tag[k]),
        decreases tag.len() - i,
    {
        let c = tag[i];
        let ok = (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') || c == b'-' || c
            == b'_';
        if !ok {
            return false;
        }
        i += 1;
    }
    tag.len() > 0 && filename_is_valid(tag)
}

/// The time a database entry `I:` gives, in microseconds.
pub fn parse_usec(s: &[u8]) -> (r: Result<u64, i32>) {
    safe_atou(s, 0, &plain(), u64::MAX)
}

/// `set_strjoin()`: the items with `separator` between them, and around
/// them if `wrap`. Nothing for no items. Upstream leaves out empty items;
/// a tag and a device link never are empty.
// port: src/basic/hashmap.c set_strjoin partial
pub fn join(items: &[Vec<u8>], separator: u8, wrap: bool) -> (r: Vec<u8>)
    ensures
        items.len() == 0 ==> r.len() == 0,
{
    let mut out: Vec<u8> = Vec::new();
    if items.len() == 0 {
        return out;
    }
    if wrap {
        out.push(separator);
    }
    let mut i: usize = 0;
    while i < items.len()
        invariant
            i <= items.len(),
        decreases items.len() - i,
    {
        if i > 0 {
            out.push(separator);
        }
        append(&mut out, items[i].as_slice());
        i += 1;
    }
    if wrap {
        out.push(separator);
    }
    out
}

// ---------------------------------------------------------------------------
// Other names of a device.
// ---------------------------------------------------------------------------
/// `parse_devnum()` of `src/basic/devnum-util.c`: `MAJOR:MINOR` as a
/// device id has it. Major 0 is a number here; no device has it.
// port: src/basic/devnum-util.c parse_devnum tested=device_differential
pub fn parse_devnum_pair(s: &[u8]) -> (r: Result<(u32, u32), i32>)
    ensures
        r matches Ok((maj, min)) ==> maj <= MAJOR_MAX && min <= MINOR_MAX,
        // Two decimals without leading zeros, with a colon between them, are
        // those two numbers.
        forall|k: int|
            0 < k <= 21 && k < s.len() && #[trigger] s[k] == b':' && plain_decimal(s@.subrange(0, k))
                && plain_decimal(s@.subrange(k + 1, s.len() as int)) ==> r == {
                let maj = digits_value(s@.subrange(0, k), 0, k, 10);
                let min = digits_value(s@.subrange(k + 1, s.len() as int), 0, s.len() - k - 1, 10);
                if maj <= MAJOR_MAX && min <= MINOR_MAX {
                    Ok((maj as u32, min as u32))
                } else {
                    Err(ERANGE)
                }
            },
{
    let mut n: usize = 0;
    while n < s.len() && b'0' <= s[n] && s[n] <= b'9'
        invariant
            n <= s.len(),
            forall|j: int| 0 <= j < n ==> b'0' <= #[trigger] s[j] && s[j] <= b'9',
        decreases s.len() - n,
    {
        n += 1;
    }
    proof {
        // The colon of such a pair is where the digits stop.
        assert forall|k: int|
            0 < k < s.len() && #[trigger] s[k] == b':' && plain_decimal(s@.subrange(0, k)) implies k == n by {
            let major = s@.subrange(0, k);
            if n < k {
                assert(major[n as int] == s[n as int]);
            }
        }
    }
    // DECIMAL_STR_MAX(dev_t)
    if n == 0 || n > 21 || n >= s.len() || s[n] != b':' {
        return Err(EINVAL);
    }
    let maj = match safe_atou(slice_subrange(s, 0, n), 0, &plain(), 0xFFFF_FFFF) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let min = match safe_atou(slice_subrange(s, n + 1, s.len()), 0, &plain(), 0xFFFF_FFFF) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    proof {
        lemma_digits_value_nonneg(s@.subrange(0, n as int), 0, n as int, 10);
        lemma_digits_value_nonneg(s@.subrange(n + 1, s.len() as int), 0, s.len() - n - 1, 10);
    }
    if maj > MAJOR_MAX as u64 || min > MINOR_MAX as u64 {
        return Err(ERANGE);
    }
    Ok((maj as u32, min as u32))
}

/// `s` with every `from` made a `to`.
pub open spec fn replaced(s: Seq<u8>, from: u8, to: u8) -> Seq<u8> {
    Seq::new(s.len(), |i: int| if s[i] == from { to } else { s[i] })
}

/// The name of a device, which has no `!`, comes back from the name of its
/// directory: `/` made `!` and `!` made `/` again.
pub proof fn lemma_replaced_back(s: Seq<u8>, from: u8, to: u8)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] != to,
    ensures
        replaced(replaced(s, from, to), to, from) == s,
{
    assert(replaced(replaced(s, from, to), to, from) =~= s);
}

/// `string_replace_char()`
// port: src/basic/string-util.c string_replace_char tested=device_differential
pub fn replace_char(s: &[u8], from: u8, to: u8) -> (r: Vec<u8>)
    ensures
        r@ == replaced(s@, from, to),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> out[k] == (if s[k] == from { to } else { s[k] }),
        decreases s.len() - i,
    {
        out.push(if s[i] == from { to } else { s[i] });
        i += 1;
    }
    assert(out@ =~= replaced(s@, from, to));
    out
}

/// The two parts of `A:B` at the first colon, where `B` is not empty.
pub fn split_colon(s: &[u8]) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((a, b)) ==> {
            &&& b == a + 1 && b < s.len()
            &&& s[a as int] == b':'
            &&& forall|k: int| 0 <= k < a ==> s[k] != b':'
        },
        // No colon, or none with anything after it.
        r is None <==> forall|k: int| 0 <= k < s.len() - 1 ==> s[k] != b':',
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|k: int| 0 <= k < i ==> s[k] != b':',
        decreases s.len() - i,
    {
        if s[i] == b':' {
            if i + 1 < s.len() {
                return Some((i, i + 1));
            }
            return None;
        }
        i += 1;
    }
    None
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names() {
        assert_eq!(sysname(b"/devices/virtual/net/eth0"), Ok((b"eth0".to_vec(), 1)));
        assert_eq!(sysname(b"/devices/x/cciss!c0d0"), Ok((b"cciss/c0d0".to_vec(), 1)));
        assert_eq!(sysname(b"/devices/x/123"), Ok((b"123".to_vec(), 0)));
        assert_eq!(sysname(b"/devices/x/."), Err(EINVAL));
        assert_eq!(devpath_filename(b"/devices/x/."), Err(EINVAL));
        assert_eq!(devpath_filename(b"/devices/x"), Ok(b"x".to_vec()));
        assert_eq!(drivers_subsystem(b"/bus/pci/drivers/ahci"), Ok(b"pci".to_vec()));
        assert_eq!(drivers_subsystem(b"/bus/pci/drivers"), Ok(b"pci".to_vec()));
        assert_eq!(drivers_subsystem(b"/drivers/x"), Err(EINVAL));
        assert!(matches!(implicit_subsystem(b"/module/loop"), Implicit::Module));
        assert!(matches!(implicit_subsystem(b"/module"), Implicit::None));
        assert!(matches!(implicit_subsystem(b"/class/net"), Implicit::Subsystem));
        assert!(matches!(implicit_subsystem(b"/bus/pci/drivers/ahci"), Implicit::Drivers));
        assert_eq!(id_of_devnum(true, 259, 131072), b"b259:131072");
        assert_eq!(id_of_name(Some(b"pci"), b"drivers", b"ahci"), b"+drivers:pci:ahci");
    }

    /// Which names are one to `path_compare()`: each line is one key.
    #[test]
    fn cache_keys() {
        let long = [b'l'; 256];
        let with_long = |before: &str, after: &str| [before.as_bytes(), &long, after.as_bytes()].concat();
        let same: Vec<Vec<Vec<u8>>> = vec![
            vec![b"size".to_vec(), b"./size".to_vec(), b"size/".to_vec(), b"size/.".to_vec(), b".//size//./".to_vec()],
            vec![b"/size".to_vec(), b"//size".to_vec(), b"/./size/".to_vec()],
            vec![b"../size".to_vec(), b"./..//size".to_vec()],
            vec![b"/../size".to_vec(), b"//.././size/.".to_vec()],
            vec![b"/../../size".to_vec()],
            vec![b"a/../size".to_vec(), b"a/./..//size/".to_vec()],
            vec![b"".to_vec(), b".".to_vec(), b"./".to_vec()],
            vec![b"/".to_vec(), b"//".to_vec(), b"/.".to_vec()],
            vec![b"..".to_vec(), b"../".to_vec()],
            vec![b"/..".to_vec(), b"/../.".to_vec()],
            // Too long for a name: as it is written from there on.
            vec![with_long("", "")],
            vec![with_long("./", "")],
            vec![with_long("/", "")],
            vec![with_long("//", "")],
            vec![with_long("", "/")],
            vec![with_long("a/", ""), with_long("a//./", "")],
            vec![with_long("a/", "/")],
        ];
        let keys: Vec<Vec<u8>> = same.iter().map(|names| cache_key(&names[0])).collect();
        for (names, key) in same.iter().zip(&keys) {
            for name in names {
                assert_eq!(&cache_key(name), key, "{}", String::from_utf8_lossy(name));
            }
            assert_eq!(keys.iter().filter(|k| *k == key).count(), 1, "{}", String::from_utf8_lossy(&names[0]));
        }
    }

    #[test]
    fn values() {
        assert_eq!(mangle_devname(b"sda"), Ok(b"/dev/sda".to_vec()));
        assert_eq!(mangle_devname(b"/dev/disk/x"), Ok(b"/dev/disk/x".to_vec()));
        assert_eq!(mangle_devname(b"/dev/"), Err(EINVAL));
        assert_eq!(mangle_devname(b"/tmp/x"), Err(EINVAL));
        assert_eq!(parse_devnum(b"8", Some(b"1")), Ok(Some((8, 1))));
        assert_eq!(parse_devnum(b"0", Some(b"x")), Ok(None));
        assert_eq!(parse_devnum(b"4096", None), Err(EINVAL));
        assert_eq!(stripped(b"a\nb\n\r\n"), b"a\nb");
        assert_eq!(stripped(b"a\n\0b\n"), b"a");
        assert_eq!(lines(b"\nA=1\r\n\nB\n"), vec![(1, 4), (7, 8)]);
        assert_eq!(make_relative(b"/sys/devices/a", b"/sys/devices/a/b/c"), Ok(b"b/c".to_vec()));
        assert_eq!(make_relative(b"/sys/devices/a", b"/sys/class"), Ok(b"../../class".to_vec()));
        assert_eq!(make_relative(b"/sys/devices/a", b"/sys/devices/a"), Ok(b".".to_vec()));
        assert_eq!(make_relative(b"/sys/devices/a/b", b"/sys/devices"), Ok(b"../..".to_vec()));
    }
}
