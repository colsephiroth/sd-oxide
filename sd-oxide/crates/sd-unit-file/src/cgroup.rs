// SPDX-License-Identifier: LGPL-2.1-or-later
//! Control group paths: the parts of systemd v263's
//! `src/basic/cgroup-util.c` that work on strings alone. Escaping of names
//! (`cg_escape()`, `cg_unescape()`), the path of a slice
//! (`cg_slice_to_path()`), the unit, slice, session and owner a path
//! belongs to (`cg_path_get_unit()` and its relatives), the old
//! `controller:path` form (`cg_split_spec()`), and the names of the
//! controllers. With them `session_id_valid()` from
//! `src/basic/login-util.c` and `capsule_name_is_valid()` from
//! `src/basic/capsule-util.c`.
//!
//! Nothing here opens a file. The functions of `cgroup-util.c` that read
//! `/proc` or the cgroup tree are not ported; `cg_path_get_machine_name()`
//! reads a symlink and is among them.
//!
//! A path is a byte string without NUL, as upstream's is a C string.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`needs_escape`] says no only for a valid file name that does not
//!   start with `_`, `.` or `cgroup.`, and [`escape`] returns its input or `_` and its input,
//!   always a valid file name, of which [`unescape`] gives the input back;
//! - [`path_get_unit_path`] and [`path_get_user_unit_path`] return a prefix
//!   of the path, and [`shift_path`] an offset into it.
//!
//! Not proved: which unit, slice or session a path gives. The differential
//! test (`tests/cgroup_differential.rs`) compares every function here with
//! v263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::byte_char_slices,
    clippy::manual_map,
    clippy::while_let_loop,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::len_zero,
    clippy::needless_return,
    clippy::question_mark,
    clippy::manual_strip,
    clippy::needless_range_loop,
    clippy::match_like_matches_macro,
    clippy::implicit_saturating_sub,
    clippy::single_match,
    clippy::assign_op_pattern,
    clippy::collapsible_match,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::redundant_pattern_matching
)]

use crate::command::filename_is_valid;
#[cfg(verus_keep_ghost)]
use crate::command::filename_is_valid_spec;
use crate::name::{self, NameKind};
use crate::parse::{self, EINVAL, ENXIO};
use crate::path::{self, Component};
use crate::words::{self, Extracted};
use sd_verified::ascii::starts_with;
#[cfg(verus_keep_ghost)]
use sd_verified::ascii::has_prefix;
use sd_verified::bytes::{append, bytes_eq, push_range, range_eq};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `_CGROUP_CONTROLLER_MAX`
pub const CONTROLLER_MAX: usize = 14;

/// `_CGROUP_MASK_ALL`
pub const MASK_ALL: u32 = 0x3fff;

// ---------------------------------------------------------------------------
// Small helpers on a path and a position in it.
// ---------------------------------------------------------------------------
/// `from + strcspn(p + from, "/")`
fn seg_end(p: &[u8], from: usize) -> (r: usize)
    requires
        from <= p.len(),
    ensures
        from <= r <= p.len(),
{
    let mut i = from;
    while i < p.len() && p[i] != b'/'
        invariant
            from <= i <= p.len(),
        decreases p.len() - i,
    {
        i += 1;
    }
    i
}

/// `from + strspn(p + from, "/")`, which is also `skip_leading_slash()`.
fn skip_slashes(p: &[u8], from: usize) -> (r: usize)
    requires
        from <= p.len(),
    ensures
        from <= r <= p.len(),
{
    let mut i = from;
    while i < p.len() && p[i] == b'/'
        invariant
            from <= i <= p.len(),
        decreases p.len() - i,
    {
        i += 1;
    }
    i
}

/// `lit` stands in `p[from..end]` at `from`.
fn has_at(p: &[u8], from: usize, end: usize, lit: &[u8]) -> (r: bool)
    requires
        from <= end <= p.len(),
    ensures
        r ==> from + lit.len() <= end,
{
    lit.len() <= end - from && range_eq(p, from, lit, 0, lit.len())
}

/// `p[from..end]` ends with `lit`.
fn ends_at(p: &[u8], from: usize, end: usize, lit: &[u8]) -> (r: bool)
    requires
        from <= end <= p.len(),
    ensures
        r ==> from + lit.len() <= end,
{
    lit.len() <= end - from && range_eq(p, end - lit.len(), lit, 0, lit.len())
}

fn sub(p: &[u8], from: usize, end: usize) -> (r: Vec<u8>)
    requires
        from <= end <= p.len(),
    ensures
        r@ == p@.subrange(from as int, end as int),
{
    let mut out = Vec::new();
    push_range(&mut out, p, from, end);
    assert(out@ =~= p@.subrange(from as int, end as int));
    out
}

/// The kind of unit name `p[from..end]` is.
fn unit_kind(p: &[u8], from: usize, end: usize) -> Option<NameKind>
    requires
        from <= end <= p.len(),
{
    name::classify(slice_subrange(p, from, end))
}

fn alnum(c: u8) -> bool
{
    (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') || (c >= b'0' && c <= b'9')
}

// ---------------------------------------------------------------------------
// Names.
// ---------------------------------------------------------------------------
/// `session_id_valid()`: not empty, letters and digits only.
// port: src/basic/login-util.c session_id_valid tested=cgroup_differential
pub fn session_id_valid(id: &[u8]) -> bool
{
    if id.len() == 0 {
        return false;
    }
    let mut i = 0;
    while i < id.len()
        invariant
            i <= id.len(),
        decreases id.len() - i,
    {
        if !alnum(id[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `capsule_name_is_valid()`: a file name that, after `c-`, is a user name
/// by the strict rule.
// port: src/basic/capsule-util.c capsule_name_is_valid tested=cgroup_differential
pub fn capsule_name_is_valid(name: &[u8]) -> bool
{
    if !filename_is_valid(name) {
        return false;
    }
    let mut prefixed: Vec<u8> = Vec::new();
    prefixed.push(b'c');
    prefixed.push(b'-');
    append(&mut prefixed, name);
    parse::valid_user_group_name(prefixed.as_slice(), false, false)
}

/// The name of controller `c`, in the order of `CGroupController`.
fn controller_name(c: usize) -> (r: Vec<u8>)
    ensures
        c < CONTROLLER_MAX ==> r.len() > 0,
{
    let mut v: Vec<u8> = Vec::new();
    if c == 0 {
        append(&mut v, &[b'c', b'p', b'u']);
    } else if c == 1 {
        append(&mut v, &[b'c', b'p', b'u', b'a', b'c', b'c', b't']);
    } else if c == 2 {
        append(&mut v, &[b'c', b'p', b'u', b's', b'e', b't']);
    } else if c == 3 {
        append(&mut v, &[b'i', b'o']);
    } else if c == 4 {
        append(&mut v, &[b'b', b'l', b'k', b'i', b'o']);
    } else if c == 5 {
        append(&mut v, &[b'm', b'e', b'm', b'o', b'r', b'y']);
    } else if c == 6 {
        append(&mut v, &[b'd', b'e', b'v', b'i', b'c', b'e', b's']);
    } else if c == 7 {
        append(&mut v, &[b'p', b'i', b'd', b's']);
    } else if c == 8 {
        append(&mut v, &[b'b', b'p', b'f', b'-', b'f', b'i', b'r', b'e', b'w', b'a', b'l', b'l']);
    } else if c == 9 {
        append(&mut v, &[b'b', b'p', b'f', b'-', b'd', b'e', b'v', b'i', b'c', b'e', b's']);
    } else if c == 10 {
        append(&mut v, &[b'b', b'p', b'f', b'-', b'f', b'o', b'r', b'e', b'i', b'g', b'n']);
    } else if c == 11 {
        append(&mut v, &[b'b', b'p', b'f', b'-', b's', b'o', b'c', b'k', b'e', b't', b'-', b'b', b'i', b'n', b'd']);
    } else if c == 12 {
        append(
            &mut v,
            &[
                b'b', b'p', b'f', b'-', b'r', b'e', b's', b't', b'r', b'i', b'c', b't', b'-', b'n', b'e', b't',
                b'w', b'o', b'r', b'k', b'-', b'i', b'n', b't', b'e', b'r', b'f', b'a', b'c', b'e', b's',
            ],
        );
    } else if c == 13 {
        append(
            &mut v,
            &[
                b'b', b'p', b'f', b'-', b'b', b'i', b'n', b'd', b'-', b'n', b'e', b't', b'w', b'o', b'r', b'k',
                b'-', b'i', b'n', b't', b'e', b'r', b'f', b'a', b'c', b'e',
            ],
        );
    }
    v
}

/// `cgroup_controller_to_string()`
// port: src/basic/cgroup-util.c cgroup_controller_to_string tested=cgroup_differential
pub fn controller_to_string(c: usize) -> Option<Vec<u8>>
{
    if c < CONTROLLER_MAX {
        Some(controller_name(c))
    } else {
        None
    }
}

/// `cgroup_controller_from_string()`
// port: src/basic/cgroup-util.c cgroup_controller_from_string tested=cgroup_differential
pub fn controller_from_string(s: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(c) ==> c < CONTROLLER_MAX,
{
    let mut c = 0;
    while c < CONTROLLER_MAX
        invariant
            c <= CONTROLLER_MAX,
        decreases CONTROLLER_MAX - c,
    {
        let k = controller_name(c);
        if bytes_eq(k.as_slice(), s) {
            return Some(c);
        }
        c += 1;
    }
    None
}

/// The name of I/O limit `t`, in the order of `CGroupIOLimitType`.
fn io_limit_type_name(t: usize) -> Vec<u8>
{
    let mut v: Vec<u8> = Vec::new();
    if t == 0 {
        append(&mut v, &[b'I', b'O', b'R', b'e', b'a', b'd', b'B', b'a', b'n', b'd', b'w', b'i', b'd', b't', b'h', b'M', b'a', b'x']);
    } else if t == 1 {
        append(
            &mut v,
            &[b'I', b'O', b'W', b'r', b'i', b't', b'e', b'B', b'a', b'n', b'd', b'w', b'i', b'd', b't', b'h', b'M', b'a', b'x'],
        );
    } else if t == 2 {
        append(&mut v, &[b'I', b'O', b'R', b'e', b'a', b'd', b'I', b'O', b'P', b'S', b'M', b'a', b'x']);
    } else if t == 3 {
        append(&mut v, &[b'I', b'O', b'W', b'r', b'i', b't', b'e', b'I', b'O', b'P', b'S', b'M', b'a', b'x']);
    }
    v
}

/// The name of mode `m`, in the order of `ManagedOOMMode`.
fn managed_oom_mode_name(m: usize) -> Vec<u8>
{
    let mut v: Vec<u8> = Vec::new();
    if m == 0 {
        append(&mut v, &[b'a', b'u', b't', b'o']);
    } else if m == 1 {
        append(&mut v, &[b'k', b'i', b'l', b'l']);
    }
    v
}

/// The name of preference `m`, in the order of `ManagedOOMPreference`.
fn managed_oom_preference_name(m: usize) -> Vec<u8>
{
    let mut v: Vec<u8> = Vec::new();
    if m == 0 {
        append(&mut v, &[b'n', b'o', b'n', b'e']);
    } else if m == 1 {
        append(&mut v, &[b'a', b'v', b'o', b'i', b'd']);
    } else if m == 2 {
        append(&mut v, &[b'o', b'm', b'i', b't']);
    }
    v
}

/// `cgroup_io_limit_type_to_string()`
// port: src/basic/cgroup-util.c cgroup_io_limit_type_to_string tested=cgroup_differential
pub fn io_limit_type_to_string(t: usize) -> Option<Vec<u8>>
{
    if t < 4 {
        Some(io_limit_type_name(t))
    } else {
        None
    }
}

/// `cgroup_io_limit_type_from_string()`
// port: src/basic/cgroup-util.c cgroup_io_limit_type_from_string tested=cgroup_differential
pub fn io_limit_type_from_string(s: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(t) ==> t < 4,
{
    let mut t = 0;
    while t < 4
        invariant
            t <= 4,
        decreases 4 - t,
    {
        let k = io_limit_type_name(t);
        if bytes_eq(k.as_slice(), s) {
            return Some(t);
        }
        t += 1;
    }
    None
}

/// `managed_oom_mode_to_string()`
// port: src/basic/cgroup-util.c managed_oom_mode_to_string tested=cgroup_differential
pub fn managed_oom_mode_to_string(m: usize) -> Option<Vec<u8>>
{
    if m < 2 {
        Some(managed_oom_mode_name(m))
    } else {
        None
    }
}

/// `managed_oom_mode_from_string()`
// port: src/basic/cgroup-util.c managed_oom_mode_from_string tested=cgroup_differential
pub fn managed_oom_mode_from_string(s: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(m) ==> m < 2,
{
    let mut m = 0;
    while m < 2
        invariant
            m <= 2,
        decreases 2 - m,
    {
        let k = managed_oom_mode_name(m);
        if bytes_eq(k.as_slice(), s) {
            return Some(m);
        }
        m += 1;
    }
    None
}

/// `managed_oom_preference_to_string()`
// port: src/basic/cgroup-util.c managed_oom_preference_to_string tested=cgroup_differential
pub fn managed_oom_preference_to_string(m: usize) -> Option<Vec<u8>>
{
    if m < 3 {
        Some(managed_oom_preference_name(m))
    } else {
        None
    }
}

/// `managed_oom_preference_from_string()`
// port: src/basic/cgroup-util.c managed_oom_preference_from_string tested=cgroup_differential
pub fn managed_oom_preference_from_string(s: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(m) ==> m < 3,
{
    let mut m = 0;
    while m < 3
        invariant
            m <= 3,
        decreases 3 - m,
    {
        let k = managed_oom_preference_name(m);
        if bytes_eq(k.as_slice(), s) {
            return Some(m);
        }
        m += 1;
    }
    None
}

/// `cg_mask_to_string()`: the names of the controllers in `mask`, with a
/// space between them. `None` is upstream's `NULL`, for an empty mask.
/// Bits above the controllers are ignored; a mask of such bits alone, on
/// which upstream's `assert()` fails, gives `None` too.
// port: src/basic/cgroup-util.c cg_mask_to_string tested=cgroup_differential
pub fn mask_to_string(mask: u32) -> Option<Vec<u8>>
{
    if mask & MASK_ALL == 0 {
        return None;
    }
    let mut s: Vec<u8> = Vec::new();
    let mut space = false;
    let mut c: usize = 0;
    while c < CONTROLLER_MAX
        invariant
            c <= CONTROLLER_MAX,
        decreases CONTROLLER_MAX - c,
    {
        if mask & (1u32 << (c as u32)) != 0 {
            if space {
                s.push(b' ');
            }
            let k = controller_name(c);
            append(&mut s, k.as_slice());
            space = true;
        }
        c += 1;
    }
    Some(s)
}

/// `cg_mask_from_string()`: the mask of the controllers named in `s`.
/// Words that name none are skipped.
// port: src/basic/cgroup-util.c cg_mask_from_string tested=cgroup_differential
pub fn mask_from_string(s: &[u8]) -> Result<u32, i32>
{
    let seps: [u8; 4] = [b' ', b'\t', b'\n', b'\r'];
    let o = words::opts(0);
    let mut m: u32 = 0;
    let mut pos: usize = 0;
    loop
        invariant
            pos <= s.len(),
        decreases s.len() - pos,
    {
        let rest = slice_subrange(s, pos, s.len());
        match words::extract(rest, &seps, &o) {
            Extracted::Failed { .. } => return Err(EINVAL),
            Extracted::Done { word: None, .. } => return Ok(m),
            Extracted::Done { word: Some(w), next } => {
                match controller_from_string(w.as_slice()) {
                    Some(v) => {
                        m = m | (1u32 << (v as u32));
                    },
                    None => {},
                }
                match next {
                    None => return Ok(m),
                    Some(j) => {
                        if j == 0 {
                            return Ok(m);
                        }
                        pos += j;
                    },
                }
            },
        }
    }
}

// ---------------------------------------------------------------------------
// Escaping.
// ---------------------------------------------------------------------------
/// Where the name starts after `cg_unescape()`: behind a leading `_`.
pub open spec fn unescape_spec(p: Seq<u8>) -> int {
    if p.len() > 0 && p[0] == b'_' {
        1
    } else {
        0
    }
}

/// `cg_unescape()`: the offset of the name without its escaping `_`.
// port: src/basic/cgroup-util.c cg_unescape tested=cgroup_differential
pub fn unescape(p: &[u8]) -> (r: usize)
    ensures
        r == unescape_spec(p@),
        r <= p.len(),
{
    if p.len() > 0 && p[0] == b'_' {
        1
    } else {
        0
    }
}

/// `cg_unescape()` of `p[from..end]`.
fn unescape_at(p: &[u8], from: usize, end: usize) -> (r: usize)
    requires
        from <= end <= p.len(),
    ensures
        from <= r <= end,
{
    if from < end && p[from] == b'_' {
        from + 1
    } else {
        from
    }
}

/// `cg_needs_escape()`: `p` is not a name a cgroup of ours may have as it
/// is: not a file name, or one the kernel uses or might use.
// port: src/basic/cgroup-util.c cg_needs_escape tested=cgroup_differential
pub fn needs_escape(p: &[u8]) -> (r: bool)
    ensures
        !r ==> filename_is_valid_spec(p@) && p@[0] != b'_' && p@[0] != b'.' && !has_prefix(
            p@,
            0,
            seq![b'c', b'g', b'r', b'o', b'u', b'p', b'.'],
        ),
{
    if !filename_is_valid(p) {
        return true;
    }
    if p[0] == b'_' || p[0] == b'.' {
        return true;
    }
    let n = p.len();
    let a: [u8; 17] = [
        b'n', b'o', b't', b'i', b'f', b'y', b'_', b'o', b'n', b'_', b'r', b'e', b'l', b'e', b'a', b's', b'e',
    ];
    let b: [u8; 13] = [b'r', b'e', b'l', b'e', b'a', b's', b'e', b'_', b'a', b'g', b'e', b'n', b't'];
    let c: [u8; 5] = [b't', b'a', b's', b'k', b's'];
    if bytes_eq(p, &a) || bytes_eq(p, &b) || bytes_eq(p, &c) {
        return true;
    }
    let d: [u8; 7] = [b'c', b'g', b'r', b'o', b'u', b'p', b'.'];
    assert(d@ =~= seq![b'c', b'g', b'r', b'o', b'u', b'p', b'.']);
    if starts_with(p, 0, &d) {
        return true;
    }
    let mut i = 0;
    while i < CONTROLLER_MAX
        invariant
            i <= CONTROLLER_MAX,
            n == p.len(),
        decreases CONTROLLER_MAX - i,
    {
        let k = controller_name(i);
        if has_at(p, 0, n, k.as_slice()) && k.len() < n && p[k.len()] == b'.' {
            return true;
        }
        i += 1;
    }
    false
}

/// What `cg_escape()` gives when it gives something: `p` or `_p`.
pub open spec fn escaped_spec(p: Seq<u8>, out: Seq<u8>) -> bool {
    out == p || out == seq![b'_'] + p
}

/// Removing one `_` from an escaped name gives the name: from `_p` always,
/// and from `p` when it does not start with `_`.
pub proof fn lemma_unescape_escaped(p: Seq<u8>, out: Seq<u8>)
    requires
        escaped_spec(p, out),
        out == p ==> p.len() > 0 && p[0] != b'_',
        out != p ==> out == seq![b'_'] + p,
    ensures
        out.subrange(unescape_spec(out), out.len() as int) == p,
{
    if out == p {
        assert(out.subrange(0, out.len() as int) =~= p);
    } else {
        assert(out[0] == b'_');
        assert(out.subrange(1, out.len() as int) =~= p);
    }
}

/// `cg_escape()`: `p` with a `_` in front when it might be taken for a
/// name of the kernel's or already starts with one, so that removing one
/// `_` gives the name back.
// port: src/basic/cgroup-util.c cg_escape tested=cgroup_differential
pub fn escape(p: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Ok(out) ==> {
            &&& escaped_spec(p@, out@)
            &&& filename_is_valid_spec(out@)
            &&& out@.subrange(unescape_spec(out@), out@.len() as int) == p@
        },
{
    let mut n: Vec<u8> = Vec::new();
    if needs_escape(p) {
        n.push(b'_');
        append(&mut n, p);
        assert(n@ =~= seq![b'_'] + p@);
        // became invalid due to the prefixing? Or contained things like a slash?
        if !filename_is_valid(n.as_slice()) {
            return Err(EINVAL);
        }
        assert(n@.subrange(1, n@.len() as int) =~= p@);
    } else {
        append(&mut n, p);
        assert(n@ =~= p@);
        assert(n@.subrange(0, n@.len() as int) =~= p@);
    }
    Ok(n)
}

/// The first `c` in `p[from..end]`.
fn find_from(p: &[u8], from: usize, end: usize, c: u8) -> (r: Option<usize>)
    requires
        from <= end <= p.len(),
    ensures
        r matches Some(i) ==> from <= i < end,
{
    let mut i = from;
    while i < end
        invariant
            from <= i <= end <= p.len(),
        decreases end - i,
    {
        if p[i] == c {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `cg_slice_to_path()`: `a-b.slice` is `a.slice/a-b.slice`, each name
/// escaped, and the root slice is the empty path.
// port: src/basic/cgroup-util.c cg_slice_to_path tested=cgroup_differential
pub fn slice_to_path(unit: &[u8]) -> Result<Vec<u8>, i32>
{
    let root: [u8; 7] = [b'-', b'.', b's', b'l', b'i', b'c', b'e'];
    let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
    let mut s: Vec<u8> = Vec::new();
    if bytes_eq(unit, &root) {
        return Ok(s);
    }
    match name::classify(unit) {
        Some(NameKind::Plain) => {},
        _ => return Err(EINVAL),
    }
    if !ends_at(unit, 0, unit.len(), &dot_slice) {
        return Err(EINVAL);
    }
    let pe = match name::prefix_end(unit) {
        Some(e) => e,
        None => return Err(EINVAL),
    };
    let mut dash = find_from(unit, 0, pe, b'-');
    match dash {
        Some(d) => {
            if d == 0 {
                return Err(EINVAL);
            }
        },
        None => {},
    }
    loop
        invariant
            pe <= unit.len(),
            dash matches Some(d) ==> d < pe,
        decreases
            match dash {
                Some(d) => pe - d,
                None => 0,
            },
    {
        let d = match dash {
            Some(d) => d,
            None => break,
        };
        // Don't allow initial, trailing or double dashes
        if d + 1 >= pe || unit[d + 1] == b'-' {
            return Err(EINVAL);
        }
        let mut n = sub(unit, 0, d);
        append(&mut n, &dot_slice);
        match name::classify(n.as_slice()) {
            Some(NameKind::Plain) => {},
            _ => return Err(EINVAL),
        }
        match escape(n.as_slice()) {
            Ok(e) => append(&mut s, e.as_slice()),
            Err(e) => return Err(e),
        }
        s.push(b'/');
        dash = find_from(unit, d + 1, pe, b'-');
    }
    match escape(unit) {
        Ok(e) => append(&mut s, e.as_slice()),
        Err(e) => return Err(e),
    }
    Ok(s)
}

// ---------------------------------------------------------------------------
// Paths in the cgroup file system.
// ---------------------------------------------------------------------------
/// One step of `path_join()`: `p` after `out`, with a slash between them
/// unless one is there already. An empty `p` is skipped.
// port: src/basic/path-util.c path_extend_internal partial
fn path_extend(out: &mut Vec<u8>, p: &[u8])
{
    if p.len() == 0 {
        return;
    }
    let n = out.len();
    if !(n > 0 && out[n - 1] == b'/') && p[0] != b'/' {
        out.push(b'/');
    }
    append(out, p);
}

/// `cg_get_path()`: `path` and `suffix` below `/sys/fs/cgroup`, simplified.
/// An empty slice is upstream's `NULL` or `""`.
// port: src/basic/cgroup-util.c cg_get_path tested=cgroup_differential
pub fn get_path(path: &[u8], suffix: &[u8]) -> Vec<u8>
{
    let mut t: Vec<u8> = Vec::new();
    append(&mut t, &[b'/', b's', b'y', b's', b'/', b'f', b's', b'/', b'c', b'g', b'r', b'o', b'u', b'p']);
    path_extend(&mut t, path);
    path_extend(&mut t, suffix);
    path::simplify(t.as_slice())
}

/// The two parts of a `controller:path` specification.
pub struct Spec {
    pub controller: Option<Vec<u8>>,
    pub path: Option<Vec<u8>>,
}

/// `cg_split_spec()`: the controller and the path of the deprecated
/// `controller:path` form. The path is absolute, has no `..`, and comes
/// back simplified; the controller is not looked at.
// port: src/basic/cgroup-util.c cg_split_spec tested=cgroup_differential
pub fn split_spec(spec: &[u8]) -> Result<Spec, i32>
{
    let n = spec.len();
    let mut controller: Option<Vec<u8>> = None;
    let start: usize;
    if n == 0 || spec[0] == b'/' {
        start = 0;
    } else {
        match find_from(spec, 0, n, b':') {
            None => {
                controller = Some(sub(spec, 0, n));
                start = n;
            },
            Some(e) => {
                controller = Some(sub(spec, 0, e));
                start = e + 1;
            },
        }
    }
    if start >= n {
        return Ok(Spec { controller, path: None });
    }
    let p = slice_subrange(spec, start, n);
    if p[0] != b'/' {
        return Err(EINVAL);
    }
    if !path::is_safe(p) {
        return Err(EINVAL);
    }
    Ok(Spec { controller, path: Some(path::simplify(p)) })
}

/// `cg_shift_path()` with the root given: where in `cgroup` the path below
/// `root` starts, at its leading slash, or 0 when `cgroup` is not below
/// `root`.
// port: src/basic/cgroup-util.c cg_shift_path partial
pub fn shift_path(cgroup: &[u8], root: &[u8]) -> (r: usize)
    ensures
        r <= cgroup.len(),
{
    match path::startswith_full_at(cgroup, root, true, true) {
        Some(i) => i,
        None => 0,
    }
}

// ---------------------------------------------------------------------------
// From a path to its unit.
// ---------------------------------------------------------------------------
/// `skip_unit()`: the end of the first component from `from`, when that is
/// a unit name, escaped or not.
// port: src/basic/cgroup-util.c skip_unit tested=cgroup_differential
fn skip_unit(p: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= p.len(),
    ensures
        r matches Some(e) ==> from + 3 <= e <= p.len(),
{
    let e = seg_end(p, from);
    if e - from < 3 {
        return None;
    }
    let u = unescape_at(p, from, e);
    match unit_kind(p, u, e) {
        Some(NameKind::Plain) => Some(e),
        Some(NameKind::Instance) => Some(e),
        _ => None,
    }
}

/// `cg_path_decode_unit()` at `from`: where the unit name starts and ends.
fn decode_unit(p: &[u8], from: usize) -> (r: Option<(usize, usize)>)
    requires
        from <= p.len(),
    ensures
        r matches Some((a, b)) ==> from <= a <= b <= p.len(),
{
    match skip_unit(p, from) {
        None => None,
        Some(e) => Some((unescape_at(p, from, e), e)),
    }
}

/// `cg_path_decode_unit()`: the unit the first component of `cgroup`
/// names, unescaped.
// port: src/basic/cgroup-util.c cg_path_decode_unit tested=cgroup_differential
pub fn path_decode_unit(cgroup: &[u8]) -> Result<Vec<u8>, i32>
{
    match decode_unit(cgroup, 0) {
        Some((a, b)) => Ok(sub(cgroup, a, b)),
        None => Err(ENXIO),
    }
}

/// `valid_slice_name()`: the `n` bytes at `a` name a slice.
// port: src/basic/cgroup-util.c valid_slice_name tested=cgroup_differential
fn valid_slice_name(p: &[u8], a: usize, n: usize) -> (r: bool)
    requires
        a + n <= p.len(),
    ensures
        r ==> n >= 7,
{
    if n < 7 {
        return false;
    }
    let e = a + n;
    let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
    if !ends_at(p, a, e, &dot_slice) {
        return false;
    }
    let u = unescape_at(p, a, e);
    match unit_kind(p, u, e) {
        Some(NameKind::Plain) => true,
        _ => false,
    }
}

/// `skip_slices()`: the start of the first component from `from` that is
/// not a slice.
// port: src/basic/cgroup-util.c skip_slices tested=cgroup_differential
fn skip_slices(p: &[u8], from: usize) -> (r: usize)
    requires
        from <= p.len(),
    ensures
        from <= r <= p.len(),
{
    let mut pos = from;
    loop
        invariant
            from <= pos <= p.len(),
        decreases p.len() - pos,
    {
        let a = skip_slashes(p, pos);
        let e = seg_end(p, a);
        if !valid_slice_name(p, a, e - a) {
            return a;
        }
        pos = e;
    }
}

/// A unit and the path below its cgroup.
pub struct UnitFull {
    pub unit: Vec<u8>,
    pub subgroup: Option<Vec<u8>>,
}

/// `cg_path_get_unit_full()` from `from` on.
fn unit_full_at(p: &[u8], from: usize) -> Result<UnitFull, i32>
    requires
        from <= p.len(),
{
    let e = skip_slices(p, from);
    let (a, b) = match decode_unit(p, e) {
        Some(r) => r,
        None => return Err(ENXIO),
    };
    let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
    if ends_at(p, a, b, &dot_slice) {
        return Err(ENXIO);
    }
    let unit = sub(p, a, b);
    let rest = skip_slashes(p, seg_end(p, e));
    let subgroup = if rest >= p.len() {
        None
    } else {
        Some(path::simplify(slice_subrange(p, rest, p.len())))
    };
    Ok(UnitFull { unit, subgroup })
}

/// `cg_path_get_unit_full()`: the unit of a path of the system manager,
/// behind its slices, and what follows the unit, simplified.
/// `cg_path_get_unit()` is this without the subgroup.
// port: src/basic/cgroup-util.c cg_path_get_unit_full tested=cgroup_differential
// port: src/basic/cgroup-util.h cg_path_get_unit tested=cgroup_differential
pub fn path_get_unit_full(path: &[u8]) -> Result<UnitFull, i32>
{
    unit_full_at(path, 0)
}

/// `skip_unit_path()`
// port: src/basic/cgroup-util.c skip_unit_path tested=cgroup_differential
fn skip_unit_path(p: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= p.len(),
    ensures
        r matches Some(e) ==> from <= e <= p.len(),
{
    skip_unit(p, skip_slices(p, from))
}

/// `cg_path_get_unit_path()`: the path up to and with the unit.
// port: src/basic/cgroup-util.c cg_path_get_unit_path tested=cgroup_differential
pub fn path_get_unit_path(path: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Ok(out) ==> out.len() <= path.len() && out@ == path@.subrange(0, out.len() as int),
{
    match skip_unit_path(path, 0) {
        Some(e) => Ok(sub(path, 0, e)),
        None => Err(ENXIO),
    }
}

/// `skip_session()`: behind a `session-ID.scope` component.
// port: src/basic/cgroup-util.c skip_session tested=cgroup_differential
fn skip_session(p: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= p.len(),
    ensures
        r matches Some(e) ==> from <= e <= p.len(),
{
    if from >= p.len() {
        return None;
    }
    let a = skip_slashes(p, from);
    let e = seg_end(p, a);
    if e - a < 15 {
        return None;
    }
    let session: [u8; 8] = [b's', b'e', b's', b's', b'i', b'o', b'n', b'-'];
    let scope: [u8; 6] = [b'.', b's', b'c', b'o', b'p', b'e'];
    if !has_at(p, a, e, &session) {
        return None;
    }
    let s = a + 8;
    // Session scopes never need unescaping: they cannot conflict with the
    // kernel's own names.
    if !ends_at(p, s, e, &scope) {
        return None;
    }
    if !session_id_valid(slice_subrange(p, s, e - 6)) {
        return None;
    }
    Some(skip_slashes(p, e))
}

/// `skip_user_manager()`: behind a `user@UID.service` or
/// `capsule@NAME.service` component.
// port: src/basic/cgroup-util.c skip_user_manager tested=cgroup_differential
fn skip_user_manager(p: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= p.len(),
    ensures
        r matches Some(e) ==> from <= e <= p.len(),
{
    if from >= p.len() {
        return None;
    }
    let a = skip_slashes(p, from);
    let e = seg_end(p, a);
    if e - a < 14 {
        return None;
    }
    let unit = slice_subrange(p, a, e);
    let (ia, ib) = match name::instance_range(unit) {
        Some((NameKind::Instance, Some(range))) => range,
        _ => return None,
    };
    let instance = slice_subrange(unit, ia, ib);
    let user: [u8; 5] = [b'u', b's', b'e', b'r', b'@'];
    let capsule: [u8; 8] = [b'c', b'a', b'p', b's', b'u', b'l', b'e', b'@'];
    let is_user = has_at(unit, 0, unit.len(), &user) && match parse::parse_uid(instance) {
        Ok(_) => true,
        Err(_) => false,
    };
    if !is_user && !(has_at(unit, 0, unit.len(), &capsule) && capsule_name_is_valid(instance)) {
        return None;
    }
    Some(skip_slashes(p, e))
}

/// `skip_user_prefix()`: behind the slices and the user manager's service
/// or the session scope that lead to a user's units.
// port: src/basic/cgroup-util.c skip_user_prefix tested=cgroup_differential
fn skip_user_prefix(p: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= p.len(),
    ensures
        r matches Some(e) ==> from <= e <= p.len(),
{
    let e = skip_slices(p, from);
    match skip_user_manager(p, e) {
        Some(t) => Some(t),
        None => skip_session(p, e),
    }
}

/// `cg_path_runtime_scope()`: the path lies below a user manager or a
/// session (`RUNTIME_SCOPE_USER`), not directly below the system manager.
// port: src/basic/cgroup-util.c cg_path_runtime_scope tested=cgroup_differential
pub fn path_is_user_scope(path: &[u8]) -> bool
{
    match skip_user_prefix(path, 0) {
        Some(_) => true,
        None => false,
    }
}

/// `cg_path_get_user_unit_full()`: the unit of a user manager a path
/// belongs to. `cg_path_get_user_unit()` is this without the subgroup.
// port: src/basic/cgroup-util.c cg_path_get_user_unit_full tested=cgroup_differential
// port: src/basic/cgroup-util.h cg_path_get_user_unit tested=cgroup_differential
pub fn path_get_user_unit_full(path: &[u8]) -> Result<UnitFull, i32>
{
    match skip_user_prefix(path, 0) {
        Some(t) => unit_full_at(path, t),
        None => Err(ENXIO),
    }
}

/// `skip_user_unit_path()`
// port: src/basic/cgroup-util.c skip_user_unit_path tested=cgroup_differential
fn skip_user_unit_path(p: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(e) ==> e <= p.len(),
{
    match skip_user_prefix(p, 0) {
        Some(t) => skip_unit_path(p, t),
        None => None,
    }
}

/// `cg_path_get_user_unit_path()`: the path up to and with the unit of a
/// user manager.
// port: src/basic/cgroup-util.c cg_path_get_user_unit_path tested=cgroup_differential
pub fn path_get_user_unit_path(path: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Ok(out) ==> out.len() <= path.len() && out@ == path@.subrange(0, out.len() as int),
{
    match skip_user_unit_path(path) {
        Some(e) => Ok(sub(path, 0, e)),
        None => Err(ENXIO),
    }
}

/// `cg_path_get_session()`: the session ID, when the unit of the path is
/// `session-ID.scope`.
// port: src/basic/cgroup-util.c cg_path_get_session tested=cgroup_differential
pub fn path_get_session(path: &[u8]) -> Result<Vec<u8>, i32>
{
    let full = match unit_full_at(path, 0) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    let unit = full.unit.as_slice();
    let n = unit.len();
    let session: [u8; 8] = [b's', b'e', b's', b's', b'i', b'o', b'n', b'-'];
    let scope: [u8; 6] = [b'.', b's', b'c', b'o', b'p', b'e'];
    if !has_at(unit, 0, n, &session) {
        return Err(ENXIO);
    }
    if !ends_at(unit, 8, n, &scope) {
        return Err(ENXIO);
    }
    let id = slice_subrange(unit, 8, n - 6);
    if !session_id_valid(id) {
        return Err(ENXIO);
    }
    Ok(sub(unit, 8, n - 6))
}

/// `cg_path_get_slice()` from `from` on.
fn slice_at(p: &[u8], from: usize) -> Result<Vec<u8>, i32>
    requires
        from <= p.len(),
{
    let mut pos = from;
    let mut last: Option<usize> = None;
    loop
        invariant
            from <= pos <= p.len(),
            last matches Some(s) ==> s <= p.len(),
        decreases p.len() - pos,
    {
        match path::find_first_component(p, pos, false) {
            Component::Invalid => return Err(EINVAL),
            Component::End { .. } => break,
            Component::Found { start, len, next } => {
                if !valid_slice_name(p, start, len) {
                    break;
                }
                last = Some(start);
                pos = next;
            },
        }
    }
    match last {
        Some(s) => match decode_unit(p, s) {
            Some((a, b)) => Ok(sub(p, a, b)),
            None => Err(ENXIO),
        },
        None => {
            let mut root: Vec<u8> = Vec::new();
            append(&mut root, &[b'-', b'.', b's', b'l', b'i', b'c', b'e']);
            Ok(root)
        },
    }
}

/// `cg_path_get_slice()`: the last of the slices a path starts with, or
/// the root slice when it starts with none.
// port: src/basic/cgroup-util.c cg_path_get_slice tested=cgroup_differential
pub fn path_get_slice(path: &[u8]) -> Result<Vec<u8>, i32>
{
    slice_at(path, 0)
}

/// `cg_path_get_user_slice()`: the same below a user manager.
// port: src/basic/cgroup-util.c cg_path_get_user_slice tested=cgroup_differential
pub fn path_get_user_slice(path: &[u8]) -> Result<Vec<u8>, i32>
{
    match skip_user_prefix(path, 0) {
        Some(t) => slice_at(path, t),
        None => Err(ENXIO),
    }
}

/// `cg_path_get_owner_uid()`: the user of the `user-UID.slice` that is the
/// slice of a path.
// port: src/basic/cgroup-util.c cg_path_get_owner_uid tested=cgroup_differential
pub fn path_get_owner_uid(path: &[u8]) -> Result<u32, i32>
{
    let slice_v = match slice_at(path, 0) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let slice = slice_v.as_slice();
    let n = slice.len();
    let user: [u8; 5] = [b'u', b's', b'e', b'r', b'-'];
    let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
    if !has_at(slice, 0, n, &user) {
        return Err(ENXIO);
    }
    if !ends_at(slice, 5, n, &dot_slice) {
        return Err(ENXIO);
    }
    match parse::parse_uid(slice_subrange(slice, 5, n - 6)) {
        Ok(uid) => Ok(uid),
        Err(_) => Err(ENXIO),
    }
}

} // verus!
