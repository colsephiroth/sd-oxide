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
//!   start with `_`, `.` or `cgroup.`, and [`escape`] returns its input or
//!   `_` and its input, always a valid file name, of which [`unescape`]
//!   gives the input back;
//! - [`mask_from_string`] has the bit of the memory controller exactly when
//!   the list has the word `memory`;
//! - [`path_get_unit_path`] and [`path_get_user_unit_path`] return a prefix
//!   of the path, and [`shift_path`] an offset into it;
//! - an id that [`session_id_valid`] accepts is not empty and has neither a
//!   slash nor a dot.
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
use crate::context::listed_flags;
#[cfg(verus_keep_ghost)]
use crate::context::{has_bit, list_opts_spec, list_words};
#[cfg(verus_keep_ghost)]
use crate::words::{is_sep_spec, lemma_split_join, plain_byte, sp_join};
use crate::name::{self, NameKind};
use crate::parse::{self, EINVAL, ENXIO};
use crate::path::{self, Component};
use sd_verified::ascii::starts_with;
#[cfg(verus_keep_ghost)]
use sd_verified::ascii::has_prefix;
use sd_verified::bytes::{append, bytes_eq, push_range, range_eq, to_vec};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `_CGROUP_CONTROLLER_MAX`
pub const CONTROLLER_MAX: usize = 14;

/// `_CGROUP_MASK_ALL`
pub const MASK_ALL: u32 = 0x3fff;

/// `CGROUP_CONTROLLER_MEMORY`
pub const MEMORY: usize = 5;

/// `CGROUP_MASK_MEMORY`
pub const MASK_MEMORY: u32 = 0x20;

/// `memory`
pub open spec fn memory_name() -> Seq<u8> {
    seq![b'm', b'e', b'm', b'o', b'r', b'y']
}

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

fn alnum(c: u8) -> (r: bool)
    ensures
        r ==> c != b'/' && c != b'.',
{
    (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') || (c >= b'0' && c <= b'9')
}

// ---------------------------------------------------------------------------
// Names.
// ---------------------------------------------------------------------------
/// `session_id_valid()`: not empty, letters and digits only.
// port: src/basic/login-util.c session_id_valid tested=cgroup_differential
pub fn session_id_valid(id: &[u8]) -> (r: bool)
    ensures
        r ==> id.len() > 0 && forall|k: int| 0 <= k < id.len() ==> id[k] != b'/' && id[k] != b'.',
{
    if id.len() == 0 {
        return false;
    }
    let mut i = 0;
    while i < id.len()
        invariant
            i <= id.len(),
            forall|k: int| 0 <= k < i ==> id[k] != b'/' && id[k] != b'.',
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

/// The spec-level bytes of the name of controller `c`, in the order of
/// `CGroupController`. A proof knows the length of a byte string and not its
/// bytes, so each name is written out here and the exec table below is built
/// byte by byte to match.
pub open spec fn cn_spec(c: int) -> Seq<u8> {
    if c == 0 {
        seq![b'c', b'p', b'u']
    } else if c == 1 {
        seq![b'c', b'p', b'u', b'a', b'c', b'c', b't']
    } else if c == 2 {
        seq![b'c', b'p', b'u', b's', b'e', b't']
    } else if c == 3 {
        seq![b'i', b'o']
    } else if c == 4 {
        seq![b'b', b'l', b'k', b'i', b'o']
    } else if c == 5 {
        seq![b'm', b'e', b'm', b'o', b'r', b'y']
    } else if c == 6 {
        seq![b'd', b'e', b'v', b'i', b'c', b'e', b's']
    } else if c == 7 {
        seq![b'p', b'i', b'd', b's']
    } else if c == 8 {
        seq![b'b', b'p', b'f', b'-', b'f', b'i', b'r', b'e', b'w', b'a', b'l', b'l']
    } else if c == 9 {
        seq![b'b', b'p', b'f', b'-', b'd', b'e', b'v', b'i', b'c', b'e', b's']
    } else if c == 10 {
        seq![b'b', b'p', b'f', b'-', b'f', b'o', b'r', b'e', b'i', b'g', b'n']
    } else if c == 11 {
        seq![b'b', b'p', b'f', b'-', b's', b'o', b'c', b'k', b'e', b't', b'-', b'b', b'i', b'n', b'd']
    } else if c == 12 {
        seq![
            b'b', b'p', b'f', b'-', b'r', b'e', b's', b't', b'r', b'i', b'c', b't', b'-', b'n', b'e',
            b't', b'w', b'o', b'r', b'k', b'-', b'i', b'n', b't', b'e', b'r', b'f', b'a', b'c', b'e', b's'
        ]
    } else {
        seq![
            b'b', b'p', b'f', b'-', b'b', b'i', b'n', b'd', b'-', b'n', b'e', b't', b'w', b'o', b'r',
            b'k', b'-', b'i', b'n', b't', b'e', b'r', b'f', b'a', b'c', b'e'
        ]
    }
}

/// A byte of a controller name: a lowercase letter or `-`.
pub open spec fn cn_byte_ok(b: u8) -> bool {
    (b'a' <= b && b <= b'z') || b == b'-'
}

/// The names of the controllers, in the order of `CGroupController`. A
/// proof knows the length of a byte string and not its bytes, so each name
/// is built byte by byte and shown to equal [`cn_spec`].
fn controllers() -> (r: [&'static [u8]; 14])
    ensures
        forall|c: int| 0 <= c < 14 ==> (#[trigger] r@[c])@ == cn_spec(c),
        forall|c: int| 0 <= c < 14 ==> (#[trigger] r@[c]).len() > 0,
        r@[MEMORY as int]@ == memory_name(),
{
    let n0: &'static [u8] = &[b'c', b'p', b'u'];
    let n1: &'static [u8] = &[b'c', b'p', b'u', b'a', b'c', b'c', b't'];
    let n2: &'static [u8] = &[b'c', b'p', b'u', b's', b'e', b't'];
    let n3: &'static [u8] = &[b'i', b'o'];
    let n4: &'static [u8] = &[b'b', b'l', b'k', b'i', b'o'];
    let n5: &'static [u8] = &[b'm', b'e', b'm', b'o', b'r', b'y'];
    let n6: &'static [u8] = &[b'd', b'e', b'v', b'i', b'c', b'e', b's'];
    let n7: &'static [u8] = &[b'p', b'i', b'd', b's'];
    let n8: &'static [u8] = &[b'b', b'p', b'f', b'-', b'f', b'i', b'r', b'e', b'w', b'a', b'l', b'l'];
    let n9: &'static [u8] = &[b'b', b'p', b'f', b'-', b'd', b'e', b'v', b'i', b'c', b'e', b's'];
    let n10: &'static [u8] = &[b'b', b'p', b'f', b'-', b'f', b'o', b'r', b'e', b'i', b'g', b'n'];
    let n11: &'static [u8] = &[b'b', b'p', b'f', b'-', b's', b'o', b'c', b'k', b'e', b't', b'-', b'b', b'i', b'n', b'd'];
    let n12: &'static [u8] = &[
        b'b', b'p', b'f', b'-', b'r', b'e', b's', b't', b'r', b'i', b'c', b't', b'-', b'n', b'e',
        b't', b'w', b'o', b'r', b'k', b'-', b'i', b'n', b't', b'e', b'r', b'f', b'a', b'c', b'e', b's',
    ];
    let n13: &'static [u8] = &[
        b'b', b'p', b'f', b'-', b'b', b'i', b'n', b'd', b'-', b'n', b'e', b't', b'w', b'o', b'r',
        b'k', b'-', b'i', b'n', b't', b'e', b'r', b'f', b'a', b'c', b'e',
    ];
    proof {
        assert(n0@ =~= cn_spec(0));
        assert(n1@ =~= cn_spec(1));
        assert(n2@ =~= cn_spec(2));
        assert(n3@ =~= cn_spec(3));
        assert(n4@ =~= cn_spec(4));
        assert(n5@ =~= cn_spec(5));
        assert(n5@ =~= memory_name());
        assert(n6@ =~= cn_spec(6));
        assert(n7@ =~= cn_spec(7));
        assert(n8@ =~= cn_spec(8));
        assert(n9@ =~= cn_spec(9));
        assert(n10@ =~= cn_spec(10));
        assert(n11@ =~= cn_spec(11));
        assert(n12@ =~= cn_spec(12));
        assert(n13@ =~= cn_spec(13));
    }
    let r = [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13];
    proof {
        assert forall|c: int| 0 <= c < 14 implies (#[trigger] r@[c])@ == cn_spec(c) by {
            assert(cn_spec(c).len() > 0);
        }
    }
    r
}

/// The name of controller `c`, empty where there is none.
fn controller_name(c: usize) -> (r: Vec<u8>)
    ensures
        c < CONTROLLER_MAX ==> r.len() > 0,
        c < CONTROLLER_MAX ==> r@ == cn_spec(c as int),
{
    if c < CONTROLLER_MAX {
        to_vec(controllers()[c])
    } else {
        Vec::new()
    }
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

// ---------------------------------------------------------------------------
// The `mask_to_string` / `mask_from_string` round trip.
// ---------------------------------------------------------------------------
/// Bit `i` of a 14-bit controller mask.
pub open spec fn has_bit32(m: u32, i: int) -> bool {
    (m >> (i as u32)) & 1 == 1
}

/// The length of the name of controller `c`.
spec fn cn_len(c: int) -> int {
    if c == 0 { 3 } else if c == 1 { 7 } else if c == 2 { 6 } else if c == 3 { 2 } else if c == 4 {
        5
    } else if c == 5 { 6 } else if c == 6 { 7 } else if c == 7 { 4 } else if c == 8 { 12 } else if c
        == 9 { 11 } else if c == 10 { 11 } else if c == 11 { 15 } else if c == 12 { 31 } else { 26 }
}

/// The first byte of the name of controller `c`.
spec fn cn_b0(c: int) -> u8 {
    if c == 0 { b'c' } else if c == 1 { b'c' } else if c == 2 { b'c' } else if c == 3 { b'i' } else if c
        == 4 { b'b' } else if c == 5 { b'm' } else if c == 6 { b'd' } else if c == 7 { b'p' } else {
        b'b'
    }
}

/// Byte 4 of the name of controller `c` (only meaningful where the name is
/// at least five bytes long).
spec fn cn_b4(c: int) -> u8 {
    if c == 1 { b'c' } else if c == 2 { b'e' } else if c == 4 { b'o' } else if c == 5 { b'r' } else if c
        == 6 { b'c' } else if c == 8 { b'f' } else if c == 9 { b'd' } else if c == 10 { b'f' } else if c
        == 11 { b's' } else if c == 12 { b'r' } else if c == 13 { b'b' } else { b'a' }
}

/// The length, first byte and byte 4 of each name, and that every byte is a
/// lowercase letter or `-`.
proof fn lemma_cn(c: int)
    requires
        0 <= c < 14,
    ensures
        cn_spec(c).len() == cn_len(c),
        cn_len(c) > 0,
        cn_spec(c)[0] == cn_b0(c),
        cn_len(c) >= 5 ==> cn_spec(c)[4] == cn_b4(c),
        forall|t: int| 0 <= t < cn_spec(c).len() ==> cn_byte_ok(#[trigger] cn_spec(c)[t]),
{
    if c == 0 {
    } else if c == 1 {
    } else if c == 2 {
    } else if c == 3 {
    } else if c == 4 {
    } else if c == 5 {
    } else if c == 6 {
    } else if c == 7 {
    } else if c == 8 {
    } else if c == 9 {
    } else if c == 10 {
    } else if c == 11 {
    } else if c == 12 {
    } else {
    }
}

/// The 14 controller names are pairwise distinct: the length, first byte and
/// byte 4 together tell them apart.
proof fn lemma_cn_distinct(i: int, j: int)
    requires
        0 <= i < 14,
        0 <= j < 14,
        i != j,
    ensures
        cn_spec(i) != cn_spec(j),
{
    lemma_cn(i);
    lemma_cn(j);
    // The fingerprint (length, byte 0, byte 4) is injective over 0..14.
    assert(cn_len(i) != cn_len(j) || cn_b0(i) != cn_b0(j) || (cn_len(i) >= 5 && cn_b4(i) != cn_b4(j)));
    if cn_spec(i) == cn_spec(j) {
        assert(cn_spec(i).len() == cn_spec(j).len());
        assert(cn_spec(i)[0] == cn_spec(j)[0]);
        if cn_len(i) >= 5 {
            assert(cn_spec(i)[4] == cn_spec(j)[4]);
        }
        assert(false);
    }
}

/// A lowercase letter or `-` is a plain byte for the word list's separators
/// and flags: not NUL, not a separator, and neither a backslash nor a quote
/// the flags give meaning.
proof fn lemma_byte_ok_plain(b: u8)
    requires
        cn_byte_ok(b),
    ensures
        plain_byte(seq![b' ', b'\t', b'\n', b'\r'], list_opts_spec(false), b),
{
}

/// `s` with `w` pushed holds `x` exactly when `s` did or `x` is `w`.
proof fn lemma_contains_push(s: Seq<Seq<u8>>, w: Seq<u8>, x: Seq<u8>)
    ensures
        s.push(w).contains(x) == (s.contains(x) || w == x),
{
    let t = s.push(w);
    if s.contains(x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(t[i] == x);
    }
    if w == x {
        assert(t[s.len() as int] == x);
    }
    if t.contains(x) {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
        if i < s.len() {
            assert(s[i] == x);
        }
    }
}

/// The names of the controllers whose bit is set in `mask`, among the first
/// `c`, in increasing order.
pub open spec fn sel(mask: u32, c: int) -> Seq<Seq<u8>>
    decreases c,
{
    if c <= 0 {
        Seq::empty()
    } else if has_bit32(mask, c - 1) {
        sel(mask, c - 1).push(cn_spec(c - 1))
    } else {
        sel(mask, c - 1)
    }
}

/// Pushing a word onto a `sep`-joined list appends `sep` and the word, or is
/// the word alone when the list was empty.
proof fn lemma_sp_join_push(ws: Seq<Seq<u8>>, w: Seq<u8>, sep: u8)
    ensures
        sp_join(ws.push(w), sep) == if ws.len() == 0 {
            w
        } else {
            sp_join(ws, sep) + seq![sep] + w
        },
    decreases ws.len(),
{
    let p = ws.push(w);
    if ws.len() == 0 {
        assert(p =~= seq![w]);
        assert(sp_join(p, sep) == w);
    } else if ws.len() == 1 {
        assert(p.len() == 2);
        assert(p[0] == ws[0]);
        assert(p.subrange(1, p.len() as int) =~= seq![w]);
        assert(sp_join(p.subrange(1, p.len() as int), sep) == w);
        assert(sp_join(ws, sep) == ws[0]);
        assert(sp_join(p, sep) =~= ws[0] + seq![sep] + w);
    } else {
        let tail = ws.subrange(1, ws.len() as int);
        lemma_sp_join_push(tail, w, sep);
        assert(p.len() >= 3);
        assert(p[0] == ws[0]);
        assert(p.subrange(1, p.len() as int) =~= tail.push(w));
        assert(sp_join(p, sep) == p[0] + seq![sep] + sp_join(tail.push(w), sep));
        assert(sp_join(ws, sep) == ws[0] + seq![sep] + sp_join(tail, sep));
        assert(sp_join(p, sep) =~= sp_join(ws, sep) + seq![sep] + w);
    }
}

/// `sel(mask, c)` has the name of controller `i` exactly when `i` is one of
/// the first `c` and its bit is set. The names being distinct is what makes
/// the "only when" direction hold.
proof fn lemma_sel_contains(mask: u32, c: int, i: int)
    requires
        0 <= c <= 14,
        0 <= i < 14,
    ensures
        sel(mask, c).contains(cn_spec(i)) == (i < c && has_bit32(mask, i)),
    decreases c,
{
    if c <= 0 {
    } else {
        lemma_sel_contains(mask, c - 1, i);
        if has_bit32(mask, c - 1) {
            assert(sel(mask, c) =~= sel(mask, c - 1).push(cn_spec(c - 1)));
            lemma_contains_push(sel(mask, c - 1), cn_spec(c - 1), cn_spec(i));
            if i != c - 1 {
                lemma_cn_distinct(i, c - 1);
            }
        }
    }
}

/// Every name in `sel(mask, c)` is non-empty and made of plain bytes, so the
/// word list splits it back ([`lemma_split_join`]).
proof fn lemma_sel_plain(mask: u32, c: int)
    requires
        0 <= c <= 14,
    ensures
        forall|k: int| 0 <= k < sel(mask, c).len() ==> (#[trigger] sel(mask, c)[k]).len() > 0,
        forall|k: int, t: int|
            0 <= k < sel(mask, c).len() && 0 <= t < sel(mask, c)[k].len()
                ==> plain_byte(seq![b' ', b'\t', b'\n', b'\r'], list_opts_spec(false), #[trigger] sel(mask, c)[k][t]),
    decreases c,
{
    if c <= 0 {
    } else {
        lemma_sel_plain(mask, c - 1);
        if has_bit32(mask, c - 1) {
            let prev = sel(mask, c - 1);
            assert(sel(mask, c) =~= prev.push(cn_spec(c - 1)));
            lemma_cn(c - 1);
            assert forall|k: int, t: int|
                0 <= k < sel(mask, c).len() && 0 <= t < sel(mask, c)[k].len() implies
                plain_byte(seq![b' ', b'\t', b'\n', b'\r'], list_opts_spec(false), #[trigger] sel(mask, c)[k][t]) by {
                if k < prev.len() {
                    assert(sel(mask, c)[k] == prev[k]);
                } else {
                    assert(sel(mask, c)[k] == cn_spec(c - 1));
                    assert(cn_byte_ok(cn_spec(c - 1)[t]));
                    lemma_byte_ok_plain(cn_spec(c - 1)[t]);
                }
            }
            assert forall|k: int| 0 <= k < sel(mask, c).len() implies (#[trigger] sel(mask, c)[k]).len() > 0 by {
                if k < prev.len() {
                    assert(sel(mask, c)[k] == prev[k]);
                } else {
                    assert(sel(mask, c)[k] == cn_spec(c - 1));
                }
            }
        }
    }
}

/// `has_bit` on the 64-bit flag word and [`has_bit32`] on its cast to 32
/// bits agree on every bit below 32.
proof fn lemma_hb32(m: u32, i: int)
    requires
        0 <= i < 32,
    ensures
        has_bit(m as u64, i) == has_bit32(m, i),
{
    let k: u64 = i as u64;
    assert((i as u32) == (k as u32));
    assert(((m as u64) >> k) & 1 == 1 <==> (m >> (k as u32)) & 1 == 1) by (bit_vector)
        requires
            k < 32,
    ;
}

/// Two 14-bit words that agree on bits 0..14 are equal.
proof fn lemma_eq14(a: u64, b: u64)
    requires
        a < (1u64 << 14),
        b < (1u64 << 14),
        forall|i: int| 0 <= i < 14 ==> #[trigger] has_bit(a, i) == has_bit(b, i),
    ensures
        a == b,
{
    assert(has_bit(a, 0) == has_bit(b, 0));
    assert(has_bit(a, 1) == has_bit(b, 1));
    assert(has_bit(a, 2) == has_bit(b, 2));
    assert(has_bit(a, 3) == has_bit(b, 3));
    assert(has_bit(a, 4) == has_bit(b, 4));
    assert(has_bit(a, 5) == has_bit(b, 5));
    assert(has_bit(a, 6) == has_bit(b, 6));
    assert(has_bit(a, 7) == has_bit(b, 7));
    assert(has_bit(a, 8) == has_bit(b, 8));
    assert(has_bit(a, 9) == has_bit(b, 9));
    assert(has_bit(a, 10) == has_bit(b, 10));
    assert(has_bit(a, 11) == has_bit(b, 11));
    assert(has_bit(a, 12) == has_bit(b, 12));
    assert(has_bit(a, 13) == has_bit(b, 13));
    assert(a == b) by (bit_vector)
        requires
            a < (1u64 << 14),
            b < (1u64 << 14),
            (a >> 0u64) & 1 == 1 <==> (b >> 0u64) & 1 == 1,
            (a >> 1u64) & 1 == 1 <==> (b >> 1u64) & 1 == 1,
            (a >> 2u64) & 1 == 1 <==> (b >> 2u64) & 1 == 1,
            (a >> 3u64) & 1 == 1 <==> (b >> 3u64) & 1 == 1,
            (a >> 4u64) & 1 == 1 <==> (b >> 4u64) & 1 == 1,
            (a >> 5u64) & 1 == 1 <==> (b >> 5u64) & 1 == 1,
            (a >> 6u64) & 1 == 1 <==> (b >> 6u64) & 1 == 1,
            (a >> 7u64) & 1 == 1 <==> (b >> 7u64) & 1 == 1,
            (a >> 8u64) & 1 == 1 <==> (b >> 8u64) & 1 == 1,
            (a >> 9u64) & 1 == 1 <==> (b >> 9u64) & 1 == 1,
            (a >> 10u64) & 1 == 1 <==> (b >> 10u64) & 1 == 1,
            (a >> 11u64) & 1 == 1 <==> (b >> 11u64) & 1 == 1,
            (a >> 12u64) & 1 == 1 <==> (b >> 12u64) & 1 == 1,
            (a >> 13u64) & 1 == 1 <==> (b >> 13u64) & 1 == 1,
    ;
}

/// Testing bit `c` with a mask of one bit is testing bit `c`.
proof fn lemma_mask_bit(mask: u32, c: u32)
    requires
        c < 32,
    ensures
        (mask & (1u32 << c) != 0) == ((mask >> c) & 1 == 1),
{
    assert((mask & (1u32 << c) != 0) == ((mask >> c) & 1 == 1)) by (bit_vector)
        requires
            c < 32,
    ;
}

/// `cg_mask_to_string()`: the names of the controllers in `mask`, with a
/// space between them. `None` is upstream's `NULL`, for an empty mask.
/// Bits above the controllers are ignored; a mask of such bits alone, on
/// which upstream's `assert()` fails, gives `None` too.
// port: src/basic/cgroup-util.c cg_mask_to_string tested=cgroup_differential
pub fn mask_to_string(mask: u32) -> (r: Option<Vec<u8>>)
    ensures
        mask & MASK_ALL != 0 ==> r is Some,
        r matches Some(s) ==> s@ == sp_join(sel(mask, 14), b' '),
{
    if mask & MASK_ALL == 0 {
        return None;
    }
    let mut s: Vec<u8> = Vec::new();
    let mut space = false;
    let mut c: usize = 0;
    assert(sel(mask, 0) =~= Seq::<Seq<u8>>::empty());
    assert(s@ =~= sp_join(sel(mask, 0), b' '));
    while c < CONTROLLER_MAX
        invariant
            c <= CONTROLLER_MAX,
            s@ == sp_join(sel(mask, c as int), b' '),
            space == (sel(mask, c as int).len() > 0),
        decreases CONTROLLER_MAX - c,
    {
        let ghost prev = sel(mask, c as int);
        proof {
            lemma_mask_bit(mask, c as u32);
            assert((c as int) as u32 == c as u32);
            assert(sel(mask, c + 1) == if has_bit32(mask, c as int) {
                prev.push(cn_spec(c as int))
            } else {
                prev
            });
        }
        if mask & (1u32 << (c as u32)) != 0 {
            let ghost before = s@;
            if space {
                s.push(b' ');
            }
            let k = controller_name(c);
            append(&mut s, k.as_slice());
            proof {
                lemma_sp_join_push(prev, cn_spec(c as int), b' ');
                if space {
                    assert(s@ =~= (before + seq![b' ']) + k@);
                    assert(s@ =~= sp_join(prev, b' ') + seq![b' '] + cn_spec(c as int));
                } else {
                    assert(prev.len() == 0);
                    assert(before =~= sp_join(prev, b' '));
                    assert(s@ =~= before + k@);
                    assert(s@ =~= cn_spec(c as int));
                }
                assert(s@ =~= sp_join(prev.push(cn_spec(c as int)), b' '));
            }
            space = true;
        }
        c += 1;
    }
    assert(c == CONTROLLER_MAX);
    Some(s)
}

/// `cg_mask_from_string()`: the mask of the controllers named in `s`.
/// Words that name none are skipped.
// port: src/basic/cgroup-util.c cg_mask_from_string tested=cgroup_differential
pub fn mask_from_string(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r matches Ok(m) ==> m <= MASK_ALL,
        r is Err == list_words(s@, false) is Err,
        list_words(s@, false) matches Ok(words) ==> r matches Ok(m) && (m & MASK_MEMORY != 0 <==> words.contains(
            memory_name(),
        )),
        list_words(s@, false) matches Ok(words) ==> r matches Ok(m) && (forall|i: int|
            0 <= i < CONTROLLER_MAX ==> #[trigger] has_bit(m as u64, i) == words.contains(cn_spec(i))),
{
    let names = controllers();
    let f = listed_flags(s, &names, false);
    if f.failed {
        return Err(EINVAL);
    }
    let bits = f.bits;
    assert(1u64 << 14u64 == 0x4000) by (bit_vector);
    assert(has_bit(bits, MEMORY as int) == (bits as u32 & MASK_MEMORY != 0)) by {
        assert((bits >> 5u64) & 1 == 1 <==> (bits as u32) & 0x20u32 != 0) by (bit_vector);
    }
    assert(list_words(s@, false) matches Ok(words) ==> has_bit(bits, MEMORY as int) == words.contains(
        names@[MEMORY as int]@,
    ));
    // The cast to u32 keeps all 14 bits (the table has 14 names, so
    // `bits < 2^14`); `names[i]` is `cn_spec(i)`.
    assert((bits as u32) as u64 == bits) by {
        assert(bits < 0x4000u64);
    }
    assert forall|i: int| 0 <= i < CONTROLLER_MAX && list_words(s@, false) is Ok implies
        #[trigger] has_bit((bits as u32) as u64, i) == list_words(s@, false)->Ok_0.contains(cn_spec(i)) by {
        assert(names@[i]@ == cn_spec(i));
    }
    Ok(bits as u32)
}

/// The heart of the round trip. For a mask whose set bits are all
/// controller bits, a word count `m` that has, below bit 14, exactly the
/// bits of the names in `sel(mask, 14)` (the names [`mask_to_string`] joins)
/// is `mask` itself. [`mask_to_string`] writes `sp_join(sel(mask, 14), ' ')`
/// and [`mask_from_string`] reads bit `i` as `words.contains(cn_spec(i))`,
/// so this closes `cg_mask_from_string(cg_mask_to_string(mask)) == mask`.
pub proof fn lemma_mask_roundtrip(mask: u32, m: u32)
    requires
        mask & MASK_ALL == mask,
        m <= MASK_ALL,
        forall|i: int|
            0 <= i < CONTROLLER_MAX ==> #[trigger] has_bit(m as u64, i) == sel(mask, 14).contains(
                cn_spec(i),
            ),
    ensures
        m == mask,
{
    assert(mask <= MASK_ALL) by {
        assert((mask & MASK_ALL) <= MASK_ALL) by (bit_vector);
    }
    assert(1u64 << 14u64 == 0x4000) by (bit_vector);
    assert((m as u64) < (1u64 << 14));
    assert((mask as u64) < (1u64 << 14));
    assert forall|i: int| 0 <= i < 14 implies #[trigger] has_bit(m as u64, i) == has_bit(
        mask as u64,
        i,
    ) by {
        lemma_sel_contains(mask, 14, i);
        lemma_hb32(mask, i);
    }
    lemma_eq14(m as u64, mask as u64);
}

/// That the join a mask produces splits back into the controller names.
proof fn lemma_mask_words(mask: u32, s: Seq<u8>)
    requires
        s == sp_join(sel(mask, 14), b' '),
    ensures
        list_words(s, false) == Ok::<Seq<Seq<u8>>, crate::words::ExtractError>(sel(mask, 14)),
{
    lemma_sel_plain(mask, 14);
    assert(is_sep_spec(seq![b' ', b'\t', b'\n', b'\r'], b' '));
    lemma_split_join(seq![b' ', b'\t', b'\n', b'\r'], list_opts_spec(false), sel(mask, 14), b' ');
}

/// Reading a controller mask back from its string gives the mask again, for
/// any mask whose set bits are all controller bits:
/// `cg_mask_from_string(cg_mask_to_string(mask)) == mask`. See
/// [`lemma_mask_roundtrip`].
pub fn mask_roundtrip(mask: u32) -> (r: Result<u32, i32>)
    requires
        mask != 0,
        mask & MASK_ALL == mask,
    ensures
        r == Ok::<u32, i32>(mask),
{
    assert(mask & MASK_ALL != 0);
    let o = mask_to_string(mask);
    let v = match o {
        Some(v) => v,
        None => {
            proof {
                assert(false);
            }
            Vec::new()
        },
    };
    assert(v@ == sp_join(sel(mask, 14), b' '));
    proof {
        lemma_mask_words(mask, v@);
    }
    let res = mask_from_string(v.as_slice());
    proof {
        assert(res is Ok);
        let m = res->Ok_0;
        lemma_mask_roundtrip(mask, m);
    }
    res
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
        r > 0 ==> r < cgroup.len() && cgroup[r as int] == b'/',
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
