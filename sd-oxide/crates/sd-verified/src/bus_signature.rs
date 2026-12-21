// SPDX-License-Identifier: LGPL-2.1-or-later
//! D-Bus type codes and signatures: `bus_type_is_valid()`,
//! `bus_type_is_basic()`, `bus_type_is_trivial()`,
//! `bus_type_is_container()`, `bus_type_get_alignment()` and
//! `bus_type_get_size()` of systemd v263's
//! `src/libsystemd/sd-bus/bus-type.c`, and `signature_element_length()`,
//! `signature_is_single()`, `signature_is_pair()` and
//! `signature_is_valid()` of `bus-signature.c`.
//!
//! A signature is a slice of bytes without its NUL, as a C string gives
//! it. A NUL byte inside the slice is not a type code, so such a slice is
//! not a signature (C would stop reading there).
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends, and the recursion of
//!   [`element_length_at`] is at most 65 calls deep whatever the input (32
//!   arrays and 32 structs or dict entries around one element);
//! - [`element_length_at`] returns `elem_len()`, [`is_single`]
//!   `single_spec()`, [`is_pair`] `pair_spec()` and [`is_valid`]
//!   `valid_spec()`, which follow upstream's code;
//! - those are the grammar of the D-Bus specification ("Type System",
//!   "Container types", "Valid Signatures"), written down separately as
//!   `g_single()`, `g_seq()` and `g_top()` with no reference to how a
//!   signature is scanned: `lemma_single_is_grammar` and
//!   `lemma_valid_is_grammar` show that a signature is accepted exactly if
//!   the grammar derives it. The grammar says: a single complete type is
//!   a basic type code, `v`, `a` and a single complete type, `(`, one or
//!   more single complete types and `)`, or, where a dict entry may
//!   stand, `{`, a basic type code, a single complete type and `}`; at
//!   most 32 `a` and at most 32 `(` or `{` are open around any type code;
//!   a signature is a sequence of single complete types of at most 255
//!   bytes;
//! - a valid signature has at most 255 bytes (`lemma_valid_length`) and
//!   what is valid without dict entries at the top is valid with them
//!   (`lemma_valid_monotone`).
//!
//! Where v263 and the specification differ, the code follows v263 and the
//! grammar above is v263's: `signature_is_valid(s, true)`, which is what a
//! message's `SIGNATURE` header field and a value of type `g` are checked
//! with, takes a dict entry as a complete type of its own, outside any
//! array (`{ss}`, `i{sv}`), where the specification allows it as the
//! element type of an array only. And `{` counts towards the 32 "open
//! parentheses".
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::question_mark
)]

use vstd::prelude::*;

verus! {

/// `SD_BUS_MAXIMUM_SIGNATURE_LENGTH`.
pub const MAX_SIGNATURE: usize = 255;

/// A basic type: `ybnqiuxtdsogh`.
pub open spec fn basic_spec(c: u8) -> bool {
    c == b'y' || c == b'b' || c == b'n' || c == b'q' || c == b'i' || c == b'u' || c == b'x' || c == b't'
        || c == b'd' || c == b's' || c == b'o' || c == b'g' || c == b'h'
}

/// A fixed-size type: `ybnqiuxtd`.
pub open spec fn trivial_spec(c: u8) -> bool {
    c == b'y' || c == b'b' || c == b'n' || c == b'q' || c == b'i' || c == b'u' || c == b'x' || c == b't'
        || c == b'd'
}

/// `bus_type_is_basic()`.
// port: src/libsystemd/sd-bus/bus-type.c bus_type_is_basic
pub fn is_basic(c: u8) -> (r: bool)
    ensures
        r == basic_spec(c),
{
    c == b'y' || c == b'b' || c == b'n' || c == b'q' || c == b'i' || c == b'u' || c == b'x' || c == b't'
        || c == b'd' || c == b's' || c == b'o' || c == b'g' || c == b'h'
}

/// `bus_type_is_trivial()`.
// port: src/libsystemd/sd-bus/bus-type.c bus_type_is_trivial
pub fn is_trivial(c: u8) -> (r: bool)
    ensures
        r == trivial_spec(c),
        r ==> basic_spec(c),
{
    c == b'y' || c == b'b' || c == b'n' || c == b'q' || c == b'i' || c == b'u' || c == b'x' || c == b't'
        || c == b'd'
}

/// `bus_type_is_container()`: `a`, `v`, `r` and `e`, the codes that stand
/// for a struct and a dict entry in the API (not in signatures).
// port: src/libsystemd/sd-bus/bus-type.c bus_type_is_container
pub fn is_container(c: u8) -> (r: bool)
    ensures
        r == (c == b'a' || c == b'v' || c == b'r' || c == b'e'),
{
    c == b'a' || c == b'v' || c == b'r' || c == b'e'
}

/// `bus_type_is_valid()`: a basic type or a container.
// port: src/libsystemd/sd-bus/bus-type.c bus_type_is_valid
pub fn is_valid_type(c: u8) -> (r: bool)
    ensures
        r == (basic_spec(c) || c == b'a' || c == b'v' || c == b'r' || c == b'e'),
{
    is_basic(c) || is_container(c)
}

/// The alignment of a value of the type, `None` for what is not a type.
pub open spec fn alignment_spec(c: u8) -> Option<usize> {
    if c == b'y' || c == b'g' || c == b'v' {
        Some(1usize)
    } else if c == b'n' || c == b'q' {
        Some(2usize)
    } else if c == b'b' || c == b'i' || c == b'u' || c == b's' || c == b'o' || c == b'a' || c == b'h' {
        Some(4usize)
    } else if c == b'x' || c == b't' || c == b'd' || c == b'r' || c == b'(' || c == b'e' || c == b'{' {
        Some(8usize)
    } else {
        None
    }
}

/// `bus_type_get_alignment()`.
// port: src/libsystemd/sd-bus/bus-type.c bus_type_get_alignment
pub fn alignment(c: u8) -> (r: Option<usize>)
    ensures
        r == alignment_spec(c),
        r matches Some(a) ==> a == 1 || a == 2 || a == 4 || a == 8,
        basic_spec(c) ==> r.is_some(),
{
    if c == b'y' || c == b'g' || c == b'v' {
        Some(1)
    } else if c == b'n' || c == b'q' {
        Some(2)
    } else if c == b'b' || c == b'i' || c == b'u' || c == b's' || c == b'o' || c == b'a' || c == b'h' {
        Some(4)
    } else if c == b'x' || c == b't' || c == b'd' || c == b'r' || c == b'(' || c == b'e' || c == b'{' {
        Some(8)
    } else {
        None
    }
}

/// The size of a value of a fixed-size type (`h` included).
pub open spec fn size_spec(c: u8) -> Option<usize> {
    if c == b'y' {
        Some(1usize)
    } else if c == b'n' || c == b'q' {
        Some(2usize)
    } else if c == b'b' || c == b'i' || c == b'u' || c == b'h' {
        Some(4usize)
    } else if c == b'x' || c == b't' || c == b'd' {
        Some(8usize)
    } else {
        None
    }
}

/// `bus_type_get_size()`.
// port: src/libsystemd/sd-bus/bus-type.c bus_type_get_size
pub fn size(c: u8) -> (r: Option<usize>)
    ensures
        r == size_spec(c),
        r matches Some(a) ==> (a == 1 || a == 2 || a == 4 || a == 8) && alignment_spec(c) == Some(a),
        (trivial_spec(c) || c == b'h') <==> r.is_some(),
{
    if c == b'y' {
        Some(1)
    } else if c == b'n' || c == b'q' {
        Some(2)
    } else if c == b'b' || c == b'i' || c == b'u' || c == b'h' {
        Some(4)
    } else if c == b'x' || c == b't' || c == b'd' {
        Some(8)
    } else {
        None
    }
}

/// `signature_element_length_internal()` as a function of the string
/// that starts at the element: the length of the single complete type at
/// the start of `s`.
pub open spec fn elem_len(s: Seq<u8>, allow: bool, ad: nat, sd: nat) -> Option<nat>
    decreases s.len(), 0nat,
{
    if s.len() == 0 {
        None
    } else if basic_spec(s[0]) || s[0] == b'v' {
        Some(1nat)
    } else if s[0] == b'a' {
        if ad >= 32 {
            None
        } else {
            match elem_len(s.skip(1), true, ad + 1, sd) {
                Some(t) => Some(t + 1),
                None => None,
            }
        }
    } else if s[0] == b'(' {
        if sd >= 32 {
            None
        } else {
            match members_len(s.skip(1), ad, sd + 1) {
                Some(n) => if n >= 1 {
                    Some(n + 2)
                } else {
                    None
                },
                None => None,
            }
        }
    } else if s[0] == b'{' && allow {
        if sd >= 32 || s.len() < 2 || !basic_spec(s[1]) {
            None
        } else {
            match elem_len(s.skip(2), false, ad, sd + 1) {
                Some(t) => if t + 2 < s.len() && s[t as int + 2] == b'}' {
                    Some(t + 3)
                } else {
                    None
                },
                None => None,
            }
        }
    } else {
        None
    }
}

/// The length of the members of a struct up to its `)`.
pub open spec fn members_len(s: Seq<u8>, ad: nat, sd: nat) -> Option<nat>
    decreases s.len(), 1nat,
{
    if s.len() == 0 {
        None
    } else if s[0] == b')' {
        Some(0nat)
    } else {
        match elem_len(s, false, ad, sd) {
            Some(t) => if 1 <= t <= s.len() {
                match members_len(s.skip(t as int), ad, sd) {
                    Some(n) => Some(t + n),
                    None => None,
                }
            } else {
                None
            },
            None => None,
        }
    }
}

/// All of `s` is single complete types, one after the other.
pub open spec fn all_elems(s: Seq<u8>, allow: bool) -> bool
    decreases s.len(),
{
    s.len() == 0 || match elem_len(s, allow, 0, 0) {
        Some(t) => 1 <= t <= s.len() && all_elems(s.skip(t as int), allow),
        None => false,
    }
}

/// `signature_is_valid()`.
pub open spec fn valid_spec(s: Seq<u8>, allow: bool) -> bool {
    all_elems(s, allow) && s.len() <= 255
}

/// `signature_is_single()`.
pub open spec fn single_spec(s: Seq<u8>, allow: bool) -> bool {
    elem_len(s, allow, 0, 0) == Some(s.len())
}

/// `signature_is_pair()`.
pub open spec fn pair_spec(s: Seq<u8>) -> bool {
    s.len() >= 1 && basic_spec(s[0]) && single_spec(s.skip(1), false)
}

pub open spec fn opt_nat(r: Option<usize>) -> Option<nat> {
    match r {
        Some(l) => Some(l as nat),
        None => None,
    }
}

pub proof fn lemma_bounds(s: Seq<u8>, allow: bool, ad: nat, sd: nat)
    ensures
        elem_len(s, allow, ad, sd) matches Some(l) ==> 1 <= l <= s.len(),
    decreases s.len(), 0nat,
{
    if s.len() == 0 {
    } else if basic_spec(s[0]) || s[0] == b'v' {
    } else if s[0] == b'a' {
        if ad < 32 {
            lemma_bounds(s.skip(1), true, ad + 1, sd);
        }
    } else if s[0] == b'(' {
        if sd < 32 {
            lemma_members_bounds(s.skip(1), ad, sd + 1);
        }
    } else if s[0] == b'{' && allow {
        if !(sd >= 32 || s.len() < 2 || !basic_spec(s[1])) {
            lemma_bounds(s.skip(2), false, ad, sd + 1);
        }
    }
}

pub proof fn lemma_members_bounds(s: Seq<u8>, ad: nat, sd: nat)
    ensures
        members_len(s, ad, sd) matches Some(n) ==> n < s.len() && s[n as int] == b')',
    decreases s.len(), 1nat,
{
    if s.len() == 0 {
    } else if s[0] == b')' {
    } else {
        match elem_len(s, false, ad, sd) {
            Some(t) => {
                if 1 <= t <= s.len() {
                    lemma_members_bounds(s.skip(t as int), ad, sd);
                }
            },
            None => {},
        }
    }
}

/// `signature_element_length_internal()`: the length of the single
/// complete type that starts at `s[i]`, `None` for upstream's `-EINVAL`.
// port: src/libsystemd/sd-bus/bus-signature.c signature_element_length_internal
pub fn element_length_at(s: &[u8], i: usize, allow_dict_entry: bool, array_depth: u32, struct_depth: u32) -> (r: Option<usize>)
    requires
        i <= s.len(),
        array_depth <= 32,
        struct_depth <= 32,
    ensures
        opt_nat(r) == elem_len(s@.skip(i as int), allow_dict_entry, array_depth as nat, struct_depth as nat),
        r matches Some(l) ==> 1 <= l && i + l <= s.len(),
    decreases 64 - array_depth - struct_depth,
{
    let ghost rest = s@.skip(i as int);
    if i >= s.len() {
        return None;
    }
    let c = s[i];
    if is_basic(c) || c == b'v' {
        return Some(1);
    }
    if c == b'a' {
        if array_depth >= 32 {
            return None;
        }
        assert(rest.skip(1) =~= s@.skip(i + 1));
        return match element_length_at(s, i + 1, true, array_depth + 1, struct_depth) {
            Some(t) => Some(t + 1),
            None => None,
        };
    }
    if c == b'(' {
        if struct_depth >= 32 {
            return None;
        }
        let mut p = i + 1;
        assert(rest.skip(1) =~= s@.skip(p as int));
        assert(rest[0] == b'(');
        loop
            invariant
                i + 1 <= p <= s.len(),
                i < s.len(),
                rest[0] == b'(',
                !basic_spec(rest[0]),
                struct_depth < 32,
                array_depth <= 32,
                rest == s@.skip(i as int),
                match members_len(s@.skip(p as int), array_depth as nat, (struct_depth + 1) as nat) {
                    Some(n) => members_len(rest.skip(1), array_depth as nat, (struct_depth + 1) as nat) == Some(
                        (n + p - (i + 1)) as nat,
                    ),
                    None => members_len(rest.skip(1), array_depth as nat, (struct_depth + 1) as nat).is_none(),
                },
            ensures
                p < s.len(),
                members_len(rest.skip(1), array_depth as nat, (struct_depth + 1) as nat) == Some((p - (i + 1)) as nat),
            decreases s.len() - p,
        {
            let ghost here = s@.skip(p as int);
            if p >= s.len() {
                assert(here.len() == 0);
                return None;
            }
            assert(here[0] == s[p as int]);
            if s[p] == b')' {
                break;
            }
            match element_length_at(s, p, false, array_depth, struct_depth + 1) {
                Some(t) => {
                    assert(here.skip(t as int) =~= s@.skip(p + t));
                    p += t;
                },
                None => {
                    return None;
                },
            }
        }
        if p - i < 2 {
            return None;
        }
        return Some(p - i + 1);
    }
    if c == b'{' && allow_dict_entry {
        if struct_depth >= 32 || i + 1 >= s.len() || !is_basic(s[i + 1]) {
            return None;
        }
        assert(rest.skip(2) =~= s@.skip(i + 2));
        return match element_length_at(s, i + 2, false, array_depth, struct_depth + 1) {
            Some(t) => {
                if i + 2 + t < s.len() && s[i + 2 + t] == b'}' {
                    Some(t + 3)
                } else {
                    None
                }
            },
            None => None,
        };
    }
    None
}

/// `signature_element_length()`: the length of the single complete type
/// at the start of `s`.
// port: src/libsystemd/sd-bus/bus-signature.c signature_element_length
pub fn element_length(s: &[u8]) -> (r: Option<usize>)
    ensures
        opt_nat(r) == elem_len(s@, true, 0, 0),
        r matches Some(l) ==> 1 <= l <= s.len(),
{
    assert(s@.skip(0) =~= s@);
    element_length_at(s, 0, true, 0, 0)
}

/// `signature_is_single()`: `s` is one single complete type.
// port: src/libsystemd/sd-bus/bus-signature.c signature_is_single
pub fn is_single(s: &[u8], allow_dict_entry: bool) -> (r: bool)
    ensures
        r == single_spec(s@, allow_dict_entry),
{
    assert(s@.skip(0) =~= s@);
    match element_length_at(s, 0, allow_dict_entry, 0, 0) {
        Some(t) => t == s.len(),
        None => false,
    }
}

/// `signature_is_pair()`: a basic type and one single complete type,
/// the contents of a dict entry.
// port: src/libsystemd/sd-bus/bus-signature.c signature_is_pair
pub fn is_pair(s: &[u8]) -> (r: bool)
    ensures
        r == pair_spec(s@),
{
    if s.len() == 0 || !is_basic(s[0]) {
        return false;
    }
    match element_length_at(s, 1, false, 0, 0) {
        Some(t) => t == s.len() - 1,
        None => false,
    }
}

/// `signature_is_valid()`: `s` is a sequence of single complete types of
/// at most 255 bytes.
// port: src/libsystemd/sd-bus/bus-signature.c signature_is_valid
pub fn is_valid(s: &[u8], allow_dict_entry: bool) -> (r: bool)
    ensures
        r == valid_spec(s@, allow_dict_entry),
{
    let mut p: usize = 0;
    assert(s@.skip(0) =~= s@);
    while p < s.len()
        invariant
            p <= s.len(),
            all_elems(s@, allow_dict_entry) == all_elems(s@.skip(p as int), allow_dict_entry),
        decreases s.len() - p,
    {
        match element_length_at(s, p, allow_dict_entry, 0, 0) {
            Some(t) => {
                assert(s@.skip(p as int).skip(t as int) =~= s@.skip(p + t));
                p += t;
            },
            None => {
                return false;
            },
        }
    }
    s.len() <= MAX_SIGNATURE
}

// ---------------------------------------------------------------------------
// The grammar, and that the functions above decide it.
// ---------------------------------------------------------------------------

/// `s` is a single complete type with `ad` arrays and `sd` structs or
/// dict entries open around it; `allow`: it may be a dict entry.
pub open spec fn g_single(s: Seq<u8>, allow: bool, ad: nat, sd: nat) -> bool
    decreases s.len(), 0nat,
{
    ||| (s.len() == 1 && (basic_spec(s[0]) || s[0] == b'v'))
    ||| (s.len() >= 2 && s[0] == b'a' && ad < 32 && g_single(s.skip(1), true, ad + 1, sd))
    ||| (s.len() >= 3 && s[0] == b'(' && s[s.len() - 1] == b')' && sd < 32 && g_seq(
        s.subrange(1, s.len() - 1),
        ad,
        sd + 1,
    ))
    ||| (allow && s.len() >= 4 && s[0] == b'{' && s[s.len() - 1] == b'}' && sd < 32 && basic_spec(s[1])
        && g_single(s.subrange(2, s.len() - 1), false, ad, sd + 1))
}

/// `s` is one or more single complete types, none a dict entry.
pub open spec fn g_seq(s: Seq<u8>, ad: nat, sd: nat) -> bool
    decreases s.len(), 1nat,
{
    exists|k: int|
        1 <= k <= s.len() && g_single(#[trigger] s.take(k), false, ad, sd) && (k == s.len() || g_seq(
            s.skip(k),
            ad,
            sd,
        ))
}

/// `s` is zero or more single complete types at the top level.
pub open spec fn g_top(s: Seq<u8>, allow: bool) -> bool
    decreases s.len(),
{
    s.len() == 0 || exists|k: int|
        1 <= k <= s.len() && g_single(#[trigger] s.take(k), allow, 0, 0) && g_top(s.skip(k), allow)
}

/// What the scan of an element reads is the element alone: another
/// string that starts with the same bytes gives the same length.
pub proof fn lemma_prefix(s: Seq<u8>, t: Seq<u8>, allow: bool, ad: nat, sd: nat)
    requires
        elem_len(s, allow, ad, sd).is_some(),
        t.len() >= elem_len(s, allow, ad, sd).unwrap(),
        t.take(elem_len(s, allow, ad, sd).unwrap() as int) == s.take(elem_len(s, allow, ad, sd).unwrap() as int),
    ensures
        elem_len(t, allow, ad, sd) == elem_len(s, allow, ad, sd),
    decreases s.len(), 0nat,
{
    let l = elem_len(s, allow, ad, sd).unwrap() as int;
    lemma_bounds(s, allow, ad, sd);
    assert(t[0] == t.take(l)[0]);
    assert(s[0] == s.take(l)[0]);
    if basic_spec(s[0]) || s[0] == b'v' {
    } else if s[0] == b'a' {
        lemma_bounds(s.skip(1), true, ad + 1, sd);
        assert forall|j: int| 0 <= j < l - 1 implies #[trigger] t.skip(1).take(l - 1)[j] == s.skip(1).take(l - 1)[j] by {
            assert(t.take(l)[j + 1] == s.take(l)[j + 1]);
        }
        assert(t.skip(1).take(l - 1) =~= s.skip(1).take(l - 1));
        lemma_prefix(s.skip(1), t.skip(1), true, ad + 1, sd);
    } else if s[0] == b'(' {
        let n = members_len(s.skip(1), ad, sd + 1).unwrap() as int;
        lemma_members_bounds(s.skip(1), ad, sd + 1);
        assert forall|j: int| 0 <= j < n + 1 implies #[trigger] t.skip(1).take(n + 1)[j] == s.skip(1).take(n + 1)[j] by {
            assert(t.take(l)[j + 1] == s.take(l)[j + 1]);
        }
        assert(t.skip(1).take(n + 1) =~= s.skip(1).take(n + 1));
        lemma_members_prefix(s.skip(1), t.skip(1), ad, sd + 1);
    } else {
        let v = elem_len(s.skip(2), false, ad, sd + 1).unwrap() as int;
        lemma_bounds(s.skip(2), false, ad, sd + 1);
        assert(t[1] == t.take(l)[1]);
        assert(s[1] == s.take(l)[1]);
        assert(t[v + 2] == t.take(l)[v + 2]);
        assert(s[v + 2] == s.take(l)[v + 2]);
        assert forall|j: int| 0 <= j < v implies #[trigger] t.skip(2).take(v)[j] == s.skip(2).take(v)[j] by {
            assert(t.take(l)[j + 2] == s.take(l)[j + 2]);
        }
        assert(t.skip(2).take(v) =~= s.skip(2).take(v));
        lemma_prefix(s.skip(2), t.skip(2), false, ad, sd + 1);
    }
}

pub proof fn lemma_members_prefix(s: Seq<u8>, t: Seq<u8>, ad: nat, sd: nat)
    requires
        members_len(s, ad, sd).is_some(),
        t.len() >= members_len(s, ad, sd).unwrap() + 1,
        t.take(members_len(s, ad, sd).unwrap() as int + 1) == s.take(members_len(s, ad, sd).unwrap() as int + 1),
    ensures
        members_len(t, ad, sd) == members_len(s, ad, sd),
    decreases s.len(), 1nat,
{
    let n = members_len(s, ad, sd).unwrap() as int;
    lemma_members_bounds(s, ad, sd);
    assert(t[0] == t.take(n + 1)[0]);
    assert(s[0] == s.take(n + 1)[0]);
    if s[0] == b')' {
    } else {
        let e = elem_len(s, false, ad, sd).unwrap() as int;
        lemma_members_bounds(s.skip(e), ad, sd);
        let rest = n - e;
        assert forall|j: int| 0 <= j < e implies #[trigger] t.take(e)[j] == s.take(e)[j] by {
            assert(t.take(n + 1)[j] == s.take(n + 1)[j]);
        }
        assert(t.take(e) =~= s.take(e));
        lemma_prefix(s, t, false, ad, sd);
        assert forall|j: int| 0 <= j < rest + 1 implies #[trigger] t.skip(e).take(rest + 1)[j] == s.skip(e).take(rest + 1)[j] by {
            assert(t.take(n + 1)[j + e] == s.take(n + 1)[j + e]);
        }
        assert(t.skip(e).take(rest + 1) =~= s.skip(e).take(rest + 1));
        lemma_members_prefix(s.skip(e), t.skip(e), ad, sd);
    }
}

/// What the scan accepts as an element, the grammar derives.
pub proof fn lemma_sound(s: Seq<u8>, allow: bool, ad: nat, sd: nat)
    requires
        elem_len(s, allow, ad, sd).is_some(),
    ensures
        elem_len(s, allow, ad, sd).unwrap() <= s.len(),
        g_single(s.take(elem_len(s, allow, ad, sd).unwrap() as int), allow, ad, sd),
    decreases s.len(), 0nat,
{
    let l = elem_len(s, allow, ad, sd).unwrap() as int;
    lemma_bounds(s, allow, ad, sd);
    let e = s.take(l);
    if basic_spec(s[0]) || s[0] == b'v' {
    } else if s[0] == b'a' {
        lemma_sound(s.skip(1), true, ad + 1, sd);
        assert(e.skip(1) =~= s.skip(1).take(l - 1));
    } else if s[0] == b'(' {
        let n = members_len(s.skip(1), ad, sd + 1).unwrap() as int;
        lemma_members_bounds(s.skip(1), ad, sd + 1);
        lemma_members_sound(s.skip(1), ad, sd + 1);
        assert(e.subrange(1, e.len() - 1) =~= s.skip(1).take(n));
        assert(e[e.len() - 1] == s.skip(1)[n]);
    } else {
        let v = elem_len(s.skip(2), false, ad, sd + 1).unwrap() as int;
        lemma_sound(s.skip(2), false, ad, sd + 1);
        assert(e.subrange(2, e.len() - 1) =~= s.skip(2).take(v));
    }
}

pub proof fn lemma_members_sound(s: Seq<u8>, ad: nat, sd: nat)
    requires
        members_len(s, ad, sd).is_some(),
        members_len(s, ad, sd).unwrap() >= 1,
    ensures
        members_len(s, ad, sd).unwrap() < s.len(),
        g_seq(s.take(members_len(s, ad, sd).unwrap() as int), ad, sd),
    decreases s.len(), 1nat,
{
    let n = members_len(s, ad, sd).unwrap() as int;
    lemma_members_bounds(s, ad, sd);
    let e = elem_len(s, false, ad, sd).unwrap() as int;
    lemma_sound(s, false, ad, sd);
    lemma_members_bounds(s.skip(e), ad, sd);
    let m = s.take(n);
    assert(m.take(e) =~= s.take(e));
    if e == n {
    } else {
        lemma_members_sound(s.skip(e), ad, sd);
        assert(m.skip(e) =~= s.skip(e).take(n - e));
    }
    assert(1 <= e <= m.len());
    assert(g_single(m.take(e), false, ad, sd));
    assert(e == m.len() || g_seq(m.skip(e), ad, sd));
    assert(g_seq(m, ad, sd));
}

/// What the grammar derives, the scan accepts whole.
pub proof fn lemma_complete(s: Seq<u8>, allow: bool, ad: nat, sd: nat)
    requires
        g_single(s, allow, ad, sd),
    ensures
        elem_len(s, allow, ad, sd) == Some(s.len()),
    decreases s.len(), 0nat,
{
    if s.len() == 1 && (basic_spec(s[0]) || s[0] == b'v') {
    } else if s.len() >= 2 && s[0] == b'a' && ad < 32 && g_single(s.skip(1), true, ad + 1, sd) {
        lemma_complete(s.skip(1), true, ad + 1, sd);
    } else if s.len() >= 3 && s[0] == b'(' && s[s.len() - 1] == b')' && sd < 32 && g_seq(
        s.subrange(1, s.len() - 1),
        ad,
        sd + 1,
    ) {
        let inner = s.subrange(1, s.len() - 1);
        assert(s.skip(1).take(inner.len() as int) =~= inner);
        lemma_members_complete(s.skip(1), inner.len() as int, ad, sd + 1);
    } else {
        let inner = s.subrange(2, s.len() - 1);
        lemma_complete(inner, false, ad, sd + 1);
        assert(s.skip(2).take(inner.len() as int) =~= inner);
        assert(inner.take(inner.len() as int) =~= inner);
        lemma_prefix(inner, s.skip(2), false, ad, sd + 1);
    }
}

pub proof fn lemma_members_complete(s: Seq<u8>, n: int, ad: nat, sd: nat)
    requires
        1 <= n < s.len(),
        s[n] == b')',
        g_seq(s.take(n), ad, sd),
    ensures
        members_len(s, ad, sd) == Some(n as nat),
    decreases s.len(), 1nat,
{
    let m = s.take(n);
    let k = choose|k: int|
        1 <= k <= m.len() && g_single(#[trigger] m.take(k), false, ad, sd) && (k == m.len() || g_seq(m.skip(k), ad, sd));
    let e = m.take(k);
    lemma_complete(e, false, ad, sd);
    assert(e.take(k) =~= e);
    assert(s.take(k) =~= e);
    lemma_prefix(e, s, false, ad, sd);
    assert(s[0] == e[0]);
    if k == n {
        assert(s.skip(k)[0] == b')');
    } else {
        assert(s.skip(k).take(n - k) =~= m.skip(k));
        lemma_members_complete(s.skip(k), n - k, ad, sd);
    }
}

/// `signature_is_single()` accepts exactly the single complete types of
/// the grammar.
pub proof fn lemma_single_is_grammar(s: Seq<u8>, allow: bool)
    ensures
        single_spec(s, allow) <==> g_single(s, allow, 0, 0),
{
    if single_spec(s, allow) {
        lemma_sound(s, allow, 0, 0);
        assert(s.take(s.len() as int) =~= s);
    }
    if g_single(s, allow, 0, 0) {
        lemma_complete(s, allow, 0, 0);
    }
}

pub proof fn lemma_all_is_top(s: Seq<u8>, allow: bool)
    ensures
        all_elems(s, allow) <==> g_top(s, allow),
    decreases s.len(),
{
    if s.len() == 0 {
    } else {
        if all_elems(s, allow) {
            let t = elem_len(s, allow, 0, 0).unwrap() as int;
            lemma_sound(s, allow, 0, 0);
            lemma_all_is_top(s.skip(t), allow);
            assert(1 <= t <= s.len() && g_single(s.take(t), allow, 0, 0) && g_top(s.skip(t), allow));
        }
        if g_top(s, allow) {
            let k = choose|k: int| 1 <= k <= s.len() && g_single(#[trigger] s.take(k), allow, 0, 0) && g_top(s.skip(k), allow);
            let e = s.take(k);
            lemma_complete(e, allow, 0, 0);
            assert(e.take(k) =~= e);
            lemma_prefix(e, s, allow, 0, 0);
            lemma_all_is_top(s.skip(k), allow);
        }
    }
}

/// `signature_is_valid()` accepts exactly the sequences of single
/// complete types of the grammar that have at most 255 bytes.
pub proof fn lemma_valid_is_grammar(s: Seq<u8>, allow: bool)
    ensures
        valid_spec(s, allow) <==> (g_top(s, allow) && s.len() <= 255),
{
    lemma_all_is_top(s, allow);
}

pub proof fn lemma_valid_length(s: Seq<u8>, allow: bool)
    ensures
        valid_spec(s, allow) ==> s.len() <= 255,
{
}

pub proof fn lemma_top_monotone(s: Seq<u8>)
    requires
        g_top(s, false),
    ensures
        g_top(s, true),
    decreases s.len(),
{
    if s.len() > 0 {
        let k = choose|k: int| 1 <= k <= s.len() && g_single(#[trigger] s.take(k), false, 0, 0) && g_top(s.skip(k), false);
        lemma_top_monotone(s.skip(k));
        assert(g_single(s.take(k), true, 0, 0));
        assert(1 <= k <= s.len() && g_single(s.take(k), true, 0, 0) && g_top(s.skip(k), true));
    }
}

/// A signature that is valid where no dict entry may stand at the top is
/// valid where one may.
pub proof fn lemma_valid_monotone(s: Seq<u8>)
    ensures
        valid_spec(s, false) ==> valid_spec(s, true),
{
    lemma_valid_is_grammar(s, false);
    lemma_valid_is_grammar(s, true);
    if valid_spec(s, false) {
        lemma_top_monotone(s);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    // Upstream's src/libsystemd/sd-bus/test-bus-signature.c, TEST(signature),
    // the part about signatures.
    #[test]
    fn upstream_test_bus_signature() {
        for (s, allow, want) in [
            ("y", false, true),
            ("u", false, true),
            ("v", false, true),
            ("as", false, true),
            ("(ss)", false, true),
            ("()", false, false),
            ("(()()()()())", false, false),
            ("(((())))", false, false),
            ("((((s))))", false, true),
            ("{ss}", true, true),
            ("a{ss}", false, true),
            ("uu", false, false),
            ("", false, false),
            ("(", false, false),
            (")", false, false),
            ("())", false, false),
            ("((())", false, false),
            ("{)", false, false),
            ("{}", true, false),
            ("{sss}", true, false),
            ("{s}", true, false),
            ("{ss}", false, false),
            ("{ass}", true, false),
            ("a}", true, false),
        ] {
            assert_eq!(is_single(s.as_bytes(), allow), want, "{s}");
        }
        for (s, want) in [
            ("yy", true),
            ("ss", true),
            ("sas", true),
            ("sv", true),
            ("sa(vs)", true),
            ("", false),
            ("va", false),
            ("sss", false),
            ("{s}ss", false),
        ] {
            assert_eq!(is_pair(s.as_bytes()), want, "{s}");
        }
        for (s, allow, want) in [
            ("ssa{ss}sssub", true, true),
            ("ssa{ss}sssub", false, true),
            ("{ss}", true, true),
            ("{ss}", false, false),
            ("", true, true),
            ("", false, true),
            ("sssusa(uuubbba(uu)uuuu)a{u(uuuvas)}", false, true),
            ("a", false, false),
            ("as", false, true),
            ("aas", false, true),
            ("aaas", false, true),
            ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad", false, true),
            ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaas", false, true),
            ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaau", false, false),
            ("((((((((((((((((((((((((((((((((s))))))))))))))))))))))))))))))))", false, true),
            ("((((((((((((((((((((((((((((((((()))))))))))))))))))))))))))))))))", false, false),
        ] {
            assert_eq!(is_valid(s.as_bytes(), allow), want, "{s}");
        }
    }

    #[test]
    fn limits() {
        assert!(is_valid(&[b'i'; 255], false));
        assert!(!is_valid(&[b'i'; 256], false));
        let mut deep = vec![b'('; 33];
        deep.push(b'i');
        deep.extend([b')'; 33]);
        assert!(!is_valid(&deep, false));
        assert!(is_valid(&deep[1..deep.len() - 1], false));
        // A NUL is no type code.
        assert!(!is_valid(b"i\0i", true));
        assert_eq!(element_length(b"a{sv}i"), Some(5));
        assert_eq!(element_length(b"{sv}"), Some(4));
        assert_eq!(element_length(b""), None);
    }

    #[test]
    fn types() {
        for c in 0..=255u8 {
            assert_eq!(is_basic(c), b"ybnqiuxtdsogh".contains(&c));
            assert_eq!(is_trivial(c), b"ybnqiuxtd".contains(&c));
            assert_eq!(is_valid_type(c), b"ybnqiuxtdsoghavre".contains(&c));
            assert_eq!(size(c).is_some(), b"ybnqiuxtdh".contains(&c));
            assert_eq!(alignment(c).is_some(), b"ybnqiuxtdsoghavre({".contains(&c));
        }
    }
}
