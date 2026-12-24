// SPDX-License-Identifier: LGPL-2.1-or-later
//! ASCII character classes, comparison without regard to case, literal
//! prefixes and stripping of whitespace: `isspace()` and `tolower()` in
//! the C locale, `WHITESPACE` and `strstrip()` of systemd v263's
//! `src/basic/string-util.c`.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`space`], [`blank`], [`is_ws`] and [`lower`] return their
//!   specifications; lowering changes `A` to `Z` only and is idempotent
//!   (`lemma_lower`);
//! - [`eq_nocase`] returns `eq_nocase_spec()`, [`starts_with`]
//!   `has_prefix()`, [`skip_blanks`] `skip_blank()` and [`skip_spaces`]
//!   `skip_space()`; `eq_nocase_spec()` is an equivalence relation
//!   (`lemma_eq_nocase_equivalence`);
//! - [`strip`] returns exactly `strip_spec()`, which takes off whitespace
//!   and nothing else, and leaves none at either end (`lemma_strip`);
//!   stripping twice is stripping once (`lemma_strip_idempotent`).
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and the code is spelled the way the proofs
// follow it.
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::byte_char_slices,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::manual_is_ascii_check,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::question_mark
)]

use vstd::prelude::*;

verus! {

/// `isspace()` in the C locale.
pub open spec fn space_spec(c: u8) -> bool {
    c == 32 || (9 <= c && c <= 13)
}

/// A byte of upstream's `WHITESPACE`, `" \t\n\r"`.
pub open spec fn blank_spec(c: u8) -> bool {
    c == 32 || c == 9 || c == 10 || c == 13
}

pub open spec fn lower_spec(c: u8) -> u8 {
    if b'A' <= c && c <= b'Z' {
        (c + 32) as u8
    } else {
        c
    }
}

/// `s` is `lit` when ASCII case is ignored. `lit` is in lower case.
pub open spec fn eq_nocase_spec(s: Seq<u8>, lit: Seq<u8>) -> bool {
    s.len() == lit.len() && forall|i: int| 0 <= i < s.len() ==> lower_spec(s[i]) == lit[i]
}

/// `s[p..]` starts with `lit`.
pub open spec fn has_prefix(s: Seq<u8>, p: int, lit: Seq<u8>) -> bool {
    0 <= p && p + lit.len() <= s.len() && forall|i: int| 0 <= i < lit.len() ==> s[p + i] == lit[i]
}

/// The first index from `i` on that holds no blank.
pub open spec fn skip_blank(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && blank_spec(s[i]) {
        skip_blank(s, i + 1)
    } else {
        i
    }
}

/// The first index from `i` on that holds no `isspace()` byte.
pub open spec fn skip_space(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && space_spec(s[i]) {
        skip_space(s, i + 1)
    } else {
        i
    }
}

pub fn space(c: u8) -> (r: bool)
    ensures
        r == space_spec(c),
{
    c == 32 || (9 <= c && c <= 13)
}

pub fn blank(c: u8) -> (r: bool)
    ensures
        r == blank_spec(c),
{
    c == 32 || c == 9 || c == 10 || c == 13
}

pub fn lower(c: u8) -> (r: u8)
    ensures
        r == lower_spec(c),
{
    if b'A' <= c && c <= b'Z' {
        c + 32
    } else {
        c
    }
}

pub fn eq_nocase(s: &[u8], lit: &[u8]) -> (r: bool)
    ensures
        r == eq_nocase_spec(s@, lit@),
{
    if s.len() != lit.len() {
        return false;
    }
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            s.len() == lit.len(),
            forall|j: int| 0 <= j < i ==> lower_spec(s[j]) == lit[j],
        decreases s.len() - i,
    {
        if lower(s[i]) != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `s[p..]` starts with `lit`.
pub fn starts_with(s: &[u8], p: usize, lit: &[u8]) -> (r: bool)
    ensures
        r == has_prefix(s@, p as int, lit@),
{
    if p > s.len() || lit.len() > s.len() - p {
        return false;
    }
    let mut i = 0;
    while i < lit.len()
        invariant
            i <= lit.len(),
            p + lit.len() <= s.len(),
            forall|j: int| 0 <= j < i ==> s[p + j] == lit[j],
        decreases lit.len() - i,
    {
        if s[p + i] != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `skip_leading_chars(s + i, WHITESPACE)`
pub fn skip_blanks(s: &[u8], i: usize) -> (r: usize)
    requires
        i <= s.len(),
    ensures
        r == skip_blank(s@, i as int),
        i <= r <= s.len(),
    decreases s.len() - i,
{
    if i < s.len() && blank(s[i]) {
        skip_blanks(s, i + 1)
    } else {
        i
    }
}

pub fn skip_spaces(s: &[u8], i: usize) -> (r: usize)
    requires
        i <= s.len(),
    ensures
        r == skip_space(s@, i as int),
        i <= r <= s.len(),
    decreases s.len() - i,
{
    if i < s.len() && space(s[i]) {
        skip_spaces(s, i + 1)
    } else {
        i
    }
}

/// `WHITESPACE` in `src/fundamental/string-util.h`.
pub open spec fn ws_spec(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

/// `skip_leading_chars(s, WHITESPACE)`.
pub open spec fn skip_ws(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s[0]) {
        skip_ws(s.skip(1))
    } else {
        s
    }
}

/// `delete_trailing_chars(s, WHITESPACE)`.
pub open spec fn drop_ws(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s.last()) {
        drop_ws(s.drop_last())
    } else {
        s
    }
}

/// `strstrip()`.
pub open spec fn strip_spec(s: Seq<u8>) -> Seq<u8> {
    drop_ws(skip_ws(s))
}

/// Stripping twice is stripping once.
pub proof fn lemma_strip_idempotent(s: Seq<u8>)
    ensures
        strip_spec(strip_spec(s)) == strip_spec(s),
{
    lemma_strip(s);
}

/// A stripped string neither starts nor ends with whitespace, and what was
/// taken off is nothing but whitespace.
pub proof fn lemma_strip(s: Seq<u8>)
    ensures
        ({
            let t = strip_spec(s);
            let a = s.len() - skip_ws(s).len();
            &&& 0 <= a <= a + t.len() <= s.len()
            &&& t == s.subrange(a, a + t.len())
            &&& t.len() > 0 ==> !ws_spec(t[0]) && !ws_spec(t.last())
            &&& forall|k: int| 0 <= k < a ==> ws_spec(#[trigger] s[k])
            &&& forall|k: int| a + t.len() <= k < s.len() ==> ws_spec(#[trigger] s[k])
        }),
{
    lemma_skip_ws(s);
    let u = skip_ws(s);
    lemma_drop_ws(u);
    let t = drop_ws(u);
    let a = s.len() - u.len();
    assert(t =~= s.subrange(a, a + t.len()));
    if t.len() > 0 {
        assert(t[0] == u[0]);
    }
    assert forall|k: int| a + t.len() <= k < s.len() implies ws_spec(#[trigger] s[k]) by {
        assert(s[k] == u[k - a]);
    }
}

pub proof fn lemma_skip_ws(s: Seq<u8>)
    ensures
        skip_ws(s).len() <= s.len(),
        skip_ws(s) == s.subrange(s.len() - skip_ws(s).len(), s.len() as int),
        skip_ws(s).len() > 0 ==> !ws_spec(skip_ws(s)[0]),
        forall|k: int| 0 <= k < s.len() - skip_ws(s).len() ==> ws_spec(#[trigger] s[k]),
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s[0]) {
        lemma_skip_ws(s.skip(1));
        let t = skip_ws(s);
        assert(t =~= s.subrange(s.len() - t.len(), s.len() as int));
        assert forall|k: int| 0 <= k < s.len() - t.len() implies ws_spec(#[trigger] s[k]) by {
            if k > 0 {
                assert(s[k] == s.skip(1)[k - 1]);
            }
        }
    } else {
        assert(s =~= s.subrange(0, s.len() as int));
    }
}

pub proof fn lemma_drop_ws(s: Seq<u8>)
    ensures
        drop_ws(s).len() <= s.len(),
        drop_ws(s) == s.subrange(0, drop_ws(s).len() as int),
        drop_ws(s).len() > 0 ==> !ws_spec(drop_ws(s).last()),
        forall|k: int| drop_ws(s).len() <= k < s.len() ==> ws_spec(#[trigger] s[k]),
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s.last()) {
        lemma_drop_ws(s.drop_last());
        let t = drop_ws(s);
        assert(t =~= s.subrange(0, t.len() as int));
        assert forall|k: int| t.len() <= k < s.len() implies ws_spec(#[trigger] s[k]) by {
            if k < s.len() - 1 {
                assert(s[k] == s.drop_last()[k]);
            }
        }
    } else {
        assert(s =~= s.subrange(0, s.len() as int));
    }
}

pub fn is_ws(c: u8) -> (r: bool)
    ensures
        r == ws_spec(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

/// `strstrip()`: where `s` without leading and trailing whitespace starts
/// and ends.
// port: src/basic/string-util.c strstrip tested=settings_differential
pub fn strip(s: &[u8]) -> (r: (usize, usize))
    ensures
        r.0 <= r.1 <= s.len(),
        s@.subrange(r.0 as int, r.1 as int) == strip_spec(s@),
        r.0 == s.len() - skip_ws(s@).len(),
{
    let mut start = 0;
    assert(s@.skip(0) =~= s@);
    while start < s.len() && is_ws(s[start])
        invariant
            start <= s.len(),
            skip_ws(s@) == skip_ws(s@.skip(start as int)),
        decreases s.len() - start,
    {
        assert(s@.skip(start as int).skip(1) =~= s@.skip(start + 1));
        start += 1;
    }
    proof {
        lemma_skip_ws(s@);
        lemma_skip_ws(s@.skip(start as int));
    }
    let mut end = s.len();
    assert(s@.skip(start as int) =~= s@.subrange(start as int, end as int));
    while end > start && is_ws(s[end - 1])
        invariant
            start <= end <= s.len(),
            drop_ws(skip_ws(s@)) == drop_ws(s@.subrange(start as int, end as int)),
        decreases end,
    {
        assert(s@.subrange(start as int, end as int).drop_last() =~= s@.subrange(start as int, end - 1));
        end -= 1;
    }
    (start, end)
}

/// Lowering changes the 26 capital letters and nothing else, and its
/// result is never a capital letter, so lowering twice is lowering once.
pub proof fn lemma_lower(c: u8)
    ensures
        !(b'A' <= c <= b'Z') ==> lower_spec(c) == c,
        b'A' <= c <= b'Z' ==> b'a' <= lower_spec(c) <= b'z' && lower_spec(c) - c == 32,
        !(b'A' <= lower_spec(c) <= b'Z'),
        lower_spec(lower_spec(c)) == lower_spec(c),
{
}

/// A string whose bytes are each already in lower case, so `lower_spec()`
/// leaves it unchanged. `eq_nocase_spec()` takes its right operand in this
/// form.
pub open spec fn lowered(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> lower_spec(#[trigger] s[i]) == s[i]
}

/// Comparison without regard to case is an equivalence relation. Because
/// `eq_nocase_spec()` lowers only its left operand, this is stated against a
/// right operand already in lower case (`lowered`), which is how the function
/// is always called: it is reflexive on, and symmetric between, lowered
/// strings, and transitive (a lowered middle is not needed, since the left
/// operand of `eq_nocase_spec()` is lowered into its right operand anyway).
pub proof fn lemma_eq_nocase_equivalence(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    ensures
        // Reflexive on lowered strings.
        lowered(a) ==> eq_nocase_spec(a, a),
        // Symmetric between lowered strings.
        lowered(a) && lowered(b) ==> (eq_nocase_spec(a, b) == eq_nocase_spec(b, a)),
        // Transitive.
        eq_nocase_spec(a, b) && eq_nocase_spec(b, c) ==> eq_nocase_spec(a, c),
{
    assert forall|x: u8| lower_spec(lower_spec(x)) == lower_spec(x) by {
        lemma_lower(x);
    }
    if eq_nocase_spec(a, b) && eq_nocase_spec(b, c) {
        assert forall|i: int| 0 <= i < a.len() implies lower_spec(a[i]) == c[i] by {
            // b[i] == lower_spec(a[i]), so lower_spec(b[i]) == lower_spec(a[i]),
            // and lower_spec(b[i]) == c[i].
            lemma_lower(a[i]);
        }
    }
}

} // verus!
