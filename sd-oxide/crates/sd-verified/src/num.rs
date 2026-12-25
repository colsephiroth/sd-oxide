// SPDX-License-Identifier: LGPL-2.1-or-later
//! `strtoull()` as systemd gets it from glibc: white space, a sign, `0x`
//! and `0` prefixes, digits, and overflow. And the way back, a number
//! written in digits.
//!
//! glibc 2.38 and later also read C23's `0b` prefix in a program built with
//! `_GNU_SOURCE`. systemd turns that off (`src/include/glibc/stdlib.h`),
//! so there is no such prefix here; the `0b` and `0o` that its settings
//! know are taken away before `strtoull()` is called (`mangle_base()`).
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`strtoull`] returns what `scan_spec()`, `digits_end()` and
//!   `digits_value()` say: where the digits start and in which base, where
//!   they end, their value as an unbounded integer, and that overflow is
//!   reported exactly when that value does not fit 64 bits;
//! - the end it reports lies in the input, at or after the start, and is
//!   the start when there are no digits (its own postcondition);
//! - the value of digits is never negative, a zero in front changes
//!   nothing, and one more digit is "times the base, plus the digit"
//!   (`lemma_digits_value_nonneg`, `lemma_digits_value_leading_zero`);
//! - [`push_number`] and [`number`] write `digits_spec()`, which spells the
//!   number it was made from, without zeros in front
//!   (`lemma_digits_round_trip`).
//!
//! Not proved: that `scan_spec()` is glibc's reading of the prefixes; the
//! differential test of the settings compares the numbers with v263.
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
#[cfg(verus_keep_ghost)]
use crate::ascii::skip_space;
#[cfg(verus_keep_ghost)]
use crate::ascii::space_spec;
use crate::ascii::skip_spaces;

verus! {

/// The value of a digit in any base up to 36, or 255.
pub open spec fn digit_spec(c: u8) -> int {
    if b'0' <= c && c <= b'9' {
        c - b'0'
    } else if b'a' <= c && c <= b'z' {
        c - b'a' + 10
    } else if b'A' <= c && c <= b'Z' {
        c - b'A' + 10
    } else {
        255
    }
}

/// Where the run of digits that starts at `i` ends.
pub open spec fn digits_end(s: Seq<u8>, i: int, base: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && digit_spec(s[i]) < base {
        digits_end(s, i + 1, base)
    } else {
        i
    }
}

/// The number the digits `s[i..j]` spell, however large.
pub open spec fn digits_value(s: Seq<u8>, i: int, j: int, base: int) -> int
    decreases j - i,
{
    if j <= i || j > s.len() {
        0
    } else {
        digits_value(s, i, j - 1, base) * base + digit_spec(s[j - 1])
    }
}

/// What comes before the digits of a number at `s[from..]` read in `base`
/// (0 for C's guess, or 2, 8, 10, 16): the index of the first digit, the
/// base they are in, and whether there is a minus sign.
pub open spec fn scan_spec(s: Seq<u8>, from: int, base: int) -> (int, int, bool) {
    let i = skip_space(s, from);
    let negative = i < s.len() && s[i] == b'-';
    let j = if i < s.len() && (s[i] == b'-' || s[i] == b'+') {
        i + 1
    } else {
        i
    };
    let zero = j + 2 < s.len() && s[j] == b'0';
    if (base == 0 || base == 16) && zero && (s[j + 1] == b'x' || s[j + 1] == b'X') && digit_spec(s[j + 2])
        < 16 {
        (j + 2, 16, negative)
    } else if base == 0 {
        if j < s.len() && s[j] == b'0' {
            (j, 8, negative)
        } else {
            (j, 10, negative)
        }
    } else {
        (j, base, negative)
    }
}

/// What `strtoull()` found.
pub struct Number {
    /// Where the number ends: `endptr`. Equal to where the scan began
    /// when there are no digits.
    pub end: usize,
    /// The digits' value, without the sign, unless `overflow`.
    pub value: u64,
    /// The value does not fit: `ERANGE`.
    pub overflow: bool,
    /// There is a minus sign.
    pub negative: bool,
}

pub fn digit(c: u8) -> (r: u8)
    ensures
        r == digit_spec(c),
{
    if b'0' <= c && c <= b'9' {
        c - b'0'
    } else if b'a' <= c && c <= b'z' {
        c - b'a' + 10
    } else if b'A' <= c && c <= b'Z' {
        c - b'A' + 10
    } else {
        255
    }
}

pub proof fn lemma_digits_end(s: Seq<u8>, i: int, k: int, base: int)
    requires
        0 <= i <= k <= s.len(),
        forall|j: int| i <= j < k ==> digit_spec(s[j]) < base,
        k == s.len() || !(digit_spec(s[k]) < base),
    ensures
        digits_end(s, i, base) == k,
    decreases k - i,
{
    if i < k {
        lemma_digits_end(s, i + 1, k, base);
    }
}

/// Every byte `skip_space` steps over is an `isspace()` byte, and it stops
/// at the first byte that is not one.
pub proof fn lemma_skip_space_run(s: Seq<u8>, from: int)
    requires
        0 <= from <= s.len(),
    ensures
        from <= skip_space(s, from) <= s.len(),
        forall|k: int| from <= k < skip_space(s, from) ==> space_spec(#[trigger] s[k]),
        skip_space(s, from) < s.len() ==> !space_spec(s[skip_space(s, from)]),
    decreases s.len() - from,
{
    if from < s.len() && space_spec(s[from]) {
        lemma_skip_space_run(s, from + 1);
    }
}

/// Every byte in a digit run is a digit of the base, and the run ends inside
/// the input, at or after where it began.
pub proof fn lemma_digits_end_run(s: Seq<u8>, i: int, base: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= digits_end(s, i, base) <= s.len(),
        forall|k: int| i <= k < digits_end(s, i, base) ==> digit_spec(#[trigger] s[k]) < base,
    decreases s.len() - i,
{
    if 0 <= i < s.len() && digit_spec(s[i]) < base {
        lemma_digits_end_run(s, i + 1, base);
    }
}

/// What `strtoull()` reads before the digits — the `num.md` row. It skips
/// ASCII white space, then at most one sign (`+` or `-`), then — only for
/// base 0 or 16, and only when `0x`/`0X` stands before a hex digit — a `0x`
/// prefix. C23's `0b`/`0B` and the legacy `0o`/`0O` are never a prefix: the
/// digit run begins at the leading `0`. That is glibc's reading of the
/// prefixes for systemd, which turns C23's `0b` off
/// (`src/include/glibc/stdlib.h`).
pub proof fn lemma_scan_prefix(s: Seq<u8>, from: int, base: int)
    requires
        0 <= from <= s.len(),
        base == 0 || base == 2 || base == 8 || base == 10 || base == 16,
    ensures
        ({
            let i = skip_space(s, from);
            let signed = i < s.len() && (s[i] == b'-' || s[i] == b'+');
            let j = if signed {
                i + 1
            } else {
                i
            };
            let (d, b, neg) = scan_spec(s, from, base);
            // white space is skipped first, and only white space
            &&& from <= i <= j <= d <= s.len()
            &&& (forall|k: int| from <= k < i ==> space_spec(#[trigger] s[k]))
            &&& (i < s.len() ==> !space_spec(s[i]))
            // at most one sign, a minus exactly when the first non-space is '-'
            &&& (j == i || (j == i + 1 && signed))
            &&& (neg <==> (i < s.len() && s[i] == b'-'))
            // a prefix moves the digit start by at most two, and only `0x`/`0X` does
            &&& (d == j || d == j + 2)
            &&& (d == j + 2 ==> (base == 0 || base == 16) && b == 16 && j + 2 < s.len() && s[j] == b'0' && (s[j + 1]
                == b'x' || s[j + 1] == b'X') && digit_spec(s[j + 2]) < 16)
            // `0b`/`0B` (C23) and `0o`/`0O` are never a prefix: the run starts at the `0`
            &&& (j + 1 < s.len() && s[j] == b'0' && (s[j + 1] == b'b' || s[j + 1] == b'B' || s[j + 1] == b'o' || s[j
                + 1] == b'O') ==> d == j)
            // the base: `base` itself unless the caller left it open (0)
            &&& (base != 0 && base != 16 ==> b == base && d == j)
            &&& (base == 16 && d == j ==> b == 16)
            &&& (base == 0 && d == j ==> (if j < s.len() && s[j] == b'0' {
                b == 8
            } else {
                b == 10
            }))
        }),
{
    lemma_skip_space_run(s, from);
}

pub proof fn lemma_digits_value_nonneg(s: Seq<u8>, i: int, j: int, base: int)
    requires
        base >= 1,
    ensures
        digits_value(s, i, j, base) >= 0,
    decreases j - i,
{
    if j <= i || j > s.len() {
    } else {
        lemma_digits_value_nonneg(s, i, j - 1, base);
        let v = digits_value(s, i, j - 1, base);
        assert(v * base >= 0) by (nonlinear_arith)
            requires
                v >= 0,
                base >= 1,
        ;
    }
}

/// `strtoull(s + from, &end, base)` for a base of 0, 2, 8, 10 or 16.
pub fn strtoull(s: &[u8], from: usize, base: u64) -> (n: Number)
    requires
        from <= s.len(),
        base == 0 || base == 2 || base == 8 || base == 10 || base == 16,
    ensures
        ({
            let (d, b, negative) = scan_spec(s@, from as int, base as int);
            let e = digits_end(s@, d, b);
            &&& from as int <= d <= e <= s.len()
            &&& (b == 2 || b == 8 || b == 10 || b == 16)
            &&& n.negative == negative
            &&& n.end == if e == d {
                from as int
            } else {
                e
            }
            &&& n.overflow == (digits_value(s@, d, e, b) > u64::MAX)
            &&& !n.overflow ==> n.value == digits_value(s@, d, e, b)
        }),
{
    let i = skip_spaces(s, from);
    let negative = i < s.len() && s[i] == b'-';
    let j = if i < s.len() && (s[i] == b'-' || s[i] == b'+') {
        i + 1
    } else {
        i
    };
    let zero = j < s.len() && s.len() - j > 2 && s[j] == b'0';
    let (d, b): (usize, u64) = if (base == 0 || base == 16) && zero && (s[j + 1] == b'x' || s[j + 1] == b'X')
        && digit(s[j + 2]) < 16 {
        (j + 2, 16)
    } else if base == 0 {
        if j < s.len() && s[j] == b'0' {
            (j, 8)
        } else {
            (j, 10)
        }
    } else {
        (j, base)
    };
    assert(scan_spec(s@, from as int, base as int) == (d as int, b as int, negative));
    let mut k = d;
    let mut value: u64 = 0;
    let mut overflow = false;
    while k < s.len() && (digit(s[k]) as u64) < b
        invariant
            d <= k <= s.len(),
            b == 2 || b == 8 || b == 10 || b == 16,
            forall|j: int| d <= j < k ==> digit_spec(s[j]) < b,
            overflow == (digits_value(s@, d as int, k as int, b as int) > u64::MAX),
            !overflow ==> value == digits_value(s@, d as int, k as int, b as int),
        decreases s.len() - k,
    {
        let c = digit(s[k]) as u64;
        proof {
            let v = digits_value(s@, d as int, k as int, b as int);
            lemma_digits_value_nonneg(s@, d as int, k as int, b as int);
            assert(digits_value(s@, d as int, k + 1, b as int) == v * b + c);
            assert(v * b >= v) by (nonlinear_arith)
                requires
                    v >= 0,
                    b >= 1,
            ;
        }
        if !overflow {
            match value.checked_mul(b) {
                None => {
                    overflow = true;
                },
                Some(m) => match m.checked_add(c) {
                    None => {
                        overflow = true;
                    },
                    Some(a) => {
                        value = a;
                    },
                },
            }
        }
        k += 1;
    }
    proof {
        lemma_digits_end(s@, d as int, k as int, b as int);
    }
    Number { end: if k == d {
        from
    } else {
        k
    }, value, overflow, negative }
}

/// A zero in front of digits does not change their value.
pub proof fn lemma_digits_value_leading_zero(s: Seq<u8>, i: int, j: int, base: int)
    requires
        0 <= i < j <= s.len(),
        s[i] == b'0',
    ensures
        digits_value(s, i, j, base) == digits_value(s, i + 1, j, base),
    decreases j - i,
{
    if j > i + 1 {
        lemma_digits_value_leading_zero(s, i, j - 1, base);
    } else {
        assert(digits_value(s, i, i, base) == 0);
        assert(digits_value(s, i + 1, i, base) == 0);
        assert(digits_value(s, i + 1, i + 1, base) == 0);
    }
}

/// The digit for a value below 36, in lower case.
pub open spec fn digit_char_spec(n: int) -> u8 {
    if n < 10 {
        (b'0' + n) as u8
    } else {
        (b'a' + n - 10) as u8
    }
}

/// `v` written in `base` without zeros in front: `printf()`'s `%u`, and
/// `%x` for a base of 16.
pub open spec fn digits_spec(v: int, base: int) -> Seq<u8>
    decreases v,
    via digits_spec_ends
{
    if base < 2 || v < base {
        seq![digit_char_spec(v)]
    } else {
        digits_spec(v / base, base).push(digit_char_spec(v % base))
    }
}

#[via_fn]
proof fn digits_spec_ends(v: int, base: int) {
    if base >= 2 && v >= base {
        assert(0 <= v / base < v) by (nonlinear_arith)
            requires
                base >= 2,
                v >= base,
        ;
    }
}

/// Appends `v`, written in `base`, to `out`.
pub fn push_number(out: &mut Vec<u8>, v: u64, base: u64)
    requires
        2 <= base <= 36,
    ensures
        final(out)@ == old(out)@ + digits_spec(v as int, base as int),
    decreases v,
{
    let ghost before = out@;
    if v >= base {
        assert((v as int / base as int) < v) by (nonlinear_arith)
            requires
                v >= base,
                base >= 2,
        ;
        push_number(out, v / base, base);
    }
    let d = (v % base) as u8;
    let c = if d < 10 {
        b'0' + d
    } else {
        b'a' + (d - 10)
    };
    proof {
        if v < base {
            assert(v as int % base as int == v) by (nonlinear_arith)
                requires
                    0 <= v < base,
            ;
        }
    }
    out.push(c);
    assert(out@ =~= before + digits_spec(v as int, base as int));
}

/// `v` written in `base`, on its own.
pub fn number(v: u64, base: u64) -> (r: Vec<u8>)
    requires
        2 <= base <= 36,
    ensures
        r@ == digits_spec(v as int, base as int),
{
    let mut out = Vec::new();
    push_number(&mut out, v, base);
    assert(out@ =~= digits_spec(v as int, base as int));
    out
}

/// The value of digits does not depend on what stands around them.
pub proof fn lemma_digits_value_part(s: Seq<u8>, i: int, j: int, t: Seq<u8>, base: int)
    requires
        0 <= i <= j <= s.len(),
        t == s.subrange(i, j),
    ensures
        digits_value(s, i, j, base) == digits_value(t, 0, j - i, base),
    decreases j - i,
{
    if i < j {
        assert(s.subrange(i, j).subrange(0, j - i - 1) =~= s.subrange(i, j - 1));
        lemma_digits_value_part(s, i, j - 1, s.subrange(i, j - 1), base);
        lemma_digits_value_part(t, 0, j - i - 1, s.subrange(i, j - 1), base);
    }
}

/// A number that is written reads back as itself: there is at least one
/// digit, every one is a digit of the base, there is no zero in front
/// other than for zero itself, and the digits spell the number.
pub proof fn lemma_digits_round_trip(v: int, base: int)
    requires
        2 <= base <= 36,
        0 <= v,
    ensures
        ({
            let d = digits_spec(v, base);
            &&& d.len() >= 1
            &&& forall|i: int| 0 <= i < d.len() ==> digit_spec(#[trigger] d[i]) < base
            &&& digits_value(d, 0, d.len() as int, base) == v
            &&& d[0] == b'0' <==> v == 0
            &&& v < base ==> d.len() == 1
        }),
    decreases v,
{
    let d = digits_spec(v, base);
    if v < base {
        assert(digits_value(d, 0, 0, base) == 0);
        assert(digits_value(d, 0, 1, base) == digits_value(d, 0, 0, base) * base + digit_spec(d[0]));
    } else {
        let q = v / base;
        let r = v % base;
        assert(0 < q < v && 0 <= r < base && q * base + r == v) by (nonlinear_arith)
            requires
                v >= base,
                base >= 2,
                q == v / base,
                r == v % base,
        ;
        lemma_digits_round_trip(q, base);
        let p = digits_spec(q, base);
        assert(d.subrange(0, p.len() as int) =~= p);
        lemma_digits_value_part(d, 0, p.len() as int, p, base);
        assert(digit_spec(d.last()) == r);
        assert forall|i: int| 0 <= i < d.len() implies digit_spec(#[trigger] d[i]) < base by {
            if i < p.len() {
                assert(d[i] == p[i]);
            }
        }
        assert(d[0] == p[0]);
    }
}

} // verus!
