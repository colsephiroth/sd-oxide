// SPDX-License-Identifier: LGPL-2.1-or-later
//! `strtoull()` as glibc 2.38 and later give it to a program built with
//! `_GNU_SOURCE`: white space, a sign, `0x`, `0b` and `0` prefixes, digits,
//! and overflow.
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
//!   (`lemma_digits_value_nonneg`, `lemma_digits_value_leading_zero`).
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
    } else if (base == 0 || base == 2) && zero && (s[j + 1] == b'b' || s[j + 1] == b'B') && digit_spec(
        s[j + 2],
    ) < 2 {
        (j + 2, 2, negative)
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
    } else if (base == 0 || base == 2) && zero && (s[j + 1] == b'b' || s[j + 1] == b'B') && digit(s[j + 2])
        < 2 {
        (j + 2, 2)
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

/// The decimal digits of `n`, as `printf("%u")` writes them.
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
        m /= 10;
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

} // verus!
