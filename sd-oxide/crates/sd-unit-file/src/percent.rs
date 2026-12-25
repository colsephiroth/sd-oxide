// SPDX-License-Identifier: LGPL-2.1-or-later
//! Percentages, permilles and permyriads, ported from systemd v263's
//! `src/basic/percent-util.c` and `percent-util.h`: `50%`, `5.5%`,
//! `12.34%`, `5‰`, `5.5‰` and `5‱` as parts of ten thousand, and parts of
//! ten thousand on the scale from 0 to 2^32-1 that settings are kept on.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - what [`parse_permyriad_unbounded`] takes fits an `int`, and what
//!   [`parse_permyriad`] takes is at most the whole;
//! - a plain number N with `%`, `‰` or `‱` after it is N hundred, N ten or
//!   N parts, and `N.DE%` is N hundred and DE, or `-ERANGE` where that does
//!   not fit;
//! - N percent on the scale is N percent when shown, for 0 to 100
//!   (`lemma_percent_round_trip`).
//!
//! Not proved: that nothing but these forms is taken. The differential test
//! (`tests/settings_differential.rs`) compares the results with v263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(clippy::indexing_slicing, clippy::manual_range_contains, clippy::byte_char_slices, clippy::len_zero)]

use crate::parse::{safe_atou, AtoFlags, EINVAL, ERANGE};
#[cfg(verus_keep_ghost)]
use crate::parse::{plain_decimal, spaces_then_digits};
use sd_verified::bytes::{ends_with, find_first};
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::{index, lemma_index, opt_int};
#[cfg(verus_keep_ghost)]
use sd_verified::ascii::skip_space;
use sd_verified::num::push_number;
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digits_end, digits_spec, digits_value, lemma_digits_end_run, lemma_digits_value_nonneg,
    lemma_skip_space_run};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `INT_MAX`
pub const INT_MAX: u64 = 0x7fff_ffff;

/// `n` parts, unless that is more than an `int` holds.
pub open spec fn parts_spec(n: int) -> Result<u64, i32> {
    if n <= INT_MAX {
        Ok(n as u64)
    } else {
        Err(ERANGE)
    }
}

/// The number the plain decimal `n` spells.
pub open spec fn spelled(n: Seq<u8>) -> int {
    digits_value(n, 0, n.len() as int, 10)
}

/// `parse_parts_integer()`: a number in plain decimal, with no sign and no
/// zero in front.
// port: src/basic/percent-util.c parse_parts_integer tested=settings_differential
fn parse_parts_integer(n: &[u8]) -> (r: Result<u64, i32>)
    ensures
        r matches Ok(v) ==> v <= INT_MAX,
        plain_decimal(n@) ==> r == parts_spec(spelled(n@)),
        r is Ok ==> spaces_then_digits(n@),
{
    let flags = AtoFlags { refuse_plus_minus: true, refuse_leading_zero: true, refuse_leading_whitespace: false };
    safe_atou(n, 10, &flags, INT_MAX)
}

fn decimal_digit(c: u8) -> (r: Option<u64>)
    ensures
        r == if is_digit(c) {
            Some((c - b'0') as u64)
        } else {
            None
        },
{
    if b'0' <= c && c <= b'9' {
        Some((c - b'0') as u64)
    } else {
        None
    }
}

/// `n%`
pub open spec fn percent_text(n: Seq<u8>) -> Seq<u8> {
    n.push(b'%')
}

/// `n‰`
pub open spec fn permille_text(n: Seq<u8>) -> Seq<u8> {
    n.push(0xe2).push(0x80).push(0xb0)
}

/// `n‱`
pub open spec fn permyriad_text(n: Seq<u8>) -> Seq<u8> {
    n.push(0xe2).push(0x80).push(0xb1)
}

/// `n.de`, two digits after a dot.
pub open spec fn hundredths_text(n: Seq<u8>, d: u8, e: u8) -> Seq<u8> {
    n.push(b'.').push(d).push(e)
}

pub open spec fn is_digit(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

/// The body before a percent sign, as [`parse_parts_with_places`] takes it:
/// a [`spaces_then_digits`] whole part, then — on the first dot — one more
/// digit, or two when `allow_two` (the hundredths place, `%` only).
pub open spec fn parts_shape(body: Seq<u8>, allow_two: bool) -> bool {
    let dot = index(body, b'.');
    if dot < 0 {
        spaces_then_digits(body)
    } else {
        &&& spaces_then_digits(body.subrange(0, dot))
        &&& dot + 1 < body.len()
        &&& body.len() - (dot + 1) <= (if allow_two {
            2int
        } else {
            1
        })
        &&& (forall|k: int| dot + 1 <= k < body.len() ==> is_digit(#[trigger] body[k]))
    }
}

/// What [`parse_permyriad_unbounded`] takes — the `percent.md` row: optional
/// leading ASCII white space, then one or more decimal digits, then an
/// optional dot with one or two more digits (two only before `%`), then one
/// of the three signs `%`, `‰` (0xe2 0x80 0xb0) or `‱` (0xe2 0x80 0xb1). A
/// `‱` takes no dot, and a `‰` takes at most one digit after it.
pub open spec fn percent_shape(p: Seq<u8>) -> bool {
    ||| (p.len() >= 1 && p[p.len() - 1] == b'%' && parts_shape(p.subrange(0, p.len() - 1), true))
    ||| (p.len() >= 3 && p.subrange(p.len() - 3, p.len() as int) == seq![0xe2u8, 0x80u8, 0xb0u8]
        && parts_shape(p.subrange(0, p.len() - 3), false))
    ||| (p.len() >= 3 && p.subrange(p.len() - 3, p.len() as int) == seq![0xe2u8, 0x80u8, 0xb1u8]
        && spaces_then_digits(p.subrange(0, p.len() - 3)))
}

/// Where the dot of `n.de` is found.
proof fn lemma_hundredths(body: Seq<u8>, n: Seq<u8>, d: u8, e: u8)
    requires
        plain_decimal(n),
        body == hundredths_text(n, d, e),
    ensures
        index(body, b'.') == n.len(),
        body.subrange(0, n.len() as int) == n,
        body[n.len() as int + 1] == d,
        body[n.len() as int + 2] == e,
{
    lemma_index(body, b'.');
    assert(body[n.len() as int] == b'.');
    assert forall|i: int| 0 <= i < n.len() implies body[i] != b'.' by {
        assert(body[i] == n[i]);
    }
    assert(body.subrange(0, n.len() as int) =~= n);
}

/// `parse_parts_value_with_tenths_place()` (for a `factor` of 10) and
/// `parse_parts_value_with_hundredths_place()` (100), without the symbol:
/// `body` is what stands before it. One digit may follow a dot, or two in
/// hundredths.
// port: src/basic/percent-util.c parse_parts_value_with_tenths_place tested=settings_differential
// port: src/basic/percent-util.c parse_parts_value_with_hundredths_place tested=settings_differential
fn parse_parts_with_places(body: &[u8], factor: u64) -> (r: Result<u64, i32>)
    requires
        factor == 10 || factor == 100,
    ensures
        r matches Ok(v) ==> v <= INT_MAX,
        plain_decimal(body@) ==> r == parts_spec(spelled(body@) * factor),
        forall|w: Seq<u8>, d: u8, e: u8|
            factor == 100 && plain_decimal(w) && is_digit(d) && is_digit(e) && body@ == #[trigger] hundredths_text(
                w,
                d,
                e,
            ) ==> r == parts_spec(spelled(w) * 100 + (d - b'0') * 10 + (e - b'0')),
        r is Ok ==> parts_shape(body@, factor == 100),
{
    let n = body.len();
    let dot = find_first(body, n, b'.');
    proof {
        assert(body@.subrange(0, n as int) =~= body@);
        lemma_index(body@, b'.');
        assert forall|w: Seq<u8>, d: u8, e: u8|
            plain_decimal(w) && body@ == #[trigger] hundredths_text(w, d, e) implies index(body@, b'.') == w.len()
            && body@.subrange(0, w.len() as int) == w && body@[w.len() as int + 1] == d && body@[w.len() as int + 2]
            == e by {
            lemma_hundredths(body@, w, d, e);
        }
    }
    let (whole, q): (&[u8], u64) = match dot {
        None => (body, 0),
        Some(at) => {
            let places = n - at - 1;
            if places == 1 {
                match decimal_digit(body[at + 1]) {
                    None => return Err(EINVAL),
                    Some(d) => (slice_subrange(body, 0, at), if factor == 100 {
                        d * 10
                    } else {
                        d
                    }),
                }
            } else if places == 2 && factor == 100 {
                match (decimal_digit(body[at + 1]), decimal_digit(body[at + 2])) {
                    (Some(d), Some(e)) => (slice_subrange(body, 0, at), d * 10 + e),
                    _ => return Err(EINVAL),
                }
            } else {
                // Neither no digit nor more of them.
                return Err(EINVAL);
            }
        },
    };
    let v = parse_parts_integer(whole)?;
    proof {
        lemma_digits_value_nonneg(whole@, 0, whole.len() as int, 10);
        if plain_decimal(body@) {
            if dot is Some {
                assert(b'0' <= body@[dot->0 as int]);
            }
            assert(dot is None && q == 0 && whole@ == body@);
            assert(v == spelled(body@));
        }
    }
    assert(v * factor == if factor == 10 {
        v * 10
    } else {
        v * 100
    });
    assert(factor == 10 ==> (INT_MAX - q) as int / factor as int == (INT_MAX - q) / 10);
    assert(factor == 100 ==> (INT_MAX - q) as int / factor as int == (INT_MAX - q) / 100);
    assert(spelled(body@) * factor == if factor == 10 {
        spelled(body@) * 10
    } else {
        spelled(body@) * 100
    });
    if v > (INT_MAX - q) / factor {
        return Err(ERANGE);
    }
    proof {
        // `find_first` returns the first dot, which is `index(body@, '.')`.
        assert(opt_int(dot) == index(body@, b'.'));
        match dot {
            None => {
                assert(whole@ == body@);
            },
            Some(at) => {
                // `whole` is the part before the first dot; `parse_parts_integer`
                // gave `spaces_then_digits(whole@)`, and the one or two bytes
                // after the dot are digits (`decimal_digit` returned `Some`).
                assert(whole@ =~= body@.subrange(0, at as int));
                assert(at + 1 < n);
                assert forall|k: int| at + 1 <= k < n implies is_digit(#[trigger] body@[k]) by {}
            },
        }
    }
    Ok(v * factor + q)
}

/// `parse_permyriad_unbounded()`: parts of ten thousand, more than the
/// whole too.
// port: src/basic/percent-util.c parse_permyriad_unbounded tested=settings_differential
// port: src/basic/percent-util.c parse_parts_value_whole tested=settings_differential
pub fn parse_permyriad_unbounded(p: &[u8]) -> (r: Result<u64, i32>)
    ensures
        r matches Ok(v) ==> v <= INT_MAX,
        forall|n: Seq<u8>| plain_decimal(n) && p@ == #[trigger] percent_text(n) ==> r == parts_spec(spelled(n) * 100),
        forall|n: Seq<u8>| plain_decimal(n) && p@ == #[trigger] permille_text(n) ==> r == parts_spec(spelled(n) * 10),
        forall|n: Seq<u8>| plain_decimal(n) && p@ == #[trigger] permyriad_text(n) ==> r == parts_spec(spelled(n)),
        forall|n: Seq<u8>, d: u8, e: u8|
            plain_decimal(n) && is_digit(d) && is_digit(e) && p@ == #[trigger] percent_text(
                hundredths_text(n, d, e),
            ) ==> r == parts_spec(spelled(n) * 100 + (d - b'0') * 10 + (e - b'0')),
        r is Ok ==> percent_shape(p@),
{
    let ghost len = p@.len();
    proof {
        assert forall|n: Seq<u8>| p@ == #[trigger] percent_text(n) implies p@[len - 1] == b'%' && p@.subrange(0, len - 1)
            == n by {
            assert(p@.subrange(0, len - 1) =~= n);
        }
        assert forall|n: Seq<u8>| p@ == #[trigger] permille_text(n) implies p@.subrange(len - 3, len as int) == seq![
            0xe2u8,
            0x80u8,
            0xb0u8,
        ] && p@.subrange(0, len - 3) == n by {
            assert(p@.subrange(len - 3, len as int) =~= seq![0xe2u8, 0x80u8, 0xb0u8]);
            assert(p@.subrange(0, len - 3) =~= n);
        }
        assert forall|n: Seq<u8>| p@ == #[trigger] permyriad_text(n) implies p@.subrange(len - 3, len as int) == seq![
            0xe2u8,
            0x80u8,
            0xb1u8,
        ] && p@.subrange(0, len - 3) == n by {
            assert(p@.subrange(len - 3, len as int) =~= seq![0xe2u8, 0x80u8, 0xb1u8]);
            assert(p@.subrange(0, len - 3) =~= n);
        }
        if len >= 3 {
            assert(p@.subrange(len - 3, len as int)[2] == p@[len - 1]);
        }
        assert(seq![0xe2u8, 0x80u8, 0xb0u8][2] == 0xb0u8);
        assert(seq![0xe2u8, 0x80u8, 0xb1u8][2] == 0xb1u8);
    }
    // "‱", U+2031, and "‰", U+2030
    let permyriad: [u8; 3] = [0xe2, 0x80, 0xb1];
    let permille: [u8; 3] = [0xe2, 0x80, 0xb0];
    assert(permyriad@ =~= seq![0xe2u8, 0x80u8, 0xb1u8]);
    assert(permille@ =~= seq![0xe2u8, 0x80u8, 0xb0u8]);
    let n = p.len();
    if ends_with(p, &permyriad) {
        let whole = slice_subrange(p, 0, n - 3);
        let r = parse_parts_integer(whole);
        proof {
            if r is Ok {
                assert(p@.subrange(len - 3, len as int) =~= seq![0xe2u8, 0x80u8, 0xb1u8]);
                assert(whole@ =~= p@.subrange(0, len - 3));
                assert(percent_shape(p@));
            }
        }
        return r;
    }
    if ends_with(p, &permille) {
        let whole = slice_subrange(p, 0, n - 3);
        let r = parse_parts_with_places(whole, 10);
        proof {
            if r is Ok {
                assert(p@.subrange(len - 3, len as int) =~= seq![0xe2u8, 0x80u8, 0xb0u8]);
                assert(whole@ =~= p@.subrange(0, len - 3));
                assert(percent_shape(p@));
            }
        }
        return r;
    }
    if n == 0 || p[n - 1] != b'%' {
        return Err(EINVAL);
    }
    let whole = slice_subrange(p, 0, n - 1);
    let r = parse_parts_with_places(whole, 100);
    proof {
        if r is Ok {
            assert(whole@ =~= p@.subrange(0, len - 1));
            assert(percent_shape(p@));
        }
    }
    r
}

/// `parse_permyriad()`: parts of ten thousand, and no more than the whole.
// port: src/basic/percent-util.c parse_permyriad tested=settings_differential
pub fn parse_permyriad(p: &[u8]) -> (r: Result<u64, i32>)
    ensures
        r matches Ok(v) ==> v <= 10000,
{
    match parse_permyriad_unbounded(p) {
        Ok(v) => if v > 10000 {
            Err(ERANGE)
        } else {
            Ok(v)
        },
        Err(e) => Err(e),
    }
}

/// `UINT32_SCALE_FROM_PERMYRIAD()` for up to ten thousand parts: the
/// nearest number on the scale.
pub open spec fn scale_from_permyriad_spec(parts: int) -> int {
    (parts * 0xffff_ffff + 5000) / 10000
}

/// `UINT32_SCALE_TO_PERCENT()`: the nearest percentage.
pub open spec fn scale_to_percent_spec(scale: int) -> int {
    (scale * 100 + 0x7fff_ffff) / 0xffff_ffff
}

/// `UINT32_SCALE_FROM_PERMYRIAD()`: what is above the whole counts as the
/// whole.
// port: src/basic/percent-util.h UINT32_SCALE_FROM_PERMYRIAD tested=settings_differential
pub fn scale_from_permyriad(parts: u64) -> (r: u32)
    ensures
        r == scale_from_permyriad_spec(if parts < 10000 {
            parts as int
        } else {
            10000
        }),
{
    let p = if parts < 10000 {
        parts
    } else {
        10000
    };
    ((p * 0xffff_ffff + 5000) / 10000) as u32
}

/// `UINT32_SCALE_TO_PERCENT()`
// port: src/basic/percent-util.h UINT32_SCALE_TO_PERCENT tested=settings_differential
pub fn scale_to_percent(scale: u32) -> (r: u64)
    ensures
        r == scale_to_percent_spec(scale as int),
        r <= 100,
{
    (scale as u64 * 100 + 0x7fff_ffff) / 0xffff_ffff
}

/// The scale as a percentage in text.
pub fn format_percent(scale: u32) -> (r: Vec<u8>)
    ensures
        r@ == digits_spec(scale_to_percent_spec(scale as int), 10).push(b'%'),
{
    let mut out: Vec<u8> = Vec::new();
    push_number(&mut out, scale_to_percent(scale), 10);
    out.push(b'%');
    assert(out@ =~= digits_spec(scale_to_percent_spec(scale as int), 10).push(b'%'));
    out
}

/// A whole percentage that is put on the scale is shown as itself.
pub proof fn lemma_percent_round_trip(percent: int)
    requires
        0 <= percent <= 100,
    ensures
        0 <= scale_from_permyriad_spec(percent * 100) <= u32::MAX,
        scale_to_percent_spec(scale_from_permyriad_spec(percent * 100)) == percent,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scale() {
        assert_eq!(scale_from_permyriad(0), 0);
        assert_eq!(scale_from_permyriad(10000), u32::MAX);
        assert_eq!(scale_from_permyriad(5000), 0x8000_0000);
    }
}
