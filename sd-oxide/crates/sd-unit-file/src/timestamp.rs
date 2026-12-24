// SPDX-License-Identifier: LGPL-2.1-or-later
// The reading of dates follows time/strptime_l.c of the GNU C Library:
// Copyright (C) 2002-2024 Free Software Foundation, Inc.
//! Time spans and timestamps as text, ported from `src/basic/time-util.c`
//! of systemd v263:
//!
//! - [`format_timespan`] is `format_timespan()`;
//! - [`format_timestamp_style`] is `format_timestamp_style()`;
//! - [`format_timestamp_relative`] is `format_timestamp_relative_full()`,
//!   with the clock's time passed in;
//! - [`parse_timestamp`] is `parse_timestamp()`, with the time passed in;
//!   its verified part is [`parse_timestamp_in`], which leaves the change
//!   of `TZ` for a timestamp that names a time zone file to it.
//!
//! Upstream reads dates with glibc's `strptime()`. The conversions it
//! uses (`%y %Y %m %d %H %M %S %b`, and `%z` in `parse_gmtoff()`) are
//! written out here the way glibc 2.39 reads them in the C locale: a
//! number may have white space in front of it and fewer digits than its field,
//! white space in a format stands for any white space or none, and a month
//! is its English name or the first three letters of it, in any case.
//!
//! Local time comes from the port of glibc's time zone code in
//! [`sd_verified::tz`], with the state of [`crate::localtime::Clock`] in
//! place of the C library's: [`format_timestamp_style`] prints in it, and
//! [`parse_timestamp`] reads in it, in UTC or in the zone a timestamp
//! names. As in [`crate::calendar`], the verified code makes upstream's
//! calls of the C library through [`CTime`], so that a changed
//! `/etc/localtime` is seen when glibc sees it. Where glibc's own
//! behaviour is undefined ([`sd_verified::tz::Undefined`]),
//! [`parse_timestamp`] answers [`Parsed::Unsupported`].
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs, that nothing here panics: every index is in bounds, no
//! arithmetic overflows, every loop ends. What the functions return is
//! compared with v263 by `tests/time_differential.rs` and not proved.
//!
//! Strings are byte strings without NUL, as upstream's are C strings.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and knows the bytes of an array literal but
// not those of a byte string.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains, clippy::byte_char_slices)]
// The shapes below are the ones Verus reads most easily.
#![allow(clippy::ptr_arg, clippy::collapsible_else_if, clippy::collapsible_if, clippy::needless_return)]
#![allow(clippy::manual_map, clippy::question_mark, clippy::type_complexity, clippy::too_many_arguments)]
#![allow(clippy::len_zero, clippy::single_match)]

use crate::calendar::{
    localtime_or_gmtime_usec, localtime_or_gmtime_usec_zone, mktime_or_timegm_usec, parse_fractional_part,
    prefix_nocase, push_int, push_weekday, LocalZone, USEC_TIMESTAMP_FORMATTABLE_MAX,
};
use crate::parse::{
    parse_sec, EINVAL, USEC_INFINITY, USEC_PER_DAY, USEC_PER_HOUR, USEC_PER_MINUTE, USEC_PER_MONTH, USEC_PER_MSEC,
    USEC_PER_SEC, USEC_PER_WEEK, USEC_PER_YEAR,
};
#[cfg(verus_keep_ghost)]
use crate::parse::{
    big_term, format_timespan_spec, frac_field, ipart, lemma_digits_spec_len_bound,
    lemma_format_timespan_round_trip, lemma_pow10_step, lemma_render_len_concat,
    lemma_render_len_mono, lemma_render_span_len, lemma_render_terms_push, lemma_span_value,
    pow10, render_terms, span_terms, sub_term, term_render, time_spec, trender, tvalue, zeros,
    FmtTerm,
};
use sd_verified::bytes::*;
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digit_char_spec, digits_spec, lemma_digits_round_trip};
use sd_verified::civil::*;
use sd_verified::tz::CTime;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `FORMAT_TIMESPAN_MAX`
pub const FORMAT_TIMESPAN_MAX: usize = 64;

/// `FORMAT_TIMESTAMP_MAX`
pub const FORMAT_TIMESTAMP_MAX: usize = 39;

/// `TimestampStyle`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TimestampStyle {
    Pretty,
    Us,
    Utc,
    UsUtc,
    Unix,
    Date,
}

// ---------------------------------------------------------------------------
// Bytes and numbers.
// ---------------------------------------------------------------------------
/// The byte at `i`, or the NUL that ends a C string.
fn at(s: &[u8], i: usize) -> (r: u8)
    ensures
        r != 0 ==> i < s.len(),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

fn is_digit(c: u8) -> (r: bool)
    ensures
        r == (b'0' <= c && c <= b'9'),
{
    b'0' <= c && c <= b'9'
}

/// `isspace()` in the C locale.
fn c_isspace(c: u8) -> bool {
    c == b' ' || (9 <= c && c <= 13)
}

/// `v` in base ten, zero-padded on the left to at least `width` digits: the
/// bytes [`push_u64`] appends. With `width == 0` this is [`crate::parse::ipart`]
/// `(v)`; with `v < 10^width` it is [`crate::parse::frac_field`]`(v, width)`.
pub open spec fn padded_u64(v: nat, width: nat) -> Seq<u8> {
    let d = digits_spec(v as int, 10);
    if width > d.len() {
        zeros((width - d.len()) as nat) + d
    } else {
        d
    }
}

/// With width zero, [`push_u64`] appends the plain decimal [`ipart`].
pub proof fn lemma_padded_ipart(v: nat)
    ensures
        padded_u64(v, 0) == ipart(v),
{
}

/// For `v` below `10^w`, [`push_u64`] of width `w` appends [`frac_field`].
pub proof fn lemma_padded_frac(v: nat, w: nat)
    requires
        w >= 1,
        v < pow10(w),
    ensures
        padded_u64(v, w) == frac_field(v, w),
{
    let d = digits_spec(v as int, 10);
    lemma_digits_spec_len_bound(v, w);
    if w > d.len() {
    } else {
        assert(d.len() == w);
        assert(zeros((w - d.len()) as nat) =~= Seq::<u8>::empty());
        assert(frac_field(v, w) =~= d);
    }
}

/// The number of base-ten digits in a power of ten: `uwid(10^k) == k`.
pub open spec fn uwid(uv: int) -> nat
    decreases uv,
{
    if uv <= 1 {
        0
    } else {
        (uwid(uv / 10) + 1) as nat
    }
}

/// A power of ten has exactly its exponent many digits beyond the units place.
pub proof fn lemma_uwid_pow10(k: nat)
    ensures
        uwid(pow10(k)) == k,
    decreases k,
{
    lemma_pow10_step(k);
    if k == 0 {
    } else {
        lemma_pow10_step((k - 1) as nat);
        assert(pow10(k) == 10 * pow10((k - 1) as nat));
        assert(pow10(k) > 1);
        assert(pow10(k) / 10 == pow10((k - 1) as nat));
        lemma_uwid_pow10((k - 1) as nat);
    }
}

/// `printf("%0*llu", width, v)`
fn push_u64(out: &mut Vec<u8>, v: u64, width: usize)
    requires
        width <= 32,
    ensures
        final(out)@ == old(out)@ + padded_u64(v as nat, width as nat),
{
    let ghost base = out@;
    let ghost dv = digits_spec(v as int, 10);
    proof {
        lemma_digits_round_trip(v as int, 10);
        assert((v as nat) < pow10(20)) by (compute);
        lemma_digits_spec_len_bound(v as nat, 20);
    }
    let mut digits: [u8; 20] = [0;20];
    let mut n: usize = 0;
    let mut mag = v;
    let ghost mut bound: int = u64::MAX as int;
    // `acc` is the most-significant-first run of the `n` digits pulled off so
    // far: `acc[k] == digits[n - 1 - k]`, the order the second loop emits them.
    let ghost mut acc: Seq<u8> = Seq::<u8>::empty();
    loop
        invariant_except_break
            mag == 0 ==> n == 0,
        invariant
            n <= 20,
            mag <= bound,
            n == 0 ==> bound == 18446744073709551615,
            n == 1 ==> bound == 1844674407370955161,
            n == 2 ==> bound == 184467440737095516,
            n == 3 ==> bound == 18446744073709551,
            n == 4 ==> bound == 1844674407370955,
            n == 5 ==> bound == 184467440737095,
            n == 6 ==> bound == 18446744073709,
            n == 7 ==> bound == 1844674407370,
            n == 8 ==> bound == 184467440737,
            n == 9 ==> bound == 18446744073,
            n == 10 ==> bound == 1844674407,
            n == 11 ==> bound == 184467440,
            n == 12 ==> bound == 18446744,
            n == 13 ==> bound == 1844674,
            n == 14 ==> bound == 184467,
            n == 15 ==> bound == 18446,
            n == 16 ==> bound == 1844,
            n == 17 ==> bound == 184,
            n == 18 ==> bound == 18,
            n == 19 ==> bound == 1,
            n == 20 ==> bound == 0,
            dv == digits_spec(v as int, 10),
            dv.len() <= 20,
            acc.len() == n,
            n <= dv.len(),
            forall|k: int| 0 <= k < n ==> acc[k] == #[trigger] digits@[n - 1 - k],
            dv == (if mag == 0 && n > 0 {
                acc
            } else {
                digits_spec(mag as int, 10) + acc
            }),
        ensures
            n >= 1,
            acc.len() == n,
            acc =~= dv,
            forall|k: int| 0 <= k < n ==> acc[k] == #[trigger] digits@[n - 1 - k],
        decreases 21 - n,
    {
        if n >= 20 {
            // Unreachable: a 21st digit would make `dv` longer than 20.
            proof {
                assert(digits_spec(mag as int, 10).len() >= 1) by {
                    lemma_digits_round_trip(mag as int, 10);
                }
                assert(false);
            }
            break;
        }
        let ghost mag0 = mag as int;
        let ghost n_head = n as int;
        let ghost d_head = digits@;
        let ghost acc_head = acc;
        digits[n] = b'0' + (mag % 10) as u8;
        let ghost c = digits@[n as int];
        n += 1;
        mag /= 10;
        proof {
            bound = bound / 10;
            assert(0 <= mag0 % 10 < 10);
            assert(c == digit_char_spec(mag0 % 10));
            // `digits` changed only at `n_head`.
            assert(digits@[n_head] == c);
            assert(forall|j: int| 0 <= j < n_head ==> digits@[j] == #[trigger] d_head[j]);
            // `acc` grows by the new, most-significant digit.
            acc = seq![c] + acc;
            // Index relation carries over: the new head is `digits[n-1]`, the
            // rest is the old relation, over indices `digits` did not touch.
            assert forall|k: int| 0 <= k < n implies acc[k] == #[trigger] digits@[n - 1 - k] by {
                if k == 0 {
                    assert(digits@[n - 1 - k] == digits@[n_head]);
                } else {
                    assert(acc[k] == acc_head[k - 1]);
                    assert(acc_head[k - 1] == d_head[n_head - 1 - (k - 1)]);
                    assert(digits@[n - 1 - k] == d_head[n_head - k]);
                }
            }
            // The decimal of `mag0` is that of `mag0 / 10` with `c` appended.
            if mag0 >= 10 {
                assert(digits_spec(mag0, 10) == digits_spec(mag0 / 10, 10).push(
                    digit_char_spec(mag0 % 10),
                ));
                assert(digits_spec(mag0 / 10, 10).push(c) + acc_head =~= digits_spec(
                    mag as int,
                    10,
                ) + acc);
            } else {
                assert(digits_spec(mag0, 10) == seq![digit_char_spec(mag0)]);
                assert(mag as int == 0);
            }
        }
        if mag == 0 {
            break;
        }
    }
    // Only the `mag == 0` break is reachable, with `n > 0`: `acc == dv`.
    proof {
        assert(acc =~= dv);
    }
    let ghost dlen = n;
    let mut len = n;
    while len < width
        invariant
            width <= 32,
            dlen == n,
            dlen <= len,
            len == dlen || (dlen <= width && len <= width),
            out@ == base + zeros((len - n) as nat),
        decreases width - len,
    {
        proof {
            assert(zeros((len + 1 - n) as nat) =~= zeros((len - n) as nat) + seq![b'0']);
        }
        out.push(b'0');
        len += 1;
    }
    // `len == max(dlen, width)`: the pad count is `width - dlen` or zero.
    proof {
        if width > dlen {
            assert(len == width);
        } else {
            assert(len == dlen);
        }
    }
    let ghost pre = out@;
    while n > 0
        invariant
            n <= dlen,
            dlen <= 20,
            dlen == dv.len(),
            acc.len() == dlen,
            acc =~= dv,
            forall|k: int| 0 <= k < dlen ==> acc[k] == #[trigger] digits@[dlen - 1 - k],
            out@ == pre + acc.subrange(0, dlen - n),
        decreases n,
    {
        proof {
            assert(acc[dlen - n] == digits@[dlen - 1 - (dlen - n)]);
            assert(dlen - 1 - (dlen - n) == n - 1);
            assert(acc.subrange(0, dlen - (n - 1)) =~= acc.subrange(0, dlen - n).push(
                acc[dlen - n],
            ));
        }
        n -= 1;
        out.push(digits[n]);
    }
    proof {
        assert(acc.subrange(0, dlen - 0) =~= acc);
        assert(out@ =~= base + padded_u64(v as nat, width as nat));
    }
}

/// `usec_add()`: the sum, or infinity where it overflows.
fn usec_add(a: u64, b: u64) -> u64 {
    if a > USEC_INFINITY - b {
        USEC_INFINITY
    } else {
        a + b
    }
}

// ---------------------------------------------------------------------------
// Time spans.
// ---------------------------------------------------------------------------
/// The units of `format_timespan()`: the length of each, and where its
/// suffix lies in the second value.
fn span_units() -> (r: ([u64; 9], [u8; 17], [usize; 10]))
    ensures
        forall|i: int| 0 <= i < 9 ==> #[trigger] r.0[i] >= 1,
        forall|i: int| 0 <= i < 9 ==> r.2[i] <= #[trigger] r.2[i + 1] <= 17,
        r.0@ == seq![
            USEC_PER_YEAR,
            USEC_PER_MONTH,
            USEC_PER_WEEK,
            USEC_PER_DAY,
            USEC_PER_HOUR,
            USEC_PER_MINUTE,
            USEC_PER_SEC,
            USEC_PER_MSEC,
            1u64,
        ],
        r.1@ == seq![
            b'y', b'm', b'o', b'n', b't', b'h', b'w', b'd', b'h', b'm', b'i', b'n', b's', b'm',
            b's', b'u', b's',
        ],
        r.2@ == seq![0usize, 1, 6, 7, 8, 9, 12, 13, 15, 17],
{
    (
        [
            USEC_PER_YEAR,
            USEC_PER_MONTH,
            USEC_PER_WEEK,
            USEC_PER_DAY,
            USEC_PER_HOUR,
            USEC_PER_MINUTE,
            USEC_PER_SEC,
            USEC_PER_MSEC,
            1,
        ],
        [
            b'y',
            b'm', b'o', b'n', b't', b'h',
            b'w',
            b'd',
            b'h',
            b'm', b'i', b'n',
            b's',
            b'm', b's',
            b'u', b's',
        ],
        [0, 1, 6, 7, 8, 9, 12, 13, 15, 17],
    )
}

// ---------------------------------------------------------------------------
// The executable link for `format_timespan(_, 0)`.
//
// `span_state` folds the loop of `format_timespan_buf` at accuracy 0: given the
// three arrays `u`, `s`, `st` of `span_units()` and the finite value `t0`, it
// returns, for each loop index `i`, the value `t` holds at the head of
// iteration `i` and the term list emitted before it. `lemma_span_state_terms`
// proves the fold's final list is exactly `span_terms`, so the executable's
// output is `render_terms(span_terms(t))`, the `format_timespan_spec`.
// ---------------------------------------------------------------------------
/// The `(t, emitted terms)` pair at the head of loop iteration `i`.
pub open spec fn span_state(t0: nat, u: Seq<u64>, s: Seq<u8>, st: Seq<usize>, i: int) -> (nat,
    Seq<FmtTerm>)
    decreases i,
{
    if i <= 0 {
        (t0, Seq::<FmtTerm>::empty())
    } else {
        let (tr, em) = span_state(t0, u, s, st, i - 1);
        let unit = u[i - 1] as nat;
        let suf = s.subrange(st[i - 1] as int, st[i] as int);
        if tr == 0 || tr < unit {
            (tr, em)
        } else {
            let a = tr / unit;
            let b = tr % unit;
            let dot = tr < USEC_PER_MINUTE as nat && b > 0;
            let term = FmtTerm {
                a,
                frac: if dot {
                    frac_field(b, uwid(unit as int))
                } else {
                    Seq::<u8>::empty()
                },
                mult: unit as int,
                suf,
            };
            (if dot { 0nat } else { b }, em.push(term))
        }
    }
}

/// Once `t` reaches zero the fold stops changing: the executable breaks.
pub proof fn lemma_span_state_stuck(t0: nat, u: Seq<u64>, s: Seq<u8>, st: Seq<usize>, i: int, j: int)
    requires
        0 <= i <= j,
        span_state(t0, u, s, st, i).0 == 0,
    ensures
        span_state(t0, u, s, st, j) == span_state(t0, u, s, st, i),
    decreases j - i,
{
    if j > i {
        lemma_span_state_stuck(t0, u, s, st, i, j - 1);
    }
}

/// The emitted list only grows, so its rendering only gets longer.
pub proof fn lemma_span_state_render_mono(
    t0: nat,
    u: Seq<u64>,
    s: Seq<u8>,
    st: Seq<usize>,
    i: int,
    j: int,
)
    requires
        0 <= i <= j,
    ensures
        render_terms(span_state(t0, u, s, st, i).1).len() <= render_terms(
            span_state(t0, u, s, st, j).1,
        ).len(),
    decreases j - i,
{
    if j > i {
        lemma_span_state_render_mono(t0, u, s, st, i, j - 1);
        let (tr, em) = span_state(t0, u, s, st, j - 1);
        let unit = u[j - 1] as nat;
        let suf = s.subrange(st[j - 1] as int, st[j] as int);
        if tr == 0 || tr < unit {
            assert(span_state(t0, u, s, st, j).1 == em);
        } else {
            let a = tr / unit;
            let b = tr % unit;
            let dot = tr < USEC_PER_MINUTE as nat && b > 0;
            let term = FmtTerm {
                a,
                frac: if dot {
                    frac_field(b, uwid(unit as int))
                } else {
                    Seq::<u8>::empty()
                },
                mult: unit as int,
                suf,
            };
            assert(span_state(t0, u, s, st, j).1 == em.push(term));
            lemma_render_terms_push(em, term);
        }
    }
}

/// A whole-unit step (year through minute): because the unit is at least a
/// minute, the dot path never fires, so the step appends `big_term`.
pub proof fn lemma_big_step(t0: nat, u: Seq<u64>, s: Seq<u8>, st: Seq<usize>, k: int, unit: u64, suf: Seq<u8>)
    requires
        1 <= k,
        k - 1 < u.len(),
        k < st.len(),
        0 <= st[k - 1] <= st[k] <= s.len(),
        u[k - 1] == unit,
        s.subrange(st[k - 1] as int, st[k] as int) == suf,
        unit as nat >= USEC_PER_MINUTE as nat,
    ensures
        span_state(t0, u, s, st, k) == (
            span_state(t0, u, s, st, k - 1).0 % (unit as nat),
            span_state(t0, u, s, st, k - 1).1 + big_term(
                span_state(t0, u, s, st, k - 1).0 / (unit as nat),
                unit as int,
                suf,
            ),
        ),
{
    assert(USEC_PER_MINUTE > 0) by (compute);
    let (tr, em) = span_state(t0, u, s, st, k - 1);
    let unitn = unit as nat;
    assert(unitn > 0);
    if tr == 0 || tr < unitn {
        assert(tr < unitn);
        vstd::arithmetic::div_mod::lemma_small_mod(tr, unitn);
        assert(tr / unitn == 0) by (nonlinear_arith)
            requires
                tr < unitn,
                unitn > 0,
        ;
        assert(big_term(tr / unitn, unit as int, suf) =~= Seq::<FmtTerm>::empty());
        assert(em + big_term(tr / unitn, unit as int, suf) =~= em);
    } else {
        let a = tr / unitn;
        let b = tr % unitn;
        assert(tr >= unitn);
        assert(!(tr < USEC_PER_MINUTE as nat));
        let term = FmtTerm { a, frac: Seq::<u8>::empty(), mult: unit as int, suf };
        vstd::arithmetic::div_mod::lemma_div_is_ordered(unitn as int, tr as int, unitn as int);
        assert((unitn as int) / (unitn as int) == 1) by (nonlinear_arith)
            requires
                unitn > 0,
        ;
        assert(a >= 1);
        assert(big_term(a, unit as int, suf) == seq![term]);
        assert(em.push(term) =~= em + seq![term]);
    }
}

/// The three sub-minute units (second, millisecond, microsecond) together
/// append exactly `sub_term(sub)`, where `sub` is the value left after the
/// minute step. The dot path makes the fraction fields the spec's `frac_field`.
pub proof fn lemma_sub_steps(t0: nat, u: Seq<u64>, s: Seq<u8>, st: Seq<usize>)
    requires
        u == seq![
            USEC_PER_YEAR,
            USEC_PER_MONTH,
            USEC_PER_WEEK,
            USEC_PER_DAY,
            USEC_PER_HOUR,
            USEC_PER_MINUTE,
            USEC_PER_SEC,
            USEC_PER_MSEC,
            1u64,
        ],
        s == seq![
            b'y', b'm', b'o', b'n', b't', b'h', b'w', b'd', b'h', b'm', b'i', b'n', b's', b'm',
            b's', b'u', b's',
        ],
        st == seq![0usize, 1, 6, 7, 8, 9, 12, 13, 15, 17],
        span_state(t0, u, s, st, 6).0 < USEC_PER_MINUTE as nat,
    ensures
        span_state(t0, u, s, st, 9).1 == span_state(t0, u, s, st, 6).1 + sub_term(
            span_state(t0, u, s, st, 6).0,
        ),
{
    assert(USEC_PER_SEC == pow10(6)) by (compute);
    assert(USEC_PER_MSEC == pow10(3)) by (compute);
    lemma_uwid_pow10(6);
    lemma_uwid_pow10(3);
    assert(uwid(USEC_PER_SEC as int) == 6);
    assert(uwid(USEC_PER_MSEC as int) == 3);
    assert(s.subrange(st[6] as int, st[7] as int) =~= seq![b's']);
    assert(s.subrange(st[7] as int, st[8] as int) =~= seq![b'm', b's']);
    assert(s.subrange(st[8] as int, st[9] as int) =~= seq![b'u', b's']);
    let em6 = span_state(t0, u, s, st, 6).1;
    let sub = span_state(t0, u, s, st, 6).0;
    if sub >= USEC_PER_SEC as nat {
        let a = sub / USEC_PER_SEC as nat;
        let b = sub % USEC_PER_SEC as nat;
        let frac = if b > 0 { frac_field(b, 6) } else { Seq::<u8>::empty() };
        let term = FmtTerm { a, frac, mult: USEC_PER_SEC as int, suf: seq![b's'] };
        assert(span_state(t0, u, s, st, 7) == (if b > 0 { 0nat } else { b }, em6.push(term)));
        assert(sub_term(sub) == seq![term]);
        assert(span_state(t0, u, s, st, 7).0 == 0);
        lemma_span_state_stuck(t0, u, s, st, 7, 9);
        assert(em6.push(term) =~= em6 + sub_term(sub));
    } else if sub >= USEC_PER_MSEC as nat {
        let a = sub / USEC_PER_MSEC as nat;
        let b = sub % USEC_PER_MSEC as nat;
        let frac = if b > 0 { frac_field(b, 3) } else { Seq::<u8>::empty() };
        let term = FmtTerm { a, frac, mult: USEC_PER_MSEC as int, suf: seq![b'm', b's'] };
        assert(span_state(t0, u, s, st, 7).0 == sub && span_state(t0, u, s, st, 7).1 == em6);
        assert(span_state(t0, u, s, st, 8) == (if b > 0 { 0nat } else { b }, em6.push(term)));
        assert(sub_term(sub) == seq![term]);
        assert(span_state(t0, u, s, st, 8).0 == 0);
        lemma_span_state_stuck(t0, u, s, st, 8, 9);
        assert(em6.push(term) =~= em6 + sub_term(sub));
    } else if sub >= 1 {
        let term = FmtTerm { a: sub, frac: Seq::<u8>::empty(), mult: 1int, suf: seq![b'u', b's'] };
        assert(span_state(t0, u, s, st, 7).0 == sub && span_state(t0, u, s, st, 7).1 == em6);
        assert(span_state(t0, u, s, st, 8).0 == sub && span_state(t0, u, s, st, 8).1 == em6);
        assert(sub % 1 == 0);
        assert(span_state(t0, u, s, st, 9) == (0nat, em6.push(term)));
        assert(sub_term(sub) == seq![term]);
        assert(em6.push(term) =~= em6 + sub_term(sub));
    } else {
        assert(sub == 0);
        lemma_span_state_stuck(t0, u, s, st, 6, 9);
        assert(sub_term(sub) =~= Seq::<FmtTerm>::empty());
        assert(em6 + sub_term(sub) =~= em6);
    }
}

/// The fold over all nine units yields exactly `span_terms(t0)`: the six
/// whole-unit steps build the place-value terms, the three sub-minute steps
/// build `sub_term`.
pub proof fn lemma_span_state_terms(t0: nat, u: Seq<u64>, s: Seq<u8>, st: Seq<usize>)
    requires
        u == seq![
            USEC_PER_YEAR,
            USEC_PER_MONTH,
            USEC_PER_WEEK,
            USEC_PER_DAY,
            USEC_PER_HOUR,
            USEC_PER_MINUTE,
            USEC_PER_SEC,
            USEC_PER_MSEC,
            1u64,
        ],
        s == seq![
            b'y', b'm', b'o', b'n', b't', b'h', b'w', b'd', b'h', b'm', b'i', b'n', b's', b'm',
            b's', b'u', b's',
        ],
        st == seq![0usize, 1, 6, 7, 8, 9, 12, 13, 15, 17],
        1 <= t0,
    ensures
        span_state(t0, u, s, st, 9).1 == span_terms(t0),
{
    assert(USEC_PER_YEAR as nat >= USEC_PER_MINUTE as nat) by (compute);
    assert(USEC_PER_MONTH as nat >= USEC_PER_MINUTE as nat) by (compute);
    assert(USEC_PER_WEEK as nat >= USEC_PER_MINUTE as nat) by (compute);
    assert(USEC_PER_DAY as nat >= USEC_PER_MINUTE as nat) by (compute);
    assert(USEC_PER_HOUR as nat >= USEC_PER_MINUTE as nat) by (compute);
    assert(USEC_PER_MINUTE as nat >= USEC_PER_MINUTE as nat);
    // Whole-unit suffix slices.
    assert(s.subrange(st[0] as int, st[1] as int) =~= seq![b'y']);
    assert(s.subrange(st[1] as int, st[2] as int) =~= seq![b'm', b'o', b'n', b't', b'h']);
    assert(s.subrange(st[2] as int, st[3] as int) =~= seq![b'w']);
    assert(s.subrange(st[3] as int, st[4] as int) =~= seq![b'd']);
    assert(s.subrange(st[4] as int, st[5] as int) =~= seq![b'h']);
    assert(s.subrange(st[5] as int, st[6] as int) =~= seq![b'm', b'i', b'n']);
    lemma_big_step(t0, u, s, st, 1, USEC_PER_YEAR, seq![b'y']);
    lemma_big_step(t0, u, s, st, 2, USEC_PER_MONTH, seq![b'm', b'o', b'n', b't', b'h']);
    lemma_big_step(t0, u, s, st, 3, USEC_PER_WEEK, seq![b'w']);
    lemma_big_step(t0, u, s, st, 4, USEC_PER_DAY, seq![b'd']);
    lemma_big_step(t0, u, s, st, 5, USEC_PER_HOUR, seq![b'h']);
    lemma_big_step(t0, u, s, st, 6, USEC_PER_MINUTE, seq![b'm', b'i', b'n']);
    // Name the place-value decomposition, matching `span_terms`.
    let y = t0 / USEC_PER_YEAR as nat;
    let r1 = t0 % USEC_PER_YEAR as nat;
    let mo = r1 / USEC_PER_MONTH as nat;
    let r2 = r1 % USEC_PER_MONTH as nat;
    let w = r2 / USEC_PER_WEEK as nat;
    let r3 = r2 % USEC_PER_WEEK as nat;
    let d = r3 / USEC_PER_DAY as nat;
    let r4 = r3 % USEC_PER_DAY as nat;
    let h = r4 / USEC_PER_HOUR as nat;
    let r5 = r4 % USEC_PER_HOUR as nat;
    let mi = r5 / USEC_PER_MINUTE as nat;
    let sub = r5 % USEC_PER_MINUTE as nat;
    let by_ = big_term(y, USEC_PER_YEAR as int, seq![b'y']);
    let bmo = big_term(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h']);
    let bw = big_term(w, USEC_PER_WEEK as int, seq![b'w']);
    let bd = big_term(d, USEC_PER_DAY as int, seq![b'd']);
    let bh = big_term(h, USEC_PER_HOUR as int, seq![b'h']);
    let bmi = big_term(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n']);
    assert(span_state(t0, u, s, st, 1).1 =~= by_);
    assert(span_state(t0, u, s, st, 1).0 == r1);
    assert(span_state(t0, u, s, st, 2).1 == by_ + bmo);
    assert(span_state(t0, u, s, st, 2).0 == r2);
    assert(span_state(t0, u, s, st, 3).1 == by_ + bmo + bw);
    assert(span_state(t0, u, s, st, 3).0 == r3);
    assert(span_state(t0, u, s, st, 4).1 == by_ + bmo + bw + bd);
    assert(span_state(t0, u, s, st, 4).0 == r4);
    assert(span_state(t0, u, s, st, 5).1 == by_ + bmo + bw + bd + bh);
    assert(span_state(t0, u, s, st, 5).0 == r5);
    assert(span_state(t0, u, s, st, 6).1 == by_ + bmo + bw + bd + bh + bmi);
    assert(span_state(t0, u, s, st, 6).0 == sub);
    vstd::arithmetic::div_mod::lemma_mod_bound(r4 as int, USEC_PER_MINUTE as int);
    assert(sub < USEC_PER_MINUTE as nat);
    lemma_sub_steps(t0, u, s, st);
    assert(span_state(t0, u, s, st, 9).1 == (by_ + bmo + bw + bd + bh + bmi) + sub_term(sub));
    assert(span_terms(t0) == by_ + bmo + bw + bd + bh + bmi + sub_term(sub));
}

/// `format_timespan()` into a buffer of `l` bytes: the text without its
/// NUL.
// port: src/basic/time-util.c format_timespan tested=time_differential
#[verifier::rlimit(800)]
pub fn format_timespan_buf(t: u64, accuracy: u64, l: usize) -> (out: Vec<u8>)
    requires
        l > 0,
    ensures
        accuracy == 0 && 1 <= t < USEC_INFINITY && l == FORMAT_TIMESPAN_MAX ==> out@
            == format_timespan_spec(t as nat),
{
    let mut out: Vec<u8> = Vec::new();
    let mut t = t;
    let mut l = l;
    if t == USEC_INFINITY || t == 0 {
        // strncpy() of l - 1 bytes
        let text: [u8; 8] = [b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'];
        let zero: [u8; 1] = [b'0'];
        let mut i = 0;
        if t == 0 {
            if l > 1 {
                out.push(zero[0]);
            }
            return out;
        }
        while i < 8 && i < l - 1
            invariant
                l > 0,
            decreases 8 - i,
        {
            out.push(text[i]);
            i += 1;
        }
        return out;
    }
    let (units, suffixes, starts) = span_units();
    let mut something = false;
    let mut i = 0;
    let ghost big_t = t as nat;
    let ghost uarr = units@;
    let ghost sarr = suffixes@;
    let ghost starr = starts@;
    let ghost lorig = l;
    proof {
        assert(1 <= big_t < u64::MAX as nat);
        // The units below a minute are exactly second, millisecond, microsecond.
        assert forall|k: int|
            0 <= k < 9 && uarr[k] < USEC_PER_MINUTE implies (uarr[k] == USEC_PER_SEC || uarr[k]
            == USEC_PER_MSEC || uarr[k] == 1) by {}
    }
    // The result of this function can be parsed with parse_sec
    while i < 9
        invariant
            l > 0,
            0 <= i <= 9,
            forall|k: int| 0 <= k < 9 ==> #[trigger] units[k] >= 1,
            forall|k: int| 0 <= k < 9 ==> starts[k] <= #[trigger] starts[k + 1] <= 17,
            units@ == uarr,
            suffixes@ == sarr,
            starts@ == starr,
            1 <= big_t < u64::MAX as nat,
            uarr == seq![
                USEC_PER_YEAR,
                USEC_PER_MONTH,
                USEC_PER_WEEK,
                USEC_PER_DAY,
                USEC_PER_HOUR,
                USEC_PER_MINUTE,
                USEC_PER_SEC,
                USEC_PER_MSEC,
                1u64,
            ],
            sarr == seq![
                b'y', b'm', b'o', b'n', b't', b'h', b'w', b'd', b'h', b'm', b'i', b'n', b's',
                b'm', b's', b'u', b's',
            ],
            starr == seq![0usize, 1, 6, 7, 8, 9, 12, 13, 15, 17],
            (accuracy == 0 && lorig == FORMAT_TIMESPAN_MAX) ==> {
                &&& t == span_state(big_t, uarr, sarr, starr, i as int).0
                &&& out@ == render_terms(span_state(big_t, uarr, sarr, starr, i as int).1)
                &&& something == (span_state(big_t, uarr, sarr, starr, i as int).1.len() > 0)
                &&& l + out@.len() == FORMAT_TIMESPAN_MAX
            },
        ensures
            (accuracy == 0 && lorig == FORMAT_TIMESPAN_MAX) ==> out@ == render_terms(
                span_state(big_t, uarr, sarr, starr, 9).1,
            ),
        decreases 9 - i,
    {
        let unit = units[i];
        assert(units[i as int] >= 1);
        assert(starts[i as int] <= starts[i as int + 1] <= 17);
        let ghost guard = accuracy == 0 && lorig == FORMAT_TIMESPAN_MAX;
        let ghost tr = t as nat;
        let ghost em = span_state(big_t, uarr, sarr, starr, i as int).1;
        // Under the guard, the emitted list renders to at most 42 bytes.
        proof {
            if guard {
                lemma_span_state_terms(big_t, uarr, sarr, starr);
                lemma_render_span_len(big_t);
                lemma_span_state_render_mono(big_t, uarr, sarr, starr, i as int, 9);
                assert(out@.len() <= 42);
            }
        }
        if t == 0 {
            proof {
                if guard {
                    lemma_span_state_stuck(big_t, uarr, sarr, starr, i as int, 9);
                }
            }
            break;
        }
        if t < accuracy && something {
            break;
        }
        if t < unit {
            proof {
                if guard {
                    assert(tr < unit as nat);
                    assert(span_state(big_t, uarr, sarr, starr, (i + 1) as int) == (tr, em));
                }
            }
            i += 1;
            continue;
        }
        if l <= 1 {
            proof {
                if guard {
                    assert(false);
                }
            }
            break;
        }
        let a = t / unit;
        let mut b = t % unit;
        let ghost unitn = unit as nat;
        let ghost dotg = tr < USEC_PER_MINUTE as nat && tr % unitn > 0;
        let ghost suf = sarr.subrange(starr[i as int] as int, starr[i as int + 1] as int);
        let ghost term_spec = FmtTerm {
            a: tr / unitn,
            frac: if dotg {
                frac_field(tr % unitn, uwid(unitn as int))
            } else {
                Seq::<u8>::empty()
            },
            mult: unitn as int,
            suf,
        };
        proof {
            if guard {
                assert(tr >= unitn && tr != 0);
                assert(span_state(big_t, uarr, sarr, starr, (i + 1) as int) == (if dotg {
                    0nat
                } else {
                    tr % unitn
                }, em.push(term_spec)));
            }
        }
        let mut piece: Vec<u8> = Vec::new();
        if out.len() > 0 {
            piece.push(b' ');
        }
        let ghost lead = if em.len() > 0 {
            seq![b' ']
        } else {
            Seq::<u8>::empty()
        };
        proof {
            if guard {
                assert(piece@ =~= lead);
            }
        }
        let mut done = false;
        // Let's see if we should shows this in dot notation
        if t < USEC_PER_MINUTE && b > 0 {
            // A signed char upstream. It cannot leave that range: the
            // unit is at most a second here, and the accuracy has at most
            // twenty digits.
            let mut j: i128 = 0;
            let mut cc = unit;
            while cc > 1
                invariant
                    0 <= j,
                    j + cc <= unit,
                    uwid(unit as int) == j + uwid(cc as int),
                decreases cc,
            {
                j += 1;
                cc /= 10;
            }
            proof {
                assert(cc <= 1);
                assert(uwid(cc as int) == 0);
                assert(j == uwid(unit as int));
            }
            let ghost jw = j;
            let mut cc = accuracy;
            let ghost j0 = j;
            while cc > 1
                invariant
                    j >= j0 - (accuracy - cc),
                    0 <= j0 <= u64::MAX,
                    accuracy == 0 ==> (cc == 0 && j == jw && b == tr % unitn),
                decreases cc,
            {
                b /= 10;
                j -= 1;
                cc /= 10;
            }
            if j > 0 {
                proof {
                    if guard {
                        // In the dot path the unit is a second or a millisecond.
                        assert(unit < USEC_PER_MINUTE);
                        assert(unit == USEC_PER_SEC || unit == USEC_PER_MSEC);
                        assert(USEC_PER_SEC == pow10(6)) by (compute);
                        assert(USEC_PER_MSEC == pow10(3)) by (compute);
                        if unit == USEC_PER_SEC {
                            lemma_uwid_pow10(6);
                        } else {
                            lemma_uwid_pow10(3);
                        }
                        assert(unit as int == pow10(uwid(unit as int)));
                        assert((b as nat) < pow10(uwid(unit as int)));
                        assert(j == uwid(unit as int) && j <= 32);
                    }
                }
                push_u64(&mut piece, a, 0);
                piece.push(b'.');
                push_u64(&mut piece, b, if j <= 32 { j as usize } else { 32 });
                proof {
                    if guard {
                        lemma_padded_ipart(a as nat);
                        lemma_padded_frac(b as nat, uwid(unit as int));
                        assert(a as nat == term_spec.a);
                        assert(b as nat == tr % unitn);
                        assert(term_spec.frac == frac_field(b as nat, uwid(unit as int)));
                        assert(term_spec.frac.len() > 0);
                        assert(piece@ =~= lead + ipart(a as nat) + seq![b'.'] + term_spec.frac);
                    }
                }
                t = 0;
                done = true;
            }
        }
        // No? Then let's show it normally
        if !done {
            push_u64(&mut piece, a, 0);
            proof {
                if guard {
                    lemma_padded_ipart(a as nat);
                    assert(!dotg);
                    assert(a as nat == term_spec.a);
                    assert(term_spec.frac =~= Seq::<u8>::empty());
                    assert(piece@ =~= lead + ipart(a as nat));
                }
            }
            t = b;
        }
        append(&mut piece, slice_subrange(suffixes.as_slice(), starts[i], starts[i + 1]));
        proof {
            if guard {
                assert(suffixes@.subrange(starts[i as int] as int, starts[i as int + 1] as int)
                    =~= suf);
                assert(a as nat == term_spec.a);
                if done {
                    assert(term_spec.frac.len() > 0);
                    assert(trender(term_spec) =~= ipart(a as nat) + seq![b'.'] + term_spec.frac
                        + suf);
                } else {
                    assert(term_spec.frac.len() == 0);
                    assert(trender(term_spec) =~= ipart(a as nat) + suf);
                }
                assert(piece@ =~= lead + trender(term_spec));
            }
        }
        // snprintf() writes what fits and returns the length of all of it.
        let n = if piece.len() < l - 1 {
            piece.len()
        } else {
            l - 1
        };
        proof {
            if guard {
                lemma_render_terms_push(em, term_spec);
                lemma_span_state_terms(big_t, uarr, sarr, starr);
                lemma_render_span_len(big_t);
                lemma_span_state_render_mono(big_t, uarr, sarr, starr, (i + 1) as int, 9);
                assert(render_terms(em.push(term_spec)).len() <= 42);
                assert(out@.len() + piece@.len() <= 42);
                assert(n == piece@.len());
            }
        }
        append(&mut out, slice_subrange(piece.as_slice(), 0, n));
        proof {
            if guard {
                assert(piece@.subrange(0, n as int) =~= piece@);
                lemma_render_terms_push(em, term_spec);
                assert(out@ =~= render_terms(em.push(term_spec)));
            }
        }
        l -= n;
        something = true;
        i += 1;
    }
    proof {
        if accuracy == 0 && lorig == FORMAT_TIMESPAN_MAX {
            lemma_span_state_terms(big_t, uarr, sarr, starr);
            assert(format_timespan_spec(big_t) == render_terms(span_terms(big_t)));
        }
    }
    out
}

/// `format_timespan()` into `FORMAT_TIMESPAN_MAX` bytes, as the
/// `FORMAT_TIMESPAN()` macro calls it.
///
/// At accuracy 0 the output is exactly [`format_timespan_spec`], and over the
/// range `1 <= t < (u64::MAX / USEC_PER_YEAR) * USEC_PER_YEAR` it reads back as
/// the same number of microseconds: `time_spec(out, unit) == Ok(t)`, so
/// `parse_sec`/`parse_time` (whose `number_view` is `time_spec`) return `Ok(t)`.
/// At the `584542y` boundary and above the year count overflows the parser and
/// the round trip fails (see [`crate::parse::span_round_trip_max`]).
pub fn format_timespan(t: u64, accuracy: u64) -> (out: Vec<u8>)
    ensures
        accuracy == 0 && 1 <= t < USEC_INFINITY ==> out@ == format_timespan_spec(t as nat),
        accuracy == 0 && 1 <= t && (t as int) / (USEC_PER_YEAR as int) < (u64::MAX as int) / (
        USEC_PER_YEAR as int) ==> (forall|unit: int| unit > 0 ==> #[trigger] time_spec(
            out@,
            unit,
        ) == Ok::<int, i32>(t as int)),
{
    let out = format_timespan_buf(t, accuracy, FORMAT_TIMESPAN_MAX);
    proof {
        if accuracy == 0 && 1 <= t && (t as int) / (USEC_PER_YEAR as int) < (u64::MAX as int) / (
        USEC_PER_YEAR as int) {
            // Below the parser threshold, t is below infinity, so the output is
            // the spec rendering; the model round trip then reads it back.
            assert((u64::MAX as int) / (USEC_PER_YEAR as int) * (USEC_PER_YEAR as int)
                < u64::MAX as int) by (compute);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t as int, USEC_PER_YEAR as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(t as int, USEC_PER_YEAR as int);
            assert(t < USEC_INFINITY);
            assert(out@ == format_timespan_spec(t as nat));
            assert forall|unit: int| unit > 0 implies #[trigger] time_spec(out@, unit)
                == Ok::<int, i32>(t as int) by {
                lemma_format_timespan_round_trip(t as nat, unit);
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Timestamps as text.
// ---------------------------------------------------------------------------
fn push_x(out: &mut Vec<u8>, n: usize) {
    let mut i = 0;
    while i < n
        decreases n - i,
    {
        out.push(b'X');
        i += 1;
    }
}

/// `format_timestamp_style()` into a buffer of `l` bytes, in the time
/// zone of the C library `z` ([`crate::localtime::Clock`]) for the styles
/// that are not UTC's. `None` is upstream's `NULL`: the timestamp is not
/// set or the text does not fit.
// port: src/basic/time-util.c format_timestamp_style tested=time_differential
pub fn format_timestamp_style<C: CTime>(t: u64, style: TimestampStyle, l: usize, z: &mut C) -> (r: Option<Vec<u8>>) {
    let mut out: Vec<u8> = Vec::new();
    if t == 0 || t == USEC_INFINITY {
        // Timestamp is unset
        return None;
    }
    if style == TimestampStyle::Unix {
        if l < 3 {
            // not enough space for even the shortest of forms
            return None;
        }
        out.push(b'@');
        // round down μs → s
        push_u64(&mut out, t / USEC_PER_SEC, 0);
        if out.len() >= l {
            return None;
        }
        return Some(out);
    }
    let utc = style == TimestampStyle::Utc || style == TimestampStyle::UsUtc || style == TimestampStyle::Date;
    let us = style == TimestampStyle::Us || style == TimestampStyle::UsUtc;
    let date = style == TimestampStyle::Date;
    // Let's not format times with years > 9999
    if t > USEC_TIMESTAMP_FORMATTABLE_MAX {
        out.push(b'-');
        out.push(b'-');
        out.push(b'-');
        out.push(b' ');
        push_x(&mut out, 4);
        out.push(b'-');
        push_x(&mut out, 2);
        out.push(b'-');
        push_x(&mut out, 2);
        if !date {
            out.push(b' ');
            push_x(&mut out, 2);
            out.push(b':');
            push_x(&mut out, 2);
            out.push(b':');
            push_x(&mut out, 2);
            if us {
                out.push(b'.');
                push_x(&mut out, 6);
            }
            if utc {
                out.push(b' ');
                out.push(b'U');
                out.push(b'T');
                out.push(b'C');
            }
        }
        if l <= out.len() {
            return None;
        }
        return Some(out);
    }
    // week day, space and date; space and time; "." and microsecond part;
    // space and shortest possible zone
    let need: usize = 3 + 1 + 10 + (if date {
        0
    } else {
        1 + 8 + (if us {
            1 + 6
        } else {
            0
        }) + 1 + (if utc {
            3
        } else {
            1
        })
    }) + 1;
    if l < need {
        // Not enough space even for the shortest form.
        return None;
    }
    let (tm, zone) = match localtime_or_gmtime_usec_zone(t, utc, z) {
        Ok(x) => x,
        Err(_) => return None,
    };
    // Start with the week day
    push_weekday(
        &mut out,
        if tm.wday == 0 {
            6
        } else {
            (tm.wday - 1) as usize
        },
    );
    // No year after 9999 gets here, so strftime()'s text always fits.
    out.push(b' ');
    let year = if tm.year <= 1_000_000_000 {
        tm.year + 1900
    } else {
        tm.year
    };
    push_int(&mut out, year, 0);
    out.push(b'-');
    push_int(&mut out, tm.mon + 1, 2);
    out.push(b'-');
    push_int(&mut out, tm.mday, 2);
    if date {
        return Some(out);
    }
    // Add the main components
    out.push(b' ');
    push_int(&mut out, tm.hour, 2);
    out.push(b':');
    push_int(&mut out, tm.min, 2);
    out.push(b':');
    push_int(&mut out, tm.sec, 2);
    // Append the microseconds part, if that's requested
    if us {
        if l < 8 || out.len() > l - 8 {
            // Microseconds part doesn't fit.
            return None;
        }
        out.push(b'.');
        push_u64(&mut out, t % USEC_PER_SEC, 6);
    }
    // Append the timezone
    let n = out.len();
    if n > l {
        return None;
    }
    if utc {
        if l - n < 5 {
            // "UTC" doesn't fit.
            return None;
        }
        out.push(b' ');
        out.push(b'U');
        out.push(b'T');
        out.push(b'C');
    } else if zone.len() > 0 {
        // An explicit timezone is specified, let's use it, if it fits
        if l - n < 2 || zone.len() > l - n - 2 {
            // The full time zone does not fit in. Yuck.
            if l - n < 8 {
                // Not even enough space for the POSIX minimum (of 6)?
                return None;
            }
            // So the time zone doesn't fit in fully, but the caller
            // passed enough space for the POSIX minimum time zone length.
            // In this case suppress the timezone entirely.
        } else {
            out.push(b' ');
            append(&mut out, zone.as_slice());
        }
    }
    Some(out)
}

/// Appends `N UNIT` and an `s` unless `n` is 1, where `unit` is one of
/// year, month, week and day by its first letter.
fn push_count(out: &mut Vec<u8>, n: u64, unit: u8) {
    push_u64(out, n, 0);
    out.push(b' ');
    if unit == b'y' {
        out.push(b'y');
        out.push(b'e');
        out.push(b'a');
        out.push(b'r');
    } else if unit == b'm' {
        out.push(b'm');
        out.push(b'o');
        out.push(b'n');
        out.push(b't');
        out.push(b'h');
    } else if unit == b'w' {
        out.push(b'w');
        out.push(b'e');
        out.push(b'e');
        out.push(b'k');
    } else {
        out.push(b'd');
        out.push(b'a');
        out.push(b'y');
    }
    if n != 1 {
        out.push(b's');
    }
}

fn push_min(out: &mut Vec<u8>) {
    out.push(b'm');
    out.push(b'i');
    out.push(b'n');
}

/// `format_timestamp_relative_full()` at the time `now` of its clock.
/// The text is far shorter than `FORMAT_TIMESTAMP_RELATIVE_MAX`, the
/// buffer every caller passes, so no length is taken.
// port: src/basic/time-util.c format_timestamp_relative_full partial
pub fn format_timestamp_relative(t: u64, now: u64, implicit_left: bool) -> (r: Option<Vec<u8>>) {
    if t == 0 || t == USEC_INFINITY {
        return None;
    }
    let mut out: Vec<u8> = Vec::new();
    let ago = now > t;
    let d = if ago {
        now - t
    } else {
        t - now
    };
    if d >= USEC_PER_YEAR {
        push_count(&mut out, d / USEC_PER_YEAR, b'y');
        out.push(b' ');
        push_count(&mut out, (d % USEC_PER_YEAR) / USEC_PER_MONTH, b'm');
    } else if d >= USEC_PER_MONTH {
        push_count(&mut out, d / USEC_PER_MONTH, b'm');
        out.push(b' ');
        push_count(&mut out, (d % USEC_PER_MONTH) / USEC_PER_DAY, b'd');
    } else if d >= USEC_PER_WEEK {
        push_count(&mut out, d / USEC_PER_WEEK, b'w');
        out.push(b' ');
        push_count(&mut out, (d % USEC_PER_WEEK) / USEC_PER_DAY, b'd');
    } else if d >= 2 * USEC_PER_DAY {
        push_u64(&mut out, d / USEC_PER_DAY, 0);
        out.push(b' ');
        out.push(b'd');
        out.push(b'a');
        out.push(b'y');
        out.push(b's');
    } else if d >= 25 * USEC_PER_HOUR {
        out.push(b'1');
        out.push(b' ');
        out.push(b'd');
        out.push(b'a');
        out.push(b'y');
        out.push(b' ');
        push_u64(&mut out, (d - USEC_PER_DAY) / USEC_PER_HOUR, 0);
        out.push(b'h');
    } else if d >= 6 * USEC_PER_HOUR {
        push_u64(&mut out, d / USEC_PER_HOUR, 0);
        out.push(b'h');
    } else if d >= USEC_PER_HOUR {
        push_u64(&mut out, d / USEC_PER_HOUR, 0);
        out.push(b'h');
        out.push(b' ');
        push_u64(&mut out, (d % USEC_PER_HOUR) / USEC_PER_MINUTE, 0);
        push_min(&mut out);
    } else if d >= 5 * USEC_PER_MINUTE {
        push_u64(&mut out, d / USEC_PER_MINUTE, 0);
        push_min(&mut out);
    } else if d >= USEC_PER_MINUTE {
        push_u64(&mut out, d / USEC_PER_MINUTE, 0);
        push_min(&mut out);
        out.push(b' ');
        push_u64(&mut out, (d % USEC_PER_MINUTE) / USEC_PER_SEC, 0);
        out.push(b's');
    } else if d >= USEC_PER_SEC {
        push_u64(&mut out, d / USEC_PER_SEC, 0);
        out.push(b's');
    } else if d >= USEC_PER_MSEC {
        push_u64(&mut out, d / USEC_PER_MSEC, 0);
        out.push(b'm');
        out.push(b's');
    } else if d > 0 {
        push_u64(&mut out, d, 0);
        out.push(b'u');
        out.push(b's');
    } else {
        out.push(b'n');
        out.push(b'o');
        out.push(b'w');
        return Some(out);
    }
    if ago {
        out.push(b' ');
        out.push(b'a');
        out.push(b'g');
        out.push(b'o');
    } else if !implicit_left {
        out.push(b' ');
        out.push(b'l');
        out.push(b'e');
        out.push(b'f');
        out.push(b't');
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// strptime(), as far as upstream uses it.
// ---------------------------------------------------------------------------
/// glibc's `get_number()`: white space, then up to `n` digits of a number
/// between `from` and `to`.
fn get_number(s: &[u8], p: usize, from: i32, to: i32, n: usize) -> (r: Option<(i32, usize)>)
    requires
        p <= s.len(),
        0 <= from <= to <= 9999,
        1 <= n <= 4,
    ensures
        r matches Some((v, e)) ==> from <= v <= to && p < e <= s.len(),
{
    let mut i = p;
    while i < s.len() && c_isspace(s[i])
        invariant
            p <= i <= s.len(),
        decreases s.len() - i,
    {
        i += 1;
    }
    if i >= s.len() || !is_digit(s[i]) {
        return None;
    }
    let mut val: i32 = 0;
    let mut left = n;
    loop
        invariant_except_break
            p <= i < s.len(),
            b'0' <= s[i as int] <= b'9',
            val * 10 <= 9999,
            1 <= left <= 4,
        invariant
            0 <= val,
            to <= 9999,
        ensures
            p < i <= s.len(),
        decreases left,
    {
        val = val * 10 + (s[i] - b'0') as i32;
        i += 1;
        left -= 1;
        if !(left > 0 && val * 10 <= to && i < s.len() && is_digit(s[i])) {
            break;
        }
    }
    if val < from || val > to {
        None
    } else {
        Some((val, i))
    }
}

/// The English names of the months, one after the other, and where each
/// starts. The first three letters of each are its short name.
fn month_names() -> (r: ([u8; 74], [usize; 13]))
    ensures
        forall|i: int| 0 <= i < 12 ==> r.1[i] + 3 <= #[trigger] r.1[i + 1] <= 74,
{
    (
        [
            b'J', b'a', b'n', b'u', b'a', b'r', b'y',
            b'F', b'e', b'b', b'r', b'u', b'a', b'r', b'y',
            b'M', b'a', b'r', b'c', b'h',
            b'A', b'p', b'r', b'i', b'l',
            b'M', b'a', b'y',
            b'J', b'u', b'n', b'e',
            b'J', b'u', b'l', b'y',
            b'A', b'u', b'g', b'u', b's', b't',
            b'S', b'e', b'p', b't', b'e', b'm', b'b', b'e', b'r',
            b'O', b'c', b't', b'o', b'b', b'e', b'r',
            b'N', b'o', b'v', b'e', b'm', b'b', b'e', b'r',
            b'D', b'e', b'c', b'e', b'm', b'b', b'e', b'r',
        ],
        [0, 7, 15, 20, 25, 28, 32, 36, 42, 51, 58, 66, 74],
    )
}

/// `%b`: the month named at `p`, by its full name or else by its short
/// one, and where the name ends.
fn match_month(s: &[u8], p: usize) -> (r: Option<(i32, usize)>)
    requires
        p <= s.len(),
    ensures
        r matches Some((m, e)) ==> 0 <= m <= 11 && p <= e <= s.len(),
{
    let (names, starts) = month_names();
    let mut m: usize = 0;
    while m < 12
        invariant
            m <= 12,
            p <= s.len(),
            forall|i: int| 0 <= i < 12 ==> starts[i] + 3 <= #[trigger] starts[i + 1] <= 74,
        decreases 12 - m,
    {
        assert(starts[m as int] + 3 <= starts[m as int + 1] <= 74);
        let from = starts[m];
        let to = starts[m + 1];
        if prefix_nocase(s, p, names.as_slice(), from, to) {
            return Some((m as i32, p + (to - from)));
        }
        if prefix_nocase(s, p, names.as_slice(), from, from + 3) {
            return Some((m as i32, p + 3));
        }
        m += 1;
    }
    None
}

/// White space in a format: any white space, or none.
fn skip_ws(s: &[u8], p: usize) -> (r: usize)
    requires
        p <= s.len(),
    ensures
        p <= r <= s.len(),
{
    let mut i = p;
    while i < s.len() && c_isspace(s[i])
        invariant
            p <= i <= s.len(),
        decreases s.len() - i,
    {
        i += 1;
    }
    i
}

/// `a / b` as C divides: towards zero.
fn cdiv(a: i64, b: i64) -> (r: i64)
    requires
        b > 0,
        a > i64::MIN,
    ensures
        a >= 0 ==> r == a as int / b as int && 0 <= r <= a,
        a < 0 ==> r == -((-(a as int)) / b as int) && a <= r <= 0,
{
    if a >= 0 {
        let r = a / b;
        assert(0 <= a / b <= a) by (nonlinear_arith)
            requires
                a >= 0,
                b > 0,
        ;
        r
    } else {
        let n = -a;
        assert(0 <= n / b <= n) by (nonlinear_arith)
            requires
                n >= 0,
                b > 0,
        ;
        -(n / b)
    }
}

/// glibc's `day_of_the_week()` of `time/strptime_l.c`: the day of the
/// week of the day that lies `mday - 1` days after the first of the
/// month, 0 for Sunday. It divides as C does, towards zero, which makes
/// January and February of the year 0 one day late. -1 for a month that
/// is none, which `strptime()` does not produce.
fn weekday_of(year: i32, mon: i32, mday: i32) -> (r: i32)
    ensures
        -1 <= r <= 6,
{
    if mon < 0 || mon > 11 {
        return -1;
    }
    // __mon_yday[0]
    let mon_yday: [i64; 12] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334];
    let corr_year: i64 = 1900 + year as i64 - if mon < 2 {
        1i64
    } else {
        0i64
    };
    let q = cdiv(corr_year, 4);
    let c = cdiv(q, 25);
    // (corr_year / 4) % 25 < 0
    let neg: i64 = if q < 0 && (-q) % 25 != 0 {
        1
    } else {
        0
    };
    let wday: i64 = -473 + 365 * (year as i64 - 70) + q - c + neg + cdiv(c, 4) + mon_yday[mon as usize] + mday as i64
        - 1;
    // ((wday % 7) + 7) % 7; 7e12 is a multiple of 7 above anything
    // wday can fall below zero by.
    ((wday + 7_000_000_000_000) % 7) as i32
}

/// One literal byte of a format.
fn literal(s: &[u8], p: usize, c: u8) -> (r: Option<usize>)
    requires
        p <= s.len(),
    ensures
        r matches Some(e) ==> p < e <= s.len(),
{
    if p < s.len() && s[p] == c {
        Some(p + 1)
    } else {
        None
    }
}

/// `strptime()` at `p` with one of upstream's formats, put together from
/// its date (0 for none, 1 for `%y-%m-%d`, 2 for `%Y-%m-%d`, 3 for
/// `%b %d`), what stands between date and time (a `T`, or else white
/// space) and its time (0 for none, 1 for `%H:%M`, 2 for `%H:%M:%S`).
/// The fields read replace those of `tm`, and a date sets the day of the
/// week. Returns where the format ends in `s`.
fn try_format(s: &[u8], p: usize, tm: Tm, date: u8, sep_t: bool, time: u8) -> (r: Option<(Tm, usize)>)
    requires
        p <= s.len(),
    ensures
        r matches Some((_, e)) ==> p <= e <= s.len(),
{
    let mut t = tm;
    let mut i = p;
    if date == 1 || date == 2 {
        if date == 1 {
            match get_number(s, i, 0, 99, 2) {
                Some((y, e)) => {
                    t.year = if y >= 69 {
                        y
                    } else {
                        y + 100
                    };
                    i = e;
                },
                None => return None,
            }
        } else {
            match get_number(s, i, 0, 9999, 4) {
                Some((y, e)) => {
                    t.year = y - 1900;
                    i = e;
                },
                None => return None,
            }
        }
        match literal(s, i, b'-') {
            Some(e) => i = e,
            None => return None,
        }
        match get_number(s, i, 1, 12, 2) {
            Some((m, e)) => {
                t.mon = m - 1;
                i = e;
            },
            None => return None,
        }
        match literal(s, i, b'-') {
            Some(e) => i = e,
            None => return None,
        }
        match get_number(s, i, 1, 31, 2) {
            Some((d, e)) => {
                t.mday = d;
                i = e;
            },
            None => return None,
        }
    } else if date == 3 {
        match match_month(s, i) {
            Some((m, e)) => {
                t.mon = m;
                i = e;
            },
            None => return None,
        }
        i = skip_ws(s, i);
        match get_number(s, i, 1, 31, 2) {
            Some((d, e)) => {
                t.mday = d;
                i = e;
            },
            None => return None,
        }
    }
    if date != 0 && time != 0 {
        if sep_t {
            match literal(s, i, b'T') {
                Some(e) => i = e,
                None => return None,
            }
        } else {
            i = skip_ws(s, i);
        }
    }
    if time != 0 {
        match get_number(s, i, 0, 23, 2) {
            Some((h, e)) => {
                t.hour = h;
                i = e;
            },
            None => return None,
        }
        match literal(s, i, b':') {
            Some(e) => i = e,
            None => return None,
        }
        match get_number(s, i, 0, 59, 2) {
            Some((m, e)) => {
                t.min = m;
                i = e;
            },
            None => return None,
        }
        if time == 2 {
            match literal(s, i, b':') {
                Some(e) => i = e,
                None => return None,
            }
            match get_number(s, i, 0, 61, 2) {
                Some((x, e)) => {
                    t.sec = x;
                    i = e;
                },
                None => return None,
            }
        }
    }
    if date != 0 {
        t.wday = weekday_of(t.year, t.mon, t.mday);
    }
    Some((t, i))
}

/// `parse_gmtoff()` of the text from `p` on, as glibc's `strptime()`
/// reads `%z`: `Z`, or a sign and `hh`, `hhmm` or `hh:mm`, after any
/// white space. The offset in seconds.
// port: src/basic/time-util.c parse_gmtoff tested=time_differential
pub fn parse_gmtoff(s: &[u8], p: usize) -> (r: Option<i64>)
    requires
        p <= s.len(),
    ensures
        r matches Some(v) ==> -360000 <= v <= 360000,
{
    let mut i = skip_ws(s, p);
    if i >= s.len() {
        return None;
    }
    if s[i] == b'Z' {
        return if i + 1 == s.len() {
            Some(0)
        } else {
            None
        };
    }
    if s[i] != b'+' && s[i] != b'-' {
        return None;
    }
    let neg = s[i] == b'-';
    i += 1;
    let mut n: usize = 0;
    let mut val: i64 = 0;
    while n < 4 && i < s.len() && is_digit(s[i])
        invariant
            i <= s.len(),
            n <= 4,
            0 <= val,
            n == 0 ==> val == 0,
            n == 1 ==> val <= 9,
            n == 2 ==> val <= 99,
            n == 3 ==> val <= 999,
            n == 4 ==> val <= 9999,
        decreases s.len() - i,
    {
        val = val * 10 + (s[i] - b'0') as i64;
        i += 1;
        n += 1;
        if n == 2 && i < s.len() && s[i] == b':' && i + 1 < s.len() && is_digit(s[i + 1]) {
            i += 1;
        }
    }
    if n == 2 {
        val *= 100;
    } else if n != 4 {
        // Only two or four digits recognized.
        return None;
    } else if val % 100 >= 60 {
        // Minutes valid range is 0 through 59.
        return None;
    }
    if i != s.len() {
        return None;
    }
    let off = (val / 100) * 3600 + (val % 100) * 60;
    Some(
        if neg {
            -off
        } else {
            off
        },
    )
}

// ---------------------------------------------------------------------------
// Timestamps from text.
// ---------------------------------------------------------------------------
/// The end of `parse_timestamp_impl()`, from its label `finish` on.
fn finish(usec: u64, plus: u64, minus: u64) -> (r: Result<u64, i32>) {
    let usec = usec_add(usec, plus);
    if usec < minus {
        return Err(EINVAL);
    }
    // usec_sub_unsigned(): infinity stays
    let usec = if usec == USEC_INFINITY {
        usec
    } else {
        usec - minus
    };
    if usec > USEC_TIMESTAMP_FORMATTABLE_MAX {
        return Err(EINVAL);
    }
    Ok(usec)
}

/// What `parse_timestamp_impl()` has when it reaches `mktime()` or
/// `timegm()`, or the error it returns before.
pub enum Late {
    Fail(i32),
    /// The fields, the microseconds to add to their time, then `plus` and
    /// `minus`.
    Go(Tm, u32, u64, u64),
}

/// `parse_timestamp_impl()` from its label `from_tm` to the call of
/// `mktime_or_timegm_usec()`.
fn from_tm(tm: Tm, weekday: i32, fractional: u32, gmtoff: i64) -> (r: Late)
    requires
        -360000 <= gmtoff <= 360000,
{
    let mut tm = tm;
    let mut plus: u64 = 0;
    let mut minus: u64 = 0;
    if weekday >= 0 && tm.wday != weekday {
        return Late::Fail(EINVAL);
    }
    if gmtoff < 0 {
        plus = (-gmtoff) as u64 * USEC_PER_SEC;
        // If gmtoff is negative, the string may be too old to be parsed
        // as UTC. E.g. 1969-12-31 23:00:00 -06 == 1970-01-01 05:00:00 UTC.
        // So, let's shift the date with one day, then subtract the shift
        // later.
        if tm.year == 69 && tm.mon == 11 && tm.mday == 31 {
            // Thu 1970-01-01-00:00:00
            tm.year = 70;
            tm.mon = 0;
            tm.mday = 1;
            tm.wday = 4;
            minus = USEC_PER_DAY;
        }
    } else {
        minus = gmtoff as u64 * USEC_PER_SEC;
    }
    Late::Go(tm, fractional, plus, minus)
}

/// The end of `parse_timestamp_impl()`, from the call of
/// `mktime_or_timegm_usec()` on.
pub fn parse_timestamp_finish<C: CTime>(tm: &Tm, fractional: u32, plus: u64, minus: u64, utc: bool, z: &mut C) -> (r: Result<
    u64,
    i32,
>) {
    let usec = match mktime_or_timegm_usec(tm, utc, z).1 {
        Ok(u) => u,
        Err(e) => return Err(e),
    };
    finish(usec_add(usec, fractional as u64), plus, minus)
}

/// The eleven formats `parse_timestamp_impl()` tries, in its order, as
/// [`try_format`] takes them.
fn format_at(k: usize) -> (r: (u8, bool, u8))
    requires
        k < 11,
{
    let date: [u8; 11] = [1, 2, 2, 3, 1, 2, 2, 1, 2, 0, 0];
    let sep_t: [bool; 11] = [false, false, true, false, false, false, true, false, false, false, false];
    let time: [u8; 11] = [2, 2, 2, 2, 1, 1, 1, 0, 0, 2, 1];
    (date[k], sep_t[k], time[k])
}

/// Whether `s` is `lit`.
fn is(s: &[u8], lit: &[u8]) -> bool {
    bytes_eq(s, lit)
}

/// The day of the week `s` starts with, by its full or its short name
/// and with a space after it, and where the rest starts.
fn weekday_prefix(s: &[u8]) -> (r: Option<(i32, usize)>)
    ensures
        r matches Some((w, p)) ==> 0 <= w <= 6 && p <= s.len(),
{
    let names: [u8; 50] = [
        b'M', b'o', b'n', b'd', b'a', b'y',
        b'T', b'u', b'e', b's', b'd', b'a', b'y',
        b'W', b'e', b'd', b'n', b'e', b's', b'd', b'a', b'y',
        b'T', b'h', b'u', b'r', b's', b'd', b'a', b'y',
        b'F', b'r', b'i', b'd', b'a', b'y',
        b'S', b'a', b't', b'u', b'r', b'd', b'a', b'y',
        b'S', b'u', b'n', b'd', b'a', b'y',
    ];
    let starts: [usize; 8] = [0, 6, 13, 22, 30, 36, 44, 50];
    let mut d: usize = 0;
    while d < 7
        invariant
            d <= 7,
            starts[0] == 0 && starts[1] == 6 && starts[2] == 13 && starts[3] == 22,
            starts[4] == 30 && starts[5] == 36 && starts[6] == 44 && starts[7] == 50,
        decreases 7 - d,
    {
        let from = starts[d];
        let to = starts[d + 1];
        // tm_wday: Sunday is 0.
        let nr: i32 = if d == 6 {
            0
        } else {
            d as i32 + 1
        };
        if prefix_nocase(s, 0, names.as_slice(), from, to) && at(s, to - from) == b' ' {
            return Some((nr, to - from + 1));
        }
        if prefix_nocase(s, 0, names.as_slice(), from, from + 3) && at(s, 3) == b' ' {
            return Some((nr, 4));
        }
        d += 1;
    }
    None
}

/// How far `parse_timestamp_impl()` gets before it asks for the fields of
/// the current time.
pub enum Early {
    /// It returns this.
    Done(Result<u64, i32>),
    /// It goes on to read fields.
    Fields,
}

/// The start of `parse_timestamp_impl()`, up to the call of
/// `localtime_or_gmtime_usec()`: the forms that are no date. `s` is the
/// text already cut at `max_len`, and `with_tz` says that it was cut.
pub fn parse_timestamp_early(s: &[u8], with_tz: bool, utc: bool, gmtoff: i64, now: u64) -> (r: Early)
    requires
        -360000 <= gmtoff <= 360000,
{
    let n = s.len();
    if with_tz && n == 0 {
        // Can't be the only field
        return Early::Done(Err(EINVAL));
    }
    if utc {
        // glibc accepts gmtoff more than 24 hours, but we refuse it.
        let abs = if gmtoff < 0 {
            -gmtoff
        } else {
            gmtoff
        };
        if abs as u64 * USEC_PER_SEC > USEC_PER_DAY {
            return Early::Done(Err(EINVAL));
        }
    } else {
        if gmtoff != 0 {
            return Early::Done(Err(EINVAL));
        }
    }
    if n > 0 && s[0] == b'@' && !with_tz {
        return Early::Done(parse_sec(slice_subrange(s, 1, n)));
    }
    if !with_tz {
        let now_lit: [u8; 3] = [b'n', b'o', b'w'];
        let ago: [u8; 4] = [b' ', b'a', b'g', b'o'];
        let left: [u8; 5] = [b' ', b'l', b'e', b'f', b't'];
        if is(s, now_lit.as_slice()) {
            return Early::Done(finish(now, 0, 0));
        }
        if n > 0 && s[0] == b'+' {
            return Early::Done(
                match parse_sec(slice_subrange(s, 1, n)) {
                    Ok(plus) => finish(now, plus, 0),
                    Err(e) => Err(e),
                },
            );
        }
        if n > 0 && s[0] == b'-' {
            return Early::Done(
                match parse_sec(slice_subrange(s, 1, n)) {
                    Ok(minus) => finish(now, 0, minus),
                    Err(e) => Err(e),
                },
            );
        }
        if ends_with(s, ago.as_slice()) {
            return Early::Done(
                match parse_sec(slice_subrange(s, 0, n - 4)) {
                    Ok(minus) => finish(now, 0, minus),
                    Err(e) => Err(e),
                },
            );
        }
        if ends_with(s, left.as_slice()) {
            return Early::Done(
                match parse_sec(slice_subrange(s, 0, n - 5)) {
                    Ok(plus) => finish(now, plus, 0),
                    Err(e) => Err(e),
                },
            );
        }
    }
    Early::Fields
}

/// `parse_timestamp_impl()`, at the time `now`, in the time zone of `z`
/// unless `utc` is set. `s` is the text already cut at `max_len`, and
/// `with_tz` says that it was cut.
// port: src/basic/time-util.c parse_timestamp_impl tested=time_differential
pub fn parse_timestamp_impl<C: CTime>(
    s: &[u8],
    with_tz: bool,
    utc: bool,
    isdst: i32,
    gmtoff: i64,
    now: u64,
    z: &mut C,
) -> (r: Result<u64, i32>)
    requires
        -360000 <= gmtoff <= 360000,
{
    match parse_timestamp_early(s, with_tz, utc, gmtoff, now) {
        Early::Done(r) => return r,
        Early::Fields => {},
    }
    let mut tm0 = match localtime_or_gmtime_usec(now, utc, z) {
        Ok(tm) => tm,
        Err(e) => return Err(e),
    };
    tm0.isdst = isdst;
    match parse_timestamp_fields(s, tm0, gmtoff) {
        Late::Fail(e) => Err(e),
        Late::Go(tm, fractional, plus, minus) => parse_timestamp_finish(&tm, fractional, plus, minus, utc, z),
    }
}

/// The middle of `parse_timestamp_impl()`: the date and time `s` holds,
/// read into the fields of the current time, `tm0`.
pub fn parse_timestamp_fields(s: &[u8], tm0: Tm, gmtoff: i64) -> (r: Late)
    requires
        -360000 <= gmtoff <= 360000,
{
    let n = s.len();
    let today: [u8; 5] = [b't', b'o', b'd', b'a', b'y'];
    let yesterday: [u8; 9] = [b'y', b'e', b's', b't', b'e', b'r', b'd', b'a', b'y'];
    let tomorrow: [u8; 8] = [b't', b'o', b'm', b'o', b'r', b'r', b'o', b'w'];
    let day = if is(s, today.as_slice()) {
        Some(0i32)
    } else if is(s, yesterday.as_slice()) {
        Some(-1i32)
    } else if is(s, tomorrow.as_slice()) {
        Some(1i32)
    } else {
        None
    };
    match day {
        Some(shift) => {
            let mut tm = tm0;
            // The day comes from localtime_r() or gmtime_r().
            if tm.mday < 1 || tm.mday > 31 {
                return Late::Fail(EINVAL);
            }
            tm.mday += shift;
            tm.sec = 0;
            tm.min = 0;
            tm.hour = 0;
            return from_tm(tm, -1, 0, gmtoff);
        },
        None => {},
    }
    let (weekday, p) = match weekday_prefix(s) {
        Some((w, p)) => (w, p),
        None => (-1, 0),
    };
    let mut k: usize = 0;
    while k < 11
        invariant
            p <= s.len(),
            n == s.len(),
            -360000 <= gmtoff <= 360000,
        decreases 11 - k,
    {
        let (date, sep_t, time) = format_at(k);
        match try_format(s, p, tm0, date, sep_t, time) {
            Some((tm, e)) => {
                let mut tm = tm;
                if time == 2 && e < n && s[e] == b'.' {
                    // parse_usec
                    return match parse_fractional_part(s, e + 1) {
                        Ok((fractional, end)) => {
                            if end != n {
                                Late::Fail(EINVAL)
                            } else {
                                from_tm(tm, weekday, fractional, gmtoff)
                            }
                        },
                        Err(_) => Late::Fail(EINVAL),
                    };
                } else if e >= n {
                    if time == 1 {
                        tm.sec = 0;
                    } else if time == 0 {
                        tm.sec = 0;
                        tm.min = 0;
                        tm.hour = 0;
                    }
                    return from_tm(tm, weekday, 0, gmtoff);
                }
            },
            None => {},
        }
        k += 1;
    }
    Late::Fail(EINVAL)
}

/// Whether `s` from `p` on is the name `zone` holds.
fn is_zone(s: &[u8], p: usize, zone: &Option<Vec<u8>>) -> bool
    requires
        p <= s.len(),
{
    match zone {
        Some(z) => bytes_eq(slice_subrange(s, p, s.len()), z.as_slice()),
        None => false,
    }
}

/// What [`parse_timestamp_in`] makes of a timestamp.
pub enum Parse {
    Done(Result<u64, i32>),
    /// The text before this index is a time in the zone named after it:
    /// the part of `parse_timestamp()` that changes `TZ`, which is
    /// [`parse_timestamp`]'s.
    Zone(usize),
}

/// `parse_timestamp()` at the time `now`, but for a timestamp that ends
/// in the name of a time zone file. `local` holds the names of the local
/// zone after `tzset()`, `z` is the C library, and `last_word_is_zone` says
/// whether the text after the last space names a time zone file
/// (`timezone_is_valid()`).
// port: src/basic/time-util.c parse_timestamp tested=time_differential
pub fn parse_timestamp_in<C: CTime>(t: &[u8], now: u64, local: &LocalZone, last_word_is_zone: bool, z: &mut C) -> (r: Parse)
    ensures
        r matches Parse::Zone(sp) ==> sp < t.len(),
{
    let n = t.len();
    if n > 2 && t[n - 1] == b'Z' {
        // Try to parse as RFC3339-style welded UTC: "1985-04-12T23:20:50.52Z"
        match parse_timestamp_impl(slice_subrange(t, 0, n - 1), true, true, -1, 0, now, z) {
            Ok(v) => return Parse::Done(Ok(v)),
            Err(_) => {},
        }
    }
    // RFC3339-style welded offset: "1990-12-31T15:59:60-08:00"
    if n > 7 && (t[n - 6] == b'+' || t[n - 6] == b'-') && t[n - 7] != b' ' {
        match parse_gmtoff(t, n - 6) {
            Some(gmtoff) => return Parse::Done(
                parse_timestamp_impl(slice_subrange(t, 0, n - 6), true, true, -1, gmtoff, now, z),
            ),
            None => {},
        }
    }
    let sp = match find_last(t, n, b' ') {
        Some(sp) => sp,
        None => return Parse::Done(parse_timestamp_impl(t, false, false, -1, 0, now, z)),
    };
    let cut = slice_subrange(t, 0, sp);
    let tz = sp + 1;
    // Shortcut, parse the string as UTC.
    let utc_lit: [u8; 3] = [b'U', b'T', b'C'];
    if bytes_eq(slice_subrange(t, tz, n), utc_lit.as_slice()) {
        return Parse::Done(parse_timestamp_impl(cut, true, true, -1, 0, now, z));
    }
    // If the timezone is compatible with RFC-822/ISO 8601 (e.g. +06, or
    // -03:00) then parse the string as UTC and shift the result. Note,
    // this must be earlier than the timezone check with tzname[], as
    // tzname[] may be in the same format.
    match parse_gmtoff(t, tz) {
        Some(gmtoff) => return Parse::Done(parse_timestamp_impl(cut, true, true, -1, gmtoff, now, z)),
        None => {},
    }
    // Check if the last word matches tzname[] of the local timezone.
    if is_zone(t, tz, &local.std) {
        return Parse::Done(parse_timestamp_impl(cut, true, false, 0, 0, now, z));
    }
    if is_zone(t, tz, &local.dst) {
        return Parse::Done(parse_timestamp_impl(cut, true, false, 1, 0, now, z));
    }
    // If the last word is a valid timezone file (e.g. Asia/Tokyo), then
    // save the current timezone, apply the specified timezone, and parse
    // the remaining string as a local time.
    if last_word_is_zone {
        return Parse::Zone(sp);
    }
    // Otherwise, assume that the last word is a part of the time and try
    // to parse the whole string as a local time.
    Parse::Done(parse_timestamp_impl(t, false, false, -1, 0, now, z))
}

} // verus!

/// What [`parse_timestamp`] answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Parsed {
    /// The time in microseconds.
    At(u64),
    /// Upstream's error.
    Err(i32),
    /// The time zone led glibc's code into undefined behaviour
    /// ([`sd_verified::tz::Undefined`]).
    Unsupported,
}

/// `parse_timestamp()` at the time `now`, with `clock` in place of the C
/// library's time zone state. A timestamp that ends in the name of a time
/// zone file is read with `TZ` set to it, and `TZ` is put back afterwards
/// (`SAVE_TIMEZONE`). Upstream does not call `tzset()` after setting
/// it, so the fields of the current time are still those of the zone
/// before, and `mktime()` is the first to read the new one; so it is here.
pub fn parse_timestamp(t: &[u8], now: u64, clock: &mut crate::localtime::Clock) -> Parsed {
    use crate::calendar::timezone_is_valid;

    clock.watch();
    let local = clock.local_zone();
    let is_zone = t.iter().rposition(|&c| c == b' ').and_then(|sp| t.get(sp + 1..)).is_some_and(timezone_is_valid);
    let r = match parse_timestamp_in(t, now, &local, is_zone, clock) {
        Parse::Done(r) => r,
        Parse::Zone(sp) => {
            let cut = t.get(..sp).unwrap_or_default();
            let zone = t.get(sp + 1..).unwrap_or_default();
            let saved = clock.env().map(<[u8]>::to_vec);
            clock.setenv(Some(zone));
            let r = match parse_timestamp_early(cut, true, false, 0, now) {
                Early::Done(r) => r,
                Early::Fields => match localtime_or_gmtime_usec(now, false, clock) {
                    Err(e) => Err(e),
                    Ok(mut tm0) => {
                        tm0.isdst = -1;
                        match parse_timestamp_fields(cut, tm0, 0) {
                            Late::Fail(e) => Err(e),
                            Late::Go(tm, fractional, plus, minus) => {
                                parse_timestamp_finish(&tm, fractional, plus, minus, false, clock)
                            }
                        }
                    }
                },
            };
            let undefined = clock.unsupported().is_some();
            clock.setenv_tzset(saved.as_deref());
            if undefined {
                return Parsed::Unsupported;
            }
            r
        }
    };
    if clock.unsupported().is_some() {
        return Parsed::Unsupported;
    }
    match r {
        Ok(t) => Parsed::At(t),
        Err(e) => Parsed::Err(e),
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    fn span(t: u64, accuracy: u64) -> String {
        String::from_utf8(format_timespan(t, accuracy)).unwrap()
    }

    #[test]
    fn timespans() {
        assert_eq!(span(0, 0), "0");
        assert_eq!(span(u64::MAX, 0), "infinity");
        assert_eq!(span(5_405_500_000, 0), "1h 30min 5.500000s");
        assert_eq!(span(5_405_500_000, 1000), "1h 30min 5.500s");
        assert_eq!(span(1500, 1_000_000), "1ms");
        assert_eq!(span(12, 0), "12us");
    }

    fn parse(t: &str) -> Result<u64, i32> {
        // Fri 2026-12-25 10:00:00 UTC
        let mut clock = crate::localtime::Clock::new(Some(b"UTC"), None);
        match parse_timestamp(t.as_bytes(), 1_798_192_800_000_000, &mut clock) {
            Parsed::At(t) => Ok(t),
            Parsed::Err(e) => Err(e),
            // UTC is supported; no test expects this value.
            Parsed::Unsupported => Err(-1),
        }
    }

    #[test]
    fn timestamps() {
        assert_eq!(parse("2012-09-22 16:34:22.5"), Ok(1_348_331_662_500_000));
        assert_eq!(parse("12-9-2 1:2:3"), Ok(1_346_547_723_000_000));
        assert_eq!(parse("Sat 2012-09-22T16:34Z"), Ok(1_348_331_640_000_000));
        assert_eq!(parse("1969-12-31 23:00:00 -06"), Ok(18_000_000_000));
        assert_eq!(parse("2012-09-22T16:34:22+09:00"), Ok(1_348_299_262_000_000));
        assert_eq!(parse("0100-01-01"), Err(crate::parse::ERANGE));
        assert_eq!(parse("Mon 0100-01-01"), Err(EINVAL));
        assert_eq!(parse("now"), Ok(1_798_192_800_000_000));
        assert_eq!(parse("today"), Ok(1_798_156_800_000_000));
        assert_eq!(parse("Fri 10:00"), Ok(1_798_192_800_000_000));
        assert_eq!(parse("Sat 10:00"), Err(EINVAL));
        assert_eq!(parse("1min ago"), Ok(1_798_192_740_000_000));
    }

    #[test]
    fn styles() {
        let f = |style, l| {
            let mut clock = crate::localtime::Clock::new(Some(b"UTC"), None);
            format_timestamp_style(1_700_000_000_123_456, style, l, &mut clock).map(|v| String::from_utf8(v).unwrap())
        };
        assert_eq!(f(TimestampStyle::Pretty, 39).as_deref(), Some("Tue 2023-11-14 22:13:20 UTC"));
        assert_eq!(f(TimestampStyle::UsUtc, 39).as_deref(), Some("Tue 2023-11-14 22:13:20.123456 UTC"));
        assert_eq!(f(TimestampStyle::Date, 39).as_deref(), Some("Tue 2023-11-14"));
        assert_eq!(f(TimestampStyle::Unix, 39).as_deref(), Some("@1700000000"));
        assert_eq!(f(TimestampStyle::Pretty, 23), None);
    }

    #[test]
    fn relative() {
        let f = |t, now, left| String::from_utf8(format_timestamp_relative(t, now, left).unwrap()).unwrap();
        assert_eq!(f(1_000_000_000, 1_090_500_000, false), "1min 30s ago");
        assert_eq!(f(1_090_500_000, 1_000_000_000, false), "1min 30s left");
        assert_eq!(f(1_090_500_000, 1_000_000_000, true), "1min 30s");
        assert_eq!(f(5, 5, false), "now");
        assert_eq!(f(5, 7, false), "2us ago");
    }
}
