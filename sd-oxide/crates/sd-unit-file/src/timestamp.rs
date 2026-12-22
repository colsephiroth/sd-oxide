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
//! - [`parse_timestamp`] is `parse_timestamp()`, with what it reads from
//!   its surroundings passed in: the time, the names of the local time
//!   zone (C's `tzname[]`) and whether the last word names a time zone of
//!   the system (`timezone_is_valid()`).
//!
//! Upstream reads dates with glibc's `strptime()`. The conversions it
//! uses (`%y %Y %m %d %H %M %S %b`, and `%z` in `parse_gmtoff()`) are
//! written out here the way glibc 2.39 reads them in the C locale: a
//! number may have white space in front of it and fewer digits than its field,
//! white space in a format stands for any white space or none, and a month
//! is its English name or the first three letters of it, in any case.
//!
//! What is not ported: local time. Everything here computes in UTC, which
//! is right for a system whose local time zone is UTC. [`parse_timestamp`]
//! returns `Err(ENOTSUP)`, which upstream never returns, for a timestamp
//! that ends in the name of a time zone file, and
//! [`format_timestamp_style`] takes the abbreviation to print for the
//! local zone.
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
    gmtime_usec, parse_fractional_part, prefix_nocase, push_int, push_weekday, timegm_usec, LocalZone,
    USEC_TIMESTAMP_FORMATTABLE_MAX,
};
use crate::parse::{
    parse_sec, EINVAL, USEC_INFINITY, USEC_PER_DAY, USEC_PER_HOUR, USEC_PER_MINUTE, USEC_PER_MONTH, USEC_PER_MSEC,
    USEC_PER_SEC, USEC_PER_WEEK, USEC_PER_YEAR,
};
use sd_verified::bytes::*;
use sd_verified::civil::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What [`parse_timestamp`] returns for a timestamp in a named time zone,
/// which this port does not compute. Upstream never returns it.
pub const ENOTSUP: i32 = 95;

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

/// `printf("%0*llu", width, v)`
fn push_u64(out: &mut Vec<u8>, v: u64, width: usize)
    requires
        width <= 32,
{
    let mut digits: [u8; 20] = [0;20];
    let mut n: usize = 0;
    let mut mag = v;
    let ghost mut bound: int = u64::MAX as int;
    loop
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
        decreases 21 - n,
    {
        if n >= 20 {
            break;
        }
        digits[n] = b'0' + (mag % 10) as u8;
        n += 1;
        mag /= 10;
        proof {
            bound = bound / 10;
        }
        if mag == 0 {
            break;
        }
    }
    let mut len = n;
    while len < width
        invariant
            width <= 32,
        decreases width - len,
    {
        out.push(b'0');
        len += 1;
    }
    while n > 0
        invariant
            n <= 20,
        decreases n,
    {
        n -= 1;
        out.push(digits[n]);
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

/// `format_timespan()` into a buffer of `l` bytes: the text without its
/// NUL.
// port: src/basic/time-util.c format_timespan tested=time_differential
pub fn format_timespan_buf(t: u64, accuracy: u64, l: usize) -> (out: Vec<u8>)
    requires
        l > 0,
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
    // The result of this function can be parsed with parse_sec
    while i < 9
        invariant
            l > 0,
            forall|k: int| 0 <= k < 9 ==> #[trigger] units[k] >= 1,
            forall|k: int| 0 <= k < 9 ==> starts[k] <= #[trigger] starts[k + 1] <= 17,
        decreases 9 - i,
    {
        let unit = units[i];
        assert(units[i as int] >= 1);
        assert(starts[i as int] <= starts[i as int + 1] <= 17);
        if t == 0 {
            break;
        }
        if t < accuracy && something {
            break;
        }
        if t < unit {
            i += 1;
            continue;
        }
        if l <= 1 {
            break;
        }
        let a = t / unit;
        let mut b = t % unit;
        let mut piece: Vec<u8> = Vec::new();
        if out.len() > 0 {
            piece.push(b' ');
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
                decreases cc,
            {
                j += 1;
                cc /= 10;
            }
            let mut cc = accuracy;
            let ghost j0 = j;
            while cc > 1
                invariant
                    j >= j0 - (accuracy - cc),
                    0 <= j0 <= u64::MAX,
                decreases cc,
            {
                b /= 10;
                j -= 1;
                cc /= 10;
            }
            if j > 0 {
                push_u64(&mut piece, a, 0);
                piece.push(b'.');
                push_u64(&mut piece, b, if j <= 32 { j as usize } else { 32 });
                t = 0;
                done = true;
            }
        }
        // No? Then let's show it normally
        if !done {
            push_u64(&mut piece, a, 0);
            t = b;
        }
        append(&mut piece, slice_subrange(suffixes.as_slice(), starts[i], starts[i + 1]));
        // snprintf() writes what fits and returns the length of all of it.
        let n = if piece.len() < l - 1 {
            piece.len()
        } else {
            l - 1
        };
        append(&mut out, slice_subrange(piece.as_slice(), 0, n));
        l -= n;
        something = true;
        i += 1;
    }
    out
}

/// `format_timespan()` into `FORMAT_TIMESPAN_MAX` bytes, as the
/// `FORMAT_TIMESPAN()` macro calls it.
pub fn format_timespan(t: u64, accuracy: u64) -> Vec<u8> {
    format_timespan_buf(t, accuracy, FORMAT_TIMESPAN_MAX)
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

/// `format_timestamp_style()` into a buffer of `l` bytes, on a system
/// whose local time is UTC. `zone` is what the C library calls that zone
/// (`tm_zone`): `UTC` when `TZ` is `UTC`. `None` is upstream's `NULL`:
/// the timestamp is not set or the text does not fit.
// port: src/basic/time-util.c format_timestamp_style partial
pub fn format_timestamp_style(t: u64, style: TimestampStyle, l: usize, zone: &[u8]) -> (r: Option<Vec<u8>>) {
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
    let tm = match gmtime_usec(t) {
        Ok(tm) => tm,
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
            append(&mut out, zone);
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

/// What glibc's `day_of_the_week()` makes of a date: the day of the week
/// of the day that lies `mday - 1` days after the first of the month.
fn weekday_of(year: i32, mon: i32, mday: i32) -> (r: i32)
    ensures
        -1 <= r <= 6,
{
    let tm = Tm { year, mon, mday, hour: 0, min: 0, sec: 0, wday: 0 };
    match timegm(&tm) {
        Some((_, t)) => t.wday,
        None => -1,
    }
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

/// `parse_timestamp_impl()` from its label `from_tm` on.
fn from_tm(tm: Tm, weekday: i32, fractional: u32, gmtoff: i64) -> (r: Result<u64, i32>)
    requires
        -360000 <= gmtoff <= 360000,
{
    let mut tm = tm;
    let mut plus: u64 = 0;
    let mut minus: u64 = 0;
    if weekday >= 0 && tm.wday != weekday {
        return Err(EINVAL);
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
    let usec = match timegm_usec(&tm).1 {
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

/// `parse_timestamp_impl()` on a system whose local time is UTC, at the
/// time `now`. `s` is the text already cut at `max_len`, and `with_tz`
/// says that it was cut.
// port: src/basic/time-util.c parse_timestamp_impl partial
fn parse_timestamp_impl(s: &[u8], with_tz: bool, utc: bool, gmtoff: i64, now: u64) -> (r: Result<u64, i32>)
    requires
        -360000 <= gmtoff <= 360000,
{
    let n = s.len();
    if with_tz && n == 0 {
        // Can't be the only field
        return Err(EINVAL);
    }
    if utc {
        // glibc accepts gmtoff more than 24 hours, but we refuse it.
        let abs = if gmtoff < 0 {
            -gmtoff
        } else {
            gmtoff
        };
        if abs as u64 * USEC_PER_SEC > USEC_PER_DAY {
            return Err(EINVAL);
        }
    } else {
        if gmtoff != 0 {
            return Err(EINVAL);
        }
    }
    if n > 0 && s[0] == b'@' && !with_tz {
        return parse_sec(slice_subrange(s, 1, n));
    }
    if !with_tz {
        let now_lit: [u8; 3] = [b'n', b'o', b'w'];
        let ago: [u8; 4] = [b' ', b'a', b'g', b'o'];
        let left: [u8; 5] = [b' ', b'l', b'e', b'f', b't'];
        if is(s, now_lit.as_slice()) {
            return finish(now, 0, 0);
        }
        if n > 0 && s[0] == b'+' {
            return match parse_sec(slice_subrange(s, 1, n)) {
                Ok(plus) => finish(now, plus, 0),
                Err(e) => Err(e),
            };
        }
        if n > 0 && s[0] == b'-' {
            return match parse_sec(slice_subrange(s, 1, n)) {
                Ok(minus) => finish(now, 0, minus),
                Err(e) => Err(e),
            };
        }
        if ends_with(s, ago.as_slice()) {
            return match parse_sec(slice_subrange(s, 0, n - 4)) {
                Ok(minus) => finish(now, 0, minus),
                Err(e) => Err(e),
            };
        }
        if ends_with(s, left.as_slice()) {
            return match parse_sec(slice_subrange(s, 0, n - 5)) {
                Ok(plus) => finish(now, plus, 0),
                Err(e) => Err(e),
            };
        }
    }
    let tm0 = match gmtime_usec(now) {
        Ok(tm) => tm,
        Err(e) => return Err(e),
    };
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
                                Err(EINVAL)
                            } else {
                                from_tm(tm, weekday, fractional, gmtoff)
                            }
                        },
                        Err(_) => Err(EINVAL),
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
    Err(EINVAL)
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

/// `parse_timestamp()` at the time `now`, on a system whose local time is
/// UTC. `local` holds the names of that zone, and `last_word_is_zone`
/// says whether the text after the last space names a time zone file
/// (`timezone_is_valid()`); for such a timestamp the result is
/// `Err(ENOTSUP)` unless an earlier rule reads the word.
// port: src/basic/time-util.c parse_timestamp partial
pub fn parse_timestamp(t: &[u8], now: u64, local: &LocalZone, last_word_is_zone: bool) -> (r: Result<u64, i32>) {
    let n = t.len();
    if n > 2 && t[n - 1] == b'Z' {
        // Try to parse as RFC3339-style welded UTC: "1985-04-12T23:20:50.52Z"
        match parse_timestamp_impl(slice_subrange(t, 0, n - 1), true, true, 0, now) {
            Ok(v) => return Ok(v),
            Err(_) => {},
        }
    }
    // RFC3339-style welded offset: "1990-12-31T15:59:60-08:00"
    if n > 7 && (t[n - 6] == b'+' || t[n - 6] == b'-') && t[n - 7] != b' ' {
        match parse_gmtoff(t, n - 6) {
            Some(gmtoff) => return parse_timestamp_impl(slice_subrange(t, 0, n - 6), true, true, gmtoff, now),
            None => {},
        }
    }
    let sp = match find_last(t, n, b' ') {
        Some(sp) => sp,
        None => return parse_timestamp_impl(t, false, false, 0, now),
    };
    let cut = slice_subrange(t, 0, sp);
    let tz = sp + 1;
    // Shortcut, parse the string as UTC.
    let utc_lit: [u8; 3] = [b'U', b'T', b'C'];
    if bytes_eq(slice_subrange(t, tz, n), utc_lit.as_slice()) {
        return parse_timestamp_impl(cut, true, true, 0, now);
    }
    // If the timezone is compatible with RFC-822/ISO 8601 (e.g. +06, or
    // -03:00) then parse the string as UTC and shift the result.
    match parse_gmtoff(t, tz) {
        Some(gmtoff) => return parse_timestamp_impl(cut, true, true, gmtoff, now),
        None => {},
    }
    // Check if the last word matches tzname[] of the local timezone.
    if is_zone(t, tz, &local.std) || is_zone(t, tz, &local.dst) {
        return parse_timestamp_impl(cut, true, false, 0, now);
    }
    // If the last word is a valid timezone file (e.g. Asia/Tokyo), then
    // upstream parses the remaining string as a local time of that zone.
    if last_word_is_zone {
        return Err(ENOTSUP);
    }
    // Otherwise, assume that the last word is a part of the time and try
    // to parse the whole string as a local time.
    parse_timestamp_impl(t, false, false, 0, now)
}

} // verus!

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
        parse_timestamp(t.as_bytes(), 1_798_192_800_000_000, &LocalZone::utc(), false)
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
            format_timestamp_style(1_700_000_000_123_456, style, l, b"UTC").map(|v| String::from_utf8(v).unwrap())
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
