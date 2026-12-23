// SPDX-License-Identifier: LGPL-2.1-or-later
//! Broken-down time in UTC: what glibc's `timegm()` and `gmtime_r()` do
//! with a `struct tm`, for the callers in `src/basic/time-util.c`
//! (`mktime_or_timegm_usec()` and `localtime_or_gmtime_usec()` with
//! `utc` set) and through them `src/shared/calendarspec.c`.
//!
//! The calendar is the proleptic Gregorian one. Days are counted with the
//! two closed formulas known as `days_from_civil` and `civil_from_days`
//! (a year that starts in March, so the leap day is its last day).
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: no arithmetic overflows, no division by zero;
//! - [`days_from_civil`] and [`civil_from_days`] return exactly
//!   `days_spec()` and `civil_spec()`;
//! - the day count is that of the calendar (`lemma_days_epoch`,
//!   `lemma_days_next`): 1970-01-01 is day 0, and the day after a date is
//!   the next day of the month, or the first of the next month after the
//!   last day of a month, 28, 29, 30 or 31 by the rule of leap years, or
//!   the first of January after the 31st of December;
//! - a day number gives a date that exists, and that date gives the day
//!   number back (`lemma_civil_days`);
//! - [`gmtime`] returns fields within their ranges that stand for the
//!   second it was given, and [`timegm`], where it does not fail, returns
//!   fields within their ranges and, given such fields, the second they
//!   stand for (their postconditions);
//! - [`timegm`] puts fields out of their ranges where glibc puts them: a
//!   month count carries into the year (a month 12 is January of the next
//!   year) and the day counts on from the first of its month (a day 0 is
//!   the last day of the month before), so its seconds are
//!   `timegm_secs_spec()` for any fields with a non-negative month count;
//! - the day of the week [`gmtime`] and [`timegm`] return is the
//!   calendar's: Thursday on 1970-01-01 and one further each day
//!   (`lemma_wday_epoch`, `lemma_wday_step`);
//! - [`timegm`] does not fail on the fields [`gmtime`] returned and gives
//!   them back unchanged, with the same second
//!   (`gmtime_timegm_roundtrip`).
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::manual_range_contains,
    clippy::needless_return,
    clippy::nonminimal_bool
)]

use vstd::prelude::*;

verus! {

/// `struct tm` without the day of the year, the offset and the name of
/// the zone. As in C, `year` counts from 1900, `mon` from 0, and `wday` 0
/// is Sunday. `isdst` is `tm_isdst`: what `mktime()` is asked for
/// (negative: either) and what the time turned out to be; the functions
/// of this module, which are UTC's, return it as 0 and do not read it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Tm {
    pub year: i32,
    pub mon: i32,
    pub mday: i32,
    pub hour: i32,
    pub min: i32,
    pub sec: i32,
    pub wday: i32,
    pub isdst: i32,
}

/// The days between 0000-03-01 and 1970-01-01.
pub const EPOCH_SHIFT: u64 = 719468;

/// The days of 400 years.
pub const DAYS_PER_ERA: u64 = 146097;

pub const SECS_PER_DAY: u64 = 86400;

/// The years [`timegm`] moves a date by so that everything it computes is
/// positive: a multiple of 400, larger than any year an `int` of months
/// and an `int` of years can add up to.
pub const YEAR_SHIFT: u64 = 4_000_000_000;

pub open spec fn leap_spec(y: int) -> bool {
    y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

/// The number of days of month `m` (1 to 12) of year `y`.
pub open spec fn month_days_spec(y: int, m: int) -> int {
    if m == 2 {
        if leap_spec(y) {
            29
        } else {
            28
        }
    } else if m == 4 || m == 6 || m == 9 || m == 11 {
        30
    } else {
        31
    }
}

/// A date of the calendar, from the year 1 on.
pub open spec fn date_spec(y: int, m: int, d: int) -> bool {
    y >= 1 && 1 <= m <= 12 && 1 <= d <= month_days_spec(y, m)
}

/// The days from 1970-01-01 to the day `d` of month `m` of year `y`.
/// `d` may lie outside the month; it counts on.
#[verifier::opaque]
pub open spec fn days_spec(y: int, m: int, d: int) -> int {
    let y2 = if m <= 2 {
        y - 1
    } else {
        y
    };
    let era = y2 / 400;
    let yoe = y2 - era * 400;
    let mp = if m > 2 {
        m - 3
    } else {
        m + 9
    };
    let doy = (153 * mp + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

/// The date of the day `z` days after 1970-01-01: year, month, day.
#[verifier::opaque]
pub open spec fn civil_spec(z: int) -> (int, int, int) {
    let z2 = z + 719468;
    let era = z2 / 146097;
    let doe = z2 - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 {
        mp + 3
    } else {
        mp - 9
    };
    let y = yoe + era * 400;
    (
        if m <= 2 {
            y + 1
        } else {
            y
        },
        m,
        d,
    )
}

pub proof fn lemma_days_epoch()
    ensures
        days_spec(1970, 1, 1) == 0,
{
    reveal(days_spec);
}

/// The day after a date, in the calendar's own terms.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_days_next(y: int, m: int, d: int)
    requires
        date_spec(y, m, d),
    ensures
        d < month_days_spec(y, m) ==> days_spec(y, m, d + 1) == days_spec(y, m, d) + 1,
        d == month_days_spec(y, m) && m < 12 ==> days_spec(y, m + 1, 1) == days_spec(y, m, d) + 1,
        d == month_days_spec(y, m) && m == 12 ==> days_spec(y + 1, 1, 1) == days_spec(y, m, d) + 1,
{
    reveal(days_spec);
    if m == 2 {
        // The one step that depends on the year: from the end of February
        // to the first of March, which starts the next year of the era.
        let y2 = y - 1;
        let era = y2 / 400;
        let yoe = y2 - era * 400;
        assert(0 <= yoe < 400);
        assert(y == era * 400 + yoe + 1);
        if yoe == 399 {
            assert(y % 400 == 0);
            assert(y / 400 == era + 1);
            assert(y % 4 == 0);
        } else {
            let a = yoe + 1;
            assert(y / 400 == era);
            assert(y % 400 == a);
            assert(y % 4 == a % 4);
            assert(y % 100 == a % 100);
            assert(a / 4 == yoe / 4 + if a % 4 == 0 {
                1int
            } else {
                0int
            });
            assert(a / 100 == yoe / 100 + if a % 100 == 0 {
                1int
            } else {
                0int
            });
        }
    }
}

/// A day number gives a date that exists, and the date gives it back.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_civil_days(z: int)
    requires
        z + 719468 >= 146097,
    ensures
        ({
            let (y, m, d) = civil_spec(z);
            date_spec(y, m, d) && days_spec(y, m, d) == z
        }),
{
    reveal(civil_spec);
    reveal(days_spec);
    let z2 = z + 719468;
    let era = z2 / 146097;
    let doe = z2 - era * 146097;
    assert(0 <= doe < 146097);
    assert(era >= 1);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    assert(0 <= yoe <= 399);
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    assert(0 <= doy <= 365);
    let mp = (5 * doy + 2) / 153;
    assert(0 <= mp <= 11);
    let d = doy - (153 * mp + 2) / 5 + 1;
    assert(1 <= d <= 31);
    let m = if mp < 10 {
        mp + 3
    } else {
        mp - 9
    };
    let y0 = yoe + era * 400;
    let y = if m <= 2 {
        y0 + 1
    } else {
        y0
    };
    assert(civil_spec(z) == (y, m, d));
    assert(y0 / 400 == era && y0 - era * 400 == yoe);
    if m == 2 {
        // doy 365 exists only in the year before a leap year.
        assert(leap_spec(y) <==> (yoe + 1) % 4 == 0 && ((yoe + 1) % 100 != 0 || yoe + 1 == 400));
    }
}

/// `days_spec()` for a year from 1 on.
pub fn days_from_civil(y: u64, m: u64, d: u64) -> (r: u64)
    requires
        1 <= y <= 9_000_000_000,
        1 <= m <= 12,
        d <= 4_000_000_000_000,
    ensures
        r == days_spec(y as int, m as int, d as int) + 719468,
        r <= y * 366 + 400 + d,
{
    proof {
        reveal(days_spec);
    }
    let y2 = if m <= 2 {
        y - 1
    } else {
        y
    };
    let era = y2 / 400;
    let yoe = y2 - era * 400;
    let mp = if m > 2 {
        m - 3
    } else {
        m + 9
    };
    let doy1 = (153 * mp + 2) / 5 + d;
    let doe1 = yoe * 365 + yoe / 4 - yoe / 100 + doy1;
    // doe1 is one more than the day of the era; the result is kept
    // shifted by the epoch so that it cannot be negative.
    era * DAYS_PER_ERA + doe1 - 1
}

/// `civil_spec()` for a day number that is already shifted: `z2` counts
/// from 0000-03-01.
pub fn civil_from_days(z2: u64) -> (r: (u64, u64, u64))
    requires
        z2 <= 10_000_000_000_000,
    ensures
        r.0 as int == civil_spec(z2 as int - 719468).0,
        r.1 as int == civil_spec(z2 as int - 719468).1,
        r.2 as int == civil_spec(z2 as int - 719468).2,
        1 <= r.1 <= 12,
        1 <= r.2 <= 31,
        r.0 <= 30_000_000_000,
{
    proof {
        reveal(civil_spec);
    }
    let era = z2 / DAYS_PER_ERA;
    let doe = z2 - era * DAYS_PER_ERA;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 {
        mp + 3
    } else {
        mp - 9
    };
    let y = yoe + era * 400;
    (
        if m <= 2 {
            y + 1
        } else {
            y
        },
        m,
        d,
    )
}

/// Whether the fields are those of a second that exists, as `gmtime_r()`
/// writes them.
pub open spec fn tm_normal(t: Tm) -> bool {
    &&& 0 <= t.mon <= 11
    &&& 1 <= t.mday <= 31
    &&& 0 <= t.hour <= 23
    &&& 0 <= t.min <= 59
    &&& 0 <= t.sec <= 59
    &&& 0 <= t.wday <= 6
}

/// The seconds since 1970-01-01 00:00:00 UTC that fields within their
/// ranges stand for.
pub open spec fn tm_secs_spec(t: Tm) -> int {
    days_spec(t.year + 1900, t.mon + 1, t.mday as int) * 86400 + t.hour * 3600 + t.min * 60 + t.sec
}

/// The seconds since 1970-01-01 00:00:00 UTC of fields that may lie
/// outside their ranges, as glibc's `timegm()` reads them: the months are
/// an absolute count that carries into the year (so a month of 12 is
/// January of the next year), and the day counts on from the first of its
/// month (so a day of 0 is the last day of the month before). Stated for
/// a non-negative month count, where the `/` and `%` are unambiguous.
pub open spec fn timegm_secs_spec(t: Tm) -> int {
    let total_months = (t.year + 1900) * 12 + t.mon;
    let y = total_months / 12;
    let m = total_months % 12 + 1;
    days_spec(y, m, t.mday as int) * 86400 + t.hour * 3600 + t.min * 60 + t.sec
}

/// The absolute month count of `timegm()`'s fields, counting months of
/// 12 from year 0; a month outside 0..11 carries into the year.
pub open spec fn timegm_total_months(t: Tm) -> int {
    (t.year + 1900) * 12 + t.mon
}

/// The epoch day number of the date `timegm()`'s fields name.
pub open spec fn timegm_day_spec(t: Tm) -> int {
    days_spec(timegm_total_months(t) / 12, timegm_total_months(t) % 12 + 1, t.mday as int)
}

/// The seconds of the day of `timegm()`'s fields.
pub open spec fn timegm_hms(t: Tm) -> int {
    t.hour * 3600 + t.min * 60 + t.sec
}

/// Moving a day number by `k` times the days of 400 years moves the date
/// it names on by `k` times 400 years, with the same month and day: a
/// whole era is a whole repetition of the calendar.
pub proof fn lemma_civil_shift(z: int, k: int)
    requires
        z + 719468 >= 0,
        z + 146097 * k + 719468 >= 0,
    ensures
        civil_spec(z + 146097 * k).0 == civil_spec(z).0 + 400 * k,
        civil_spec(z + 146097 * k).1 == civil_spec(z).1,
        civil_spec(z + 146097 * k).2 == civil_spec(z).2,
{
    reveal(civil_spec);
    let z2 = z + 719468;
    let era = z2 / 146097;
    let doe = z2 - era * 146097;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z2, 146097);
    vstd::arithmetic::div_mod::lemma_mod_bound(z2, 146097);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        z2 + 146097 * k,
        146097,
        era + k,
        doe,
    );
}

/// `days_spec()` is linear in the day: the day number of day `d` of a
/// month is `d - 1` days after its first, whether or not `d` lies inside
/// the month.
pub proof fn lemma_days_linear(y: int, m: int, d: int)
    ensures
        days_spec(y, m, d) == days_spec(y, m, 1) + (d - 1),
{
    reveal(days_spec);
}

/// Adding a whole number of weeks does not change the day of the week.
pub proof fn lemma_mod_shift_week(a: int, k: int)
    ensures
        (a + 7 * k) % 7 == a % 7,
{
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k, a, 7);
}

/// The calendar's day of the week, `wday`, for the day that is `z` days
/// after the epoch 1970-01-01. `wday` 0 is Sunday, so Thursday is 4.
pub open spec fn wday_spec(z: int) -> int {
    (z + 4) % 7
}

/// The day of the week `timegm()` returns: that of the epoch day of the
/// date the fields name, with the month count carried into the year.
pub open spec fn timegm_wday_spec(t: Tm) -> int {
    let total_months = (t.year + 1900) * 12 + t.mon;
    wday_spec(days_spec(total_months / 12, total_months % 12 + 1, t.mday as int))
}

/// 1970-01-01, the epoch day, is a Thursday.
pub proof fn lemma_wday_epoch()
    ensures
        wday_spec(0) == 4,
{
}

/// The day of the week advances by one each day and wraps after Saturday.
pub proof fn lemma_wday_step(z: int)
    ensures
        wday_spec(z + 1) == (wday_spec(z) + 1) % 7,
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(z + 4, 1, 7);
}

/// The second `s`, counted from 0000-03-01 of the year that lies
/// `year_shift` years before the one wanted, as fields. `None` where the
/// year does not fit an `int`.
fn tm_of_shifted(s: u64, year_shift: u64) -> (r: Option<Tm>)
    requires
        s <= 800_000_000_000_000_000,
        year_shift <= 9_000_000_000,
    ensures
        r matches Some(t) ==> {
            &&& tm_normal(t)
            &&& t.year + 1900 + year_shift == civil_spec((s / 86400) as int - 719468).0
            &&& t.mon + 1 == civil_spec((s / 86400) as int - 719468).1
            &&& t.mday == civil_spec((s / 86400) as int - 719468).2
            &&& t.hour * 3600 + t.min * 60 + t.sec == s % 86400
            &&& t.hour == (s % 86400) / 3600
            &&& t.min == (s % 86400) % 3600 / 60
            &&& t.sec == (s % 86400) % 60
            &&& t.wday == ((s / 86400) as int + 3) % 7
            &&& t.isdst == 0
        },
        -2147483648 <= civil_spec((s / 86400) as int - 719468).0 - year_shift - 1900 <= 2147483647
            ==> r is Some,
{
    let days = s / SECS_PER_DAY;
    let rem = s - days * SECS_PER_DAY;
    let (y, m, d) = civil_from_days(days);
    // 0000-03-01 is a Wednesday, and 400 years are whole weeks.
    let wday = (days + 3) % 7;
    if y < year_shift + 1900 {
        if year_shift + 1900 - y > 2147483648 {
            return None;
        }
        let year = -((year_shift + 1900 - y) as i64);
        return Some(
            Tm {
                year: year as i32,
                mon: (m - 1) as i32,
                mday: d as i32,
                hour: (rem / 3600) as i32,
                min: (rem % 3600 / 60) as i32,
                sec: (rem % 60) as i32,
                wday: wday as i32,
                isdst: 0,
            },
        );
    }
    let year = y - year_shift - 1900;
    if year > 2147483647 {
        return None;
    }
    Some(
        Tm {
            year: year as i32,
            mon: (m - 1) as i32,
            mday: d as i32,
            hour: (rem / 3600) as i32,
            min: (rem % 3600 / 60) as i32,
            sec: (rem % 60) as i32,
            wday: wday as i32,
            isdst: 0,
        },
    )
}

/// `gmtime_r()` for a time that is not negative. `None` is its failure:
/// the year does not fit an `int`.
pub fn gmtime(secs: u64) -> (r: Option<Tm>)
    requires
        secs <= 100_000_000_000_000_000,
    ensures
        r matches Some(t) ==> {
            &&& tm_normal(t)
            &&& tm_secs_spec(t) == secs
            &&& t.year + 1900 == civil_spec(secs as int / 86400).0
            &&& t.mon + 1 == civil_spec(secs as int / 86400).1
            &&& t.mday == civil_spec(secs as int / 86400).2
            &&& t.hour == (secs as int % 86400) / 3600
            &&& t.min == (secs as int % 86400) % 3600 / 60
            &&& t.sec == (secs as int % 86400) % 60
            &&& t.wday == (secs as int / 86400 + 4) % 7
            &&& t.isdst == 0
        },
{
    let r = tm_of_shifted(secs + EPOCH_SHIFT * SECS_PER_DAY, 0);
    proof {
        if let Some(t) = r {
            let z = (secs / 86400) as int;
            assert((secs + 719468 * 86400) / 86400 == z + 719468);
            assert((secs + 719468 * 86400) % 86400 == secs % 86400);
            lemma_civil_days(z);
            // 719468 days is a whole number of weeks plus one, so the day
            // of the week at the shifted second is one past the epoch's.
            lemma_mod_shift_week(z + 4, 102781);
            assert((z + 719471) % 7 == (z + 4) % 7);
        }
    }
    r
}

/// `__offtime()` without an offset: the fields of the second `secs`,
/// which may be negative. `None` is glibc's `EOVERFLOW`: the year does
/// not fit an `int`.
pub fn offtime(secs: i64) -> (r: Option<Tm>)
    ensures
        r matches Some(t) ==> tm_normal(t),
{
    // 2^31 years are less than 6.8e16 seconds.
    if secs < -70_000_000_000_000_000 || secs > 70_000_000_000_000_000 {
        return None;
    }
    // 10 000 000 eras and the days from 0000-03-01 to 1970-01-01, in
    // seconds.
    let lift: i64 = 126_227_870_162_035_200;
    assert(lift == 10_000_000 * 146097 * 86400 + 719468 * 86400) by (compute);
    tm_of_shifted((secs + lift) as u64, 4_000_000_000)
}

/// The shifted second [`timegm`] hands to [`tm_of_shifted`]: the epoch day
/// of the fields (the month count carried into the year, the day counting
/// on from the first) plus 20 000 000 whole eras, times a day, plus the
/// seconds of the day. Lets the caller reason about the fields of the
/// result, and whether it fails, through `civil_spec` of that epoch day.
proof fn lemma_timegm_total(
    tm: Tm,
    months: int,
    y: int,
    m: int,
    first: int,
    extra: int,
    total: int,
)
    requires
        timegm_total_months(tm) >= 0,
        months == (tm.year + 1900) * 12 + tm.mon + 48_000_000_000,
        y == months / 12,
        m == months % 12 + 1,
        first == days_spec(y, m, 1) + 719468,
        extra == (tm.mday as int - 1) * 86400 + timegm_hms(tm),
        total == first * 86400 + 126_227_808_000_000_000 + extra,
    ensures
        total == 86400 * (timegm_day_spec(tm) + 2_921_940_719_468) + timegm_hms(tm),
{
    let tmo = timegm_total_months(tm);
    let q = tmo / 12;
    let rr = tmo % 12;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(tmo, 12);
    vstd::arithmetic::div_mod::lemma_mod_bound(tmo, 12);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        tmo + 48_000_000_000,
        12,
        q + 4_000_000_000,
        rr,
    );
    lemma_days_shift(q, rr + 1, 1, 10_000_000);
    lemma_days_linear(q, rr + 1, tm.mday as int);
    assert(86400 * 2_921_940_719_468 == 252_455_678_162_035_200) by (compute);
}

/// `timegm()`: the seconds since 1970-01-01 00:00:00 UTC of the fields,
/// which may lie outside their ranges, and the fields put right, with the
/// day of the week. The seconds may be negative. `None` is glibc's
/// `EOVERFLOW`: the year that results does not fit an `int`.
pub fn timegm(tm: &Tm) -> (r: Option<(i64, Tm)>)
    ensures
        r matches Some((s, t)) ==> {
            &&& tm_normal(t)
            &&& tm_normal(*tm) && 70 <= tm.year <= 1_000_000 ==> s == tm_secs_spec(*tm)
            &&& timegm_total_months(*tm) >= 0 ==> s == timegm_secs_spec(*tm)
            &&& timegm_total_months(*tm) >= 0 && 0 <= timegm_hms(*tm) < 86400 ==> t.wday
                == timegm_wday_spec(*tm)
            &&& timegm_total_months(*tm) >= 0 && 0 <= timegm_hms(*tm) < 86400 && timegm_day_spec(*tm)
                >= 0 ==> {
                &&& t.year + 1900 == civil_spec(timegm_day_spec(*tm)).0
                &&& t.mon + 1 == civil_spec(timegm_day_spec(*tm)).1
                &&& t.mday == civil_spec(timegm_day_spec(*tm)).2
                &&& t.hour == timegm_hms(*tm) / 3600
                &&& t.min == timegm_hms(*tm) % 3600 / 60
                &&& t.sec == timegm_hms(*tm) % 60
                &&& t.isdst == 0
            }
        },
        timegm_total_months(*tm) >= 0 && 0 <= timegm_hms(*tm) < 86400 && timegm_day_spec(*tm) >= 0 && -2147483648
            <= civil_spec(timegm_day_spec(*tm)).0 - 1900 <= 2147483647 ==> r is Some,
{
    // Months since the year -YEAR_SHIFT; never negative.
    let months = ((tm.year as i64 + 1900) * 12 + tm.mon as i64 + 48_000_000_000) as u64;
    assert(months <= 76_000_000_000);
    let y = months / 12;
    let m = months % 12 + 1;
    assert(1 <= y <= 6_400_000_000);
    // The first day of that month, shifted by the epoch and YEAR_SHIFT.
    let first = days_from_civil(y, m, 1);
    // Days and seconds on top of it may be negative; one more shift, by a
    // whole number of eras, keeps the sum positive.
    let extra: i64 = (tm.mday as i64 - 1) * 86400 + tm.hour as i64 * 3600 + tm.min as i64 * 60
        + tm.sec as i64;
    assert(-200_000_000_000_000 <= extra <= 200_000_000_000_000);
    // 10 000 000 eras, in seconds.
    let lift: u64 = 126_227_808_000_000_000;
    assert(lift == 10_000_000 * 146097 * 86400) by (compute);
    let total = ((first * SECS_PER_DAY + lift) as i64 + extra) as u64;
    // total counts from 0000-03-01 of the year -(YEAR_SHIFT + 4e9).
    let ghost tmo = timegm_total_months(*tm);
    let ghost hms = timegm_hms(*tm);
    let ghost day = timegm_day_spec(*tm);
    let maybe = tm_of_shifted(total, 8_000_000_000);
    // Where the resulting date fits an `int`, `tm_of_shifted` does not
    // fail: the date is 20 000 000 eras past the epoch day, so one era is
    // a whole repetition of the calendar (`lemma_civil_shift`).
    assert(tmo >= 0 && 0 <= hms < 86400 && day >= 0 && -2147483648 <= civil_spec(day).0 - 1900
        <= 2147483647 ==> maybe is Some) by {
        if tmo >= 0 && 0 <= hms < 86400 && day >= 0 && -2147483648 <= civil_spec(day).0 - 1900
            <= 2147483647 {
            assert(months as int == tmo + 48_000_000_000);
            assert(extra as int == (tm.mday as int - 1) * 86400 + hms);
            assert(total as int == first as int * 86400 + 126_227_808_000_000_000 + extra as int);
            lemma_timegm_total(
                *tm,
                months as int,
                y as int,
                m as int,
                first as int,
                extra as int,
                total as int,
            );
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                total as int,
                86400,
                day + 2_921_940_719_468,
                hms,
            );
            assert((total / 86400) as int - 719468 == day + 146097 * 20_000_000);
            lemma_civil_shift(day, 20_000_000);
            assert(civil_spec((total / 86400) as int - 719468).0 == civil_spec(day).0
                + 8_000_000_000);
        }
    }
    let t = maybe?;
    // 20 000 000 eras and the days from 0000-03-01 to 1970-01-01, in
    // seconds.
    let base: i64 = 252_455_678_162_035_200;
    assert(base == 2 * 126_227_808_000_000_000 + 719468 * 86400) by (compute);
    let secs = total as i64 - base;
    proof {
        if tm_normal(*tm) && 70 <= tm.year <= 1_000_000 {
            assert(months == (tm.year + 1900 + 4_000_000_000) * 12 + tm.mon);
            assert(y == tm.year + 1900 + 4_000_000_000 && m == tm.mon + 1);
            lemma_timegm(tm.year + 1900, m as int, tm.mday as int);
        }
        if tmo >= 0 {
            assert(months as int == tmo + 48_000_000_000);
            assert(extra as int == (tm.mday as int - 1) * 86400 + hms);
            assert(total as int == first as int * 86400 + 126_227_808_000_000_000 + extra as int);
            lemma_timegm_total(
                *tm,
                months as int,
                y as int,
                m as int,
                first as int,
                extra as int,
                total as int,
            );
            assert(86400 * 2_921_940_719_468 == 252_455_678_162_035_200) by (compute);
            // secs is the epoch day times a day plus the seconds of the day.
            assert(secs as int == timegm_secs_spec(*tm));
            if 0 <= hms < 86400 {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                    total as int,
                    86400,
                    day + 2_921_940_719_468,
                    hms,
                );
                assert((total / 86400) as int == day + 2_921_940_719_468);
                // The day of the week: 20 000 000 eras and 719468 days are
                // whole weeks but for that one day.
                lemma_mod_shift_week(day + 4, 417_420_102_781);
                assert(t.wday == timegm_wday_spec(*tm));
                if day >= 0 {
                    assert((total / 86400) as int - 719468 == day + 146097 * 20_000_000);
                    lemma_civil_shift(day, 20_000_000);
                    assert(t.year + 1900 == civil_spec(day).0);
                    assert(t.mon + 1 == civil_spec(day).1);
                    assert(t.mday == civil_spec(day).2);
                }
            }
        }
    }
    Some((secs, t))
}

/// `timegm()` inverts `gmtime()`, on the specifications: given the fields
/// `gmtime()` returns for a non-negative second (a valid civil
/// decomposition of a day from the epoch on), `timegm()`'s own result is
/// that second again, and the date reads back as the same fields. This is
/// the content of the round trip; [`gmtime_timegm_roundtrip`] runs it
/// through the two executable functions, failure and all.
pub proof fn lemma_timegm_inverts_gmtime(t: Tm, secs: int)
    requires
        0 <= secs,
        tm_normal(t),
        tm_secs_spec(t) == secs,
        t.year + 1900 == civil_spec(secs / 86400).0,
        t.mon + 1 == civil_spec(secs / 86400).1,
        t.mday == civil_spec(secs / 86400).2,
    ensures
        timegm_total_months(t) >= 0,
        0 <= timegm_hms(t) < 86400,
        timegm_day_spec(t) == secs / 86400,
        timegm_secs_spec(t) == secs,
        civil_spec(timegm_day_spec(t)).0 == t.year + 1900,
        civil_spec(timegm_day_spec(t)).1 == t.mon + 1,
        civil_spec(timegm_day_spec(t)).2 == t.mday,
{
    let z = secs / 86400;
    // z >= 0 is a date after the epoch, so the day number round-trips and
    // its year is at least 1.
    lemma_civil_days(z);
    let ddt = days_spec(t.year + 1900, t.mon + 1, t.mday as int);
    let hms_t = timegm_hms(t);
    // tm_secs_spec(t) splits as the epoch day times a day plus hms_t.
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(secs, 86400, ddt, hms_t);
    // the month count gives back the year and a month 1..12.
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        timegm_total_months(t),
        12,
        t.year + 1900,
        t.mon as int,
    );
}

/// The round trip: [`timegm`] does not fail on the fields [`gmtime`]
/// returned, and gives them back unchanged, with the same second. This
/// executable harness verifies that claim for every `secs` in `gmtime`'s
/// range; its asserts are the proof, erased from the compiled code (so the
/// result `r` is read only in the erased `proof` block).
#[allow(unused_variables)]
pub fn gmtime_timegm_roundtrip(secs: u64)
    requires
        secs <= 100_000_000_000_000_000,
{
    if let Some(t) = gmtime(secs) {
        let r = timegm(&t);
        proof {
            let z = secs as int / 86400;
            lemma_civil_days(z);
            let ddt = days_spec(t.year + 1900, t.mon + 1, t.mday as int);
            let hms_t = t.hour * 3600 + t.min * 60 + t.sec;
            // secs splits into the epoch day and the seconds of the day.
            assert(secs as int == ddt * 86400 + hms_t);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                secs as int,
                86400,
                ddt,
                hms_t,
            );
            // the month count of t gives back its year and month 1..12
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                timegm_total_months(t),
                12,
                t.year + 1900,
                t.mon as int,
            );
            // so the guard of timegm's postconditions holds for t: it does
            // not fail, and gives the fields and second back unchanged.
            assert(timegm_day_spec(t) == z);
            assert(timegm_total_months(t) >= 0);
            assert(0 <= timegm_hms(t) < 86400);
            assert(timegm_day_spec(t) >= 0);
            assert(-2147483648 <= civil_spec(timegm_day_spec(t)).0 - 1900 <= 2147483647);
            assert(timegm_secs_spec(t) == secs as int);
            // the seconds of the day split into hour, minute and second
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                hms_t,
                3600,
                t.hour as int,
                t.min * 60 + t.sec,
            );
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                t.min * 60 + t.sec,
                60,
                t.min as int,
                t.sec as int,
            );
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                hms_t,
                60,
                t.hour * 60 + t.min,
                t.sec as int,
            );
            assert(r is Some);
            if let Some((s2, t2)) = r {
                assert(s2 == secs as i64);
                assert(t2.year == t.year);
                assert(t2.mon == t.mon);
                assert(t2.mday == t.mday);
                assert(t2.hour == t.hour);
                assert(t2.min == t.min);
                assert(t2.sec == t.sec);
                assert(t2.wday == t.wday);
                assert(t2.isdst == t.isdst);
                assert(t2 == t);
            }
        }
    }
}

/// What [`timegm`] leans on: the month's first day, found 4 000 000 000
/// years later, is 10 000 000 eras later, and the day of the month counts
/// on from it.
proof fn lemma_timegm(yy: int, m: int, d: int)
    ensures
        days_spec(yy + 4_000_000_000, m, 1) == days_spec(yy, m, d) - (d - 1) + 146097 * 10_000_000,
{
    lemma_days_shift(yy, m, 1, 10_000_000);
    reveal(days_spec);
}

/// Moving a date by `k` times 400 years moves its day number by `k`
/// eras.
pub proof fn lemma_days_shift(y: int, m: int, d: int, k: int)
    ensures
        days_spec(y + 400 * k, m, d) == days_spec(y, m, d) + 146097 * k,
{
    reveal(days_spec);
    let y2 = if m <= 2 {
        y - 1
    } else {
        y
    };
    let a = y2 + 400 * k;
    assert(a / 400 == y2 / 400 + k) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y2, 400);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            a,
            400,
            y2 / 400 + k,
            y2 % 400,
        );
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    // Every day from 1970 to 2200: the day number and the fields agree in
    // both directions, months have the lengths of the calendar, and the
    // days of the week follow each other.
    #[test]
    fn every_day() {
        let mut days: u64 = 0;
        let mut wday = 4; // 1970-01-01 is a Thursday
        for year in 1970..2200i32 {
            let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
            let lengths = [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
            for (mon, len) in lengths.iter().enumerate() {
                for mday in 1..=*len {
                    let want = Tm { year: year - 1900, mon: mon as i32, mday, hour: 13, min: 14, sec: 15, wday, isdst: 0 };
                    let secs = days * 86400 + 13 * 3600 + 14 * 60 + 15;
                    assert_eq!(gmtime(secs), Some(want));
                    assert_eq!(timegm(&want), Some((secs as i64, want)));
                    days += 1;
                    wday = (wday + 1) % 7;
                }
            }
        }
    }

    // Fields outside their ranges, as glibc's timegm() puts them right.
    #[test]
    fn out_of_range() {
        let tm = |year, mon, mday, hour, min, sec| Tm { year, mon, mday, hour, min, sec, wday: 0, isdst: 0 };
        let norm = |t: Tm| timegm(&t).map(|(s, n)| (s, n.year, n.mon, n.mday, n.hour, n.min, n.sec, n.wday));
        // 2026-13-01 is 2027-01-01, a Friday.
        assert_eq!(norm(tm(126, 12, 1, 0, 0, 0)), Some((1798761600, 127, 0, 1, 0, 0, 0, 5)));
        // 2026-03-00 is 2026-02-28.
        assert_eq!(norm(tm(126, 2, 0, 0, 0, 0)), Some((1772236800, 126, 1, 28, 0, 0, 0, 6)));
        // 2024-02-30 24:60:60 is 2024-03-02 01:01:00.
        assert_eq!(norm(tm(124, 1, 30, 24, 60, 60)), Some((1709341260, 124, 2, 2, 1, 1, 0, 6)));
        // 1969-12-31 23:59:59 is the second before the epoch.
        assert_eq!(norm(tm(69, 11, 31, 23, 59, 59)), Some((-1, 69, 11, 31, 23, 59, 59, 3)));
        // A month below zero.
        assert_eq!(norm(tm(70, -1, 1, 0, 0, 0)), Some((-2678400, 69, 11, 1, 0, 0, 0, 1)));
    }
}
