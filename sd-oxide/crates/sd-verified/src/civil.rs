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
//!   stand for (their postconditions).
//!
//! Not proved: that [`timegm`] puts fields out of their ranges where glibc
//! puts them (a month 12 is January of the next year, a day 0 the last day
//! of the month before). The differential test of calendar expressions
//! compares the results with v263, whose `find_next()` relies on it.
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
        },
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
        r matches Some(t) ==> tm_normal(t) && tm_secs_spec(t) == secs,
{
    let r = tm_of_shifted(secs + EPOCH_SHIFT * SECS_PER_DAY, 0);
    proof {
        if let Some(t) = r {
            let z = (secs / 86400) as int;
            assert((secs + 719468 * 86400) / 86400 == z + 719468);
            assert((secs + 719468 * 86400) % 86400 == secs % 86400);
            lemma_civil_days(z);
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

/// `timegm()`: the seconds since 1970-01-01 00:00:00 UTC of the fields,
/// which may lie outside their ranges, and the fields put right, with the
/// day of the week. The seconds may be negative. `None` is glibc's
/// `EOVERFLOW`: the year that results does not fit an `int`.
pub fn timegm(tm: &Tm) -> (r: Option<(i64, Tm)>)
    ensures
        r matches Some((s, t)) ==> {
            &&& tm_normal(t)
            &&& tm_normal(*tm) && 70 <= tm.year <= 1_000_000 ==> s == tm_secs_spec(*tm)
        },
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
    let t = tm_of_shifted(total, 8_000_000_000)?;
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
    }
    Some((secs, t))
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
