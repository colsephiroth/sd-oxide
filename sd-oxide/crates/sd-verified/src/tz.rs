// SPDX-License-Identifier: LGPL-2.1-or-later
// Derived from time/tzfile.c, time/tzset.c and time/offtime.c of the GNU C
// Library:
// Copyright (C) 1991-2024 Free Software Foundation, Inc.
// and from its time/mktime.c:
// Copyright (C) 1993-2024 Free Software Foundation, Inc.
// and time/timegm.c:
// Copyright (C) 1994-2024 Free Software Foundation, Inc.
//! Local time as glibc 2.39 computes it: the reader for time zone files,
//! the rules of a POSIX `TZ` string, `localtime_r()`, `gmtime_r()`,
//! `mktime()` and `timegm()`.
//!
//! systemd calls the C library for these, so what `OnCalendar=` and a
//! timestamp come to in local time is glibc's answer, with its corners:
//! a local time that exists twice or not at all, a zone file that ends
//! and hands over to its `TZ` string, a `TZ` string without rules. This
//! is a port of
//!
//! - `time/tzfile.c`: `__tzfile_read()` ([`tzfile_read`]),
//!   `__tzfile_default()` and `__tzfile_compute()`;
//! - `time/tzset.c`: `__tzset_parse_tz()` ([`tzset_parse_tz`]) with
//!   `parse_tzname()`, `parse_offset()` and `parse_rule()`,
//!   `compute_change()`, `__tz_compute()` and `__tz_convert()`
//!   ([`localtime`], [`gmtime`]);
//! - `time/offtime.c`: `__offtime()`;
//! - `time/mktime.c`: `__mktime_internal()` with `ranged_convert()` and
//!   `ydhms_diff()` ([`mktime`]), and `time/timegm.c` ([`timegm`]).
//!
//! The C library keeps state between calls, and so does [`Tz`]: the zone
//! that `tzset()` loaded, `tzname[]`, which `localtime_r()` changes as it
//! goes, and the offset the last `mktime()` found, from which the next one
//! starts its search. For a local time that exists twice the answer of
//! `mktime()` depends on that offset, so a caller who wants glibc's
//! answers makes glibc's calls in glibc's order.
//!
//! Reading the environment and the files is left to the caller
//! (`sd_unit_file::localtime`), which follows `tzset_internal()`. A
//! verified computation that calls `mktime()` more than once takes the C
//! library as a [`CTime`], since `mktime()` looks at `TZ` and at the file
//! of the local zone each time; [`Tz`] by itself is one whose zone does
//! not change.
//!
//! # What is proved
//!
//! Every function is proved not to panic and to end, for any file and
//! any string. Nothing is proved about the values; they are compared
//! with glibc's (`tests/tz_differential.rs`, `tests/time_differential.rs`
//! and `tests/calendar_differential.rs` of `sd_unit_file`).
//!
//! # Where this is not glibc
//!
//! - Where glibc reads outside an array or overflows an `int`, there is
//!   no behaviour to port. Such a state sets [`Tz::unsupported`], and
//!   [`Undefined`] lists them.
//! - glibc does not read a zone file again whose device, inode and
//!   modification time are those of the file it has; the caller decides
//!   that.
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::assign_op_pattern,
    clippy::ptr_arg,
    clippy::len_zero,
    clippy::manual_clamp,
    clippy::vec_init_then_push,
    clippy::manual_map,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::question_mark
)]

use crate::bytes::to_vec;
use crate::civil::{offtime as civil_offtime, Tm};
use vstd::prelude::*;

verus! {

/// The states in which glibc's behaviour is undefined, so that there is
/// nothing to port.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Undefined {
    /// A zone file without a type, for which glibc reads `types[0]`.
    NoType,
    /// A zone file with an abbreviation that no NUL ends within the memory
    /// glibc fills from the file. The `TZ` string at the end of the file
    /// follows the abbreviations there, so that an abbreviation may run on
    /// into it; it is where there is no such string, in a file of version
    /// 1 or one whose string does not start with a newline, that glibc
    /// reads what it did not write.
    OpenName,
    /// A zone file whose own `TZ` string names daylight saving time
    /// without its rules: glibc loads `posixrules` over the arrays it is
    /// reading.
    NoRules,
    /// A month outside 1 to 12, left in a rule whose parsing failed.
    Month,
    /// A rule asked about a year after 5 879 000: the count of days
    /// overflows an `int`.
    Year,
    /// Fields that the C library does not write. Not reached.
    Fields,
}

/// `struct ttinfo`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TtInfo {
    /// Seconds east of GMT.
    pub offset: i32,
    pub isdst: bool,
    /// Index into `zone_names`.
    pub idx: u8,
    /// Transition times are in standard time.
    pub isstd: bool,
    /// Transition times are in GMT.
    pub isgmt: bool,
}

/// `struct leap`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Leap {
    /// Time the transition takes effect.
    pub transition: i64,
    /// Seconds of correction to apply.
    pub change: i64,
}

/// `tz_rule`'s `type`
pub const J0: u8 = 0;

pub const J1: u8 = 1;

pub const M: u8 = 2;

/// `tz_rule`: one half of a POSIX `TZ` string.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Rule {
    pub name: Vec<u8>,
    pub kind: u8,
    /// Month, week, day.
    pub m: u16,
    pub n: u16,
    pub d: u16,
    /// Time of day.
    pub secs: i32,
    /// Seconds east of GMT.
    pub offset: i32,
    /// When to change to this zone, in the year `computed_for`.
    pub change: i64,
    pub computed_for: i64,
}

/// The state of glibc's time zone code.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Tz {
    /// `__use_tzfile`
    pub use_tzfile: bool,
    pub transitions: Vec<i64>,
    pub type_idxs: Vec<u8>,
    pub types: Vec<TtInfo>,
    /// The abbreviations, and what follows them in glibc's memory: the
    /// `TZ` string of the file and a NUL.
    pub zone_names: Vec<u8>,
    pub leaps: Vec<Leap>,
    pub tzspec: Option<Vec<u8>>,
    pub rule_stdoff: i64,
    /// Not reset by a file that has transitions, as in glibc.
    pub rule_dstoff: i64,
    /// The last `TZ` value was a string that names daylight saving time
    /// without its rules, and `__tzfile_default()` took them from
    /// `posixrules`. glibc forgets such a value and does all of it again at
    /// the next `tzset()`.
    pub default_names: bool,
    /// `tz_rules`
    pub rule0: Rule,
    pub rule1: Rule,
    /// `tzname[]`. Empty also where glibc has a null pointer.
    pub tzname0: Vec<u8>,
    pub tzname1: Vec<u8>,
    /// `localtime_offset` of `mktime()`
    pub localtime_offset: i64,
    /// `gmtime_offset` of `timegm()`
    pub gmtime_offset: i64,
    /// glibc's behaviour is undefined in this state, and why.
    pub unsupported: Option<Undefined>,
}

/// `struct tm` as `localtime_r()` fills it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LocalTm {
    pub tm: Tm,
    pub yday: i32,
    pub gmtoff: i64,
    pub zone: Vec<u8>,
}

/// The byte at `i`, and the terminating NUL from the end on.
fn at(s: &[u8], i: usize) -> (c: u8)
    ensures
        c == (if i < s.len() {
            s[i as int]
        } else {
            0u8
        }),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

/// The C string that starts at `i`.
fn cstr_at(s: &[u8], i: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    let mut j = i;
    while j < s.len() && s[j] != 0
        invariant
            j <= s.len() || j == i,
        decreases s.len() - j,
    {
        v.push(s[j]);
        j += 1;
    }
    v
}

fn is_alpha(c: u8) -> (r: bool)
    ensures
        r ==> c != 0,
{
    (c >= 97 && c <= 122) || (c >= 65 && c <= 90)
}

fn is_digit(c: u8) -> (r: bool)
    ensures
        r == (48 <= c <= 57),
{
    c >= 48 && c <= 57
}

/// `isspace()` in the "C" locale.
fn is_space(c: u8) -> (r: bool)
    ensures
        r ==> c != 0,
{
    c == 32 || (c >= 9 && c <= 13)
}

/// An empty rule, as `memset()` leaves it.
pub fn rule_zero() -> Rule {
    Rule { name: Vec::new(), kind: J0, m: 0, n: 0, d: 0, secs: 0, offset: 0, change: 0, computed_for: 0 }
}

/// The state before the first `tzset()`.
pub fn tz_new() -> Tz {
    let gmt: [u8; 3] = [71, 77, 84];
    Tz {
        use_tzfile: false,
        transitions: Vec::new(),
        type_idxs: Vec::new(),
        types: Vec::new(),
        zone_names: Vec::new(),
        leaps: Vec::new(),
        tzspec: None,
        rule_stdoff: 0,
        rule_dstoff: 0,
        default_names: false,
        rule0: rule_zero(),
        rule1: rule_zero(),
        tzname0: to_vec(gmt.as_slice()),
        tzname1: to_vec(gmt.as_slice()),
        localtime_offset: 0,
        gmtime_offset: 0,
        unsupported: None,
    }
}

/// `sscanf()`'s `%hu` at `i`: white space, a sign, digits. The value is
/// `strtoul()`'s, cut to 16 bits; `None` where there is no digit.
fn scan_hu(s: &[u8], i: usize) -> (r: Option<(u16, usize)>)
    ensures
        r matches Some((v, j)) ==> i < j <= s.len(),
{
    let mut p = i;
    while is_space(at(s, p))
        invariant
            i <= p,
            p <= s.len() || p == i,
        decreases s.len() - p,
    {
        p += 1;
    }
    let mut neg = false;
    if at(s, p) == 43 || at(s, p) == 45 {
        neg = at(s, p) == 45;
        p += 1;
    }
    if !is_digit(at(s, p)) {
        return None;
    }
    // Only the low 16 bits are kept, unless the number is too large for
    // an unsigned long, which makes it ULONG_MAX.
    let mut low: u64 = (at(s, p) - 48) as u64;
    let mut high: u64 = 0;
    let mut over = false;
    p += 1;
    while is_digit(at(s, p))
        invariant
            i < p <= s.len(),
            low < 65536,
            high <= 281474976710655,
        decreases s.len() - p,
    {
        let d = (at(s, p) - 48) as u64;
        // value = high * 65536 + low, below 2^64 while high < 2^48
        let l = low * 10 + d;
        let h = high * 10 + l / 65536;
        low = l % 65536;
        if h > 281474976710655 {
            over = true;
            high = 281474976710655;
        } else {
            high = h;
        }
        p += 1;
    }
    let v: u64 = if over {
        65535
    } else {
        low
    };
    let v: u64 = if neg && !over {
        (65536 - v) % 65536
    } else {
        v
    };
    Some((v as u16, p))
}

/// `sscanf (tz, "%hu%n:%hu%n:%hu%n", &hh, &consumed, &mm, &consumed, &ss,
/// &consumed)`: whether the first number was read, the three numbers
/// with the given ones where one was not, and where the reading ended.
fn scan_hms(s: &[u8], i: usize, hh: u16, mm: u16, ss: u16) -> (r: (bool, u16, u16, u16, usize))
    ensures
        i <= r.4 <= s.len() || r.4 == i,
{
    let (h, p) = match scan_hu(s, i) {
        Some(x) => x,
        None => return (false, hh, mm, ss, i),
    };
    if at(s, p) != 58 {
        return (true, h, mm, ss, p);
    }
    let (m, p2) = match scan_hu(s, p + 1) {
        Some(x) => x,
        None => return (true, h, mm, ss, p),
    };
    if at(s, p2) != 58 {
        return (true, h, m, ss, p2);
    }
    match scan_hu(s, p2 + 1) {
        Some((sec, p3)) => (true, h, m, sec, p3),
        None => (true, h, m, ss, p2),
    }
}

/// `compute_offset()`
fn compute_offset(ss: u16, mm: u16, hh: u16) -> (r: i32)
    ensures
        0 <= r <= 59 + 59 * 60 + 24 * 3600,
{
    let ss: i32 = if ss > 59 {
        59
    } else {
        ss as i32
    };
    let mm: i32 = if mm > 59 {
        59
    } else {
        mm as i32
    };
    let hh: i32 = if hh > 24 {
        24
    } else {
        hh as i32
    };
    ss + mm * 60 + hh * 60 * 60
}

/// `parse_tzname()`: the name at `i` and where it ends.
fn parse_tzname(s: &[u8], i: usize) -> (r: Option<(Vec<u8>, usize)>)
    ensures
        r matches Some((n, j)) ==> i <= j <= s.len(),
{
    if i > s.len() {
        return None;
    }
    let mut p = i;
    while is_alpha(at(s, p))
        invariant
            i <= p <= s.len(),
        decreases s.len() - p,
    {
        p += 1;
    }
    if p - i >= 3 {
        return Some((to_vec(vstd::slice::slice_subrange(s, i, p)), p));
    }
    if at(s, i) != 60 {
        return None;
    }
    let start = i + 1;
    let mut p = start;
    while is_alpha(at(s, p)) || is_digit(at(s, p)) || at(s, p) == 43 || at(s, p) == 45
        invariant
            start <= p <= s.len(),
        decreases s.len() - p,
    {
        p += 1;
    }
    if at(s, p) != 62 || p - start < 3 {
        return None;
    }
    Some((to_vec(vstd::slice::slice_subrange(s, start, p)), p + 1))
}

/// `parse_offset()` for the rule `which`: whether it succeeded, the
/// offset the rule has afterwards, and where `*tzp` stands. `std_offset`
/// is the offset of rule 0.
fn parse_offset(s: &[u8], i: usize, which: u8, std_offset: i32) -> (r: (bool, i32, usize))
    requires
        i <= s.len(),
        -100000 <= std_offset <= 100000,
    ensures
        i <= r.2 <= s.len(),
        -200000 <= r.1 <= 200000,
        which == 0 ==> -100000 <= r.1 <= 100000,
{
    let c = at(s, i);
    if which == 0 && (c == 0 || (c != 43 && c != 45 && !is_digit(c))) {
        // The offset stays what memset() made it.
        return (false, 0, i);
    }
    let mut p = i;
    let sign: i32 = if c == 45 || c == 43 {
        p += 1;
        if c == 45 {
            1
        } else {
            -1
        }
    } else {
        -1
    };
    let (ok, hh, mm, ss, end) = scan_hms(s, p, 0, 0, 0);
    if ok {
        (true, sign * compute_offset(ss, mm, hh), end)
    } else if which == 0 {
        // Standard time defaults to offset zero.
        (false, 0, p)
    } else {
        // DST defaults to one hour later than standard time.
        (true, std_offset + 3600, p)
    }
}

/// `parse_rule()`: whether it succeeded, the rule afterwards (changed
/// also where it failed, as in C), and where `*tzp` stands.
fn parse_rule(s: &[u8], i: usize, rule: Rule, first: bool) -> (r: (bool, Rule, usize))
    requires
        i <= s.len(),
    ensures
        i <= r.2 <= s.len(),
{
    let mut tzr = rule;
    let mut p = i;
    // Ignore comma to support string following the incorrect
    // specification in early POSIX.1 printings.
    if at(s, p) == 44 {
        p += 1;
    }
    let c = at(s, p);
    if c == 74 || is_digit(c) {
        tzr.kind = if c == 74 {
            J1
        } else {
            J0
        };
        if tzr.kind == J1 {
            p += 1;
            if !is_digit(at(s, p)) {
                return (false, tzr, i);
            }
        }
        // strtoul()
        let mut d: u64 = 0;
        while is_digit(at(s, p))
            invariant
                i <= p <= s.len(),
                d <= 1000,
            decreases s.len() - p,
        {
            let v = d * 10 + (at(s, p) - 48) as u64;
            d = if v > 1000 {
                1000
            } else {
                v
            };
            p += 1;
        }
        if d > 365 {
            return (false, tzr, i);
        }
        if tzr.kind == J1 && d == 0 {
            return (false, tzr, i);
        }
        tzr.d = d as u16;
    } else if c == 77 {
        tzr.kind = M;
        // sscanf (tz, "M%hu.%hu.%hu%n", ...): what it read is stored
        // even where it then fails.
        let (m, p1) = match scan_hu(s, p + 1) {
            Some(x) => x,
            None => return (false, tzr, i),
        };
        tzr.m = m;
        if at(s, p1) != 46 {
            return (false, tzr, i);
        }
        let (n, p2) = match scan_hu(s, p1 + 1) {
            Some(x) => x,
            None => return (false, tzr, i),
        };
        tzr.n = n;
        if at(s, p2) != 46 {
            return (false, tzr, i);
        }
        let (d, p3) = match scan_hu(s, p2 + 1) {
            Some(x) => x,
            None => return (false, tzr, i),
        };
        tzr.d = d;
        if tzr.m < 1 || tzr.m > 12 || tzr.n < 1 || tzr.n > 5 || tzr.d > 6 {
            return (false, tzr, i);
        }
        p = p3;
    } else if c == 0 {
        // Daylight time rules in the U.S. are defined in the U.S. Code,
        // Title 15, Chapter 6, Subchapter IX - Standard Time. Below is
        // the equivalent of "M3.2.0,M11.1.0".
        tzr.kind = M;
        if first {
            tzr.m = 3;
            tzr.n = 2;
            tzr.d = 0;
        } else {
            tzr.m = 11;
            tzr.n = 1;
            tzr.d = 0;
        }
    } else {
        return (false, tzr, i);
    }
    let c = at(s, p);
    if c != 0 && c != 47 && c != 44 {
        return (false, tzr, i);
    } else if c == 47 {
        p += 1;
        if at(s, p) == 0 {
            return (false, tzr, i);
        }
        let negative = at(s, p) == 45;
        if negative {
            p += 1;
        }
        let (_ok, hh, mm, ss, end) = scan_hms(s, p, 2, 0, 0);
        p = end;
        let v: i32 = (hh as i32 * 60 * 60) + (mm as i32 * 60) + ss as i32;
        tzr.secs = if negative {
            -v
        } else {
            v
        };
    } else {
        tzr.secs = 2 * 60 * 60;
    }
    tzr.computed_for = -1;
    (true, tzr, p)
}

/// `__isleap()`
fn isleap(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// `__mon_yday`: how many days come before each month (0-12).
fn mon_yday(leap: bool, m: usize) -> (r: i64)
    requires
        m <= 12,
    ensures
        0 <= r <= 366,
{
    let normal: [i64; 13] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365];
    let leaps: [i64; 13] = [0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335, 366];
    if leap {
        leaps[m]
    } else {
        normal[m]
    }
}

/// `compute_change()`: the rule with the time of its change in `year`.
/// An error where C reads outside `__mon_yday` or overflows an `int`.
fn compute_change(rule: Rule, year: i64) -> (r: Result<Rule, Undefined>) {
    if year != -1 && rule.computed_for == year {
        return Ok(rule);
    }
    // From about the year 5 881 580 on, C's count of the days up to the
    // year overflows its int.
    if year < -3_000_000_000 || year > 5_879_000 {
        return Err(Undefined::Year);
    }
    let mut rule = rule;
    let mut t: i64 = if year > 1970 {
        // The number of leapdays between 1970 and YEAR (exclusive):
        // there is a leapday every 4th year, except every 100th year,
        // but still every 400th year.
        ((year - 1970) * 365 + ((year - 1) / 4 - 1970 / 4) - ((year - 1) / 100 - 1970 / 100) + ((year
            - 1) / 400 - 1970 / 400)) * 86400
    } else {
        0
    };
    if rule.kind == J1 {
        // Jn - Julian day, 1 == January 1, 60 == March 1 even in leap
        // years.
        t = t + (rule.d as i64 - 1) * 86400;
        if rule.d >= 60 && year >= 0 && isleap(year) {
            t = t + 86400;
        }
        if rule.d >= 60 && year < 0 && isleap(-year) {
            t = t + 86400;
        }
    } else if rule.kind == J0 {
        // n - Day of year.
        t = t + rule.d as i64 * 86400;
    } else {
        if rule.m < 1 || rule.m > 12 {
            return Err(Undefined::Month);
        }
        let leap = if year >= 0 {
            isleap(year)
        } else {
            isleap(-year)
        };
        let before = mon_yday(leap, (rule.m - 1) as usize);
        let month_days = mon_yday(leap, rule.m as usize) - before;
        // First add SECSPERDAY for each day in months before M.
        t = t + before * 86400;
        // Use Zeller's Congruence to get day-of-week of first day of
        // month. C divides towards zero; the year is not negative here
        // unless the caller made it so, and then the parts are computed
        // the way C does.
        let m1: i64 = (rule.m as i64 + 9) % 12 + 1;
        let yy0: i64 = if rule.m <= 2 {
            year - 1
        } else {
            year
        };
        let (yy1, yy2): (i64, i64) = if yy0 >= 0 {
            (yy0 / 100, yy0 % 100)
        } else {
            (-((-yy0) / 100), -((-yy0) % 100))
        };
        let q2: i64 = if yy2 >= 0 {
            yy2 / 4
        } else {
            -((-yy2) / 4)
        };
        let q1: i64 = if yy1 >= 0 {
            yy1 / 4
        } else {
            -((-yy1) / 4)
        };
        let sum: i64 = (26 * m1 - 2) / 10 + 1 + yy2 + q2 + q1 - 2 * yy1;
        let mut dow: i64 = if sum >= 0 {
            sum % 7
        } else {
            -((-sum) % 7)
        };
        if dow < 0 {
            dow += 7;
        }
        // DOW is the day-of-week of the first day of the month. Get the
        // day-of-month (zero-origin) of the first DOW day of the month.
        let mut d: i64 = rule.d as i64 - dow;
        if d < 0 {
            d += 7;
        }
        let mut i: u16 = 1;
        while i < rule.n
            invariant
                d <= rule.d + 7 + 7 * i,
                -7 <= d,
            decreases rule.n - i,
        {
            if d + 7 >= month_days {
                break ;
            }
            d += 7;
            i += 1;
        }
        // D is the day-of-month (zero-origin) of the day we want.
        t = t + d * 86400;
    }
    // T is now the Epoch-relative time of 0:00:00 GMT on the day we
    // want. Just add the time of day and local offset from GMT.
    rule.change = t - rule.offset as i64 + rule.secs as i64;
    rule.computed_for = year;
    Ok(rule)
}

/// `update_vars()`, as far as `tzname[]` goes.
fn update_vars(z: &mut Tz) {
    z.tzname0 = z.rule0.name.clone();
    z.tzname1 = z.rule1.name.clone();
}

/// `__tzset_parse_tz()`: the rules of the POSIX `TZ` string `tz`.
/// `posixrules` is the content of the file `posixrules`, if it could be
/// read, for a string that names daylight saving time without a rule.
/// `allow_default` is unset for the string at the end of a zone file.
pub fn tzset_parse_tz(z: &mut Tz, tz: &[u8], posixrules: Option<&[u8]>, allow_default: bool) {
    if allow_default {
        z.default_names = false;
    }
    z.rule0 = rule_zero();
    z.rule1 = rule_zero();
    if let Some((name, p1)) = parse_tzname(tz, 0) {
        z.rule0.name = name;
        let (ok, off, p2) = parse_offset(tz, p1, 0, 0);
        z.rule0.offset = off;
        if ok {
            if at(tz, p2) != 0 {
                let mut p = p2;
                if let Some((name1, p3)) = parse_tzname(tz, p) {
                    z.rule1.name = name1;
                    let (_ok, off1, p4) = parse_offset(tz, p3, 1, off);
                    z.rule1.offset = off1;
                    p = p4;
                    if at(tz, p) == 0 || (at(tz, p) == 44 && p < tz.len() && at(tz, p + 1) == 0) {
                        // There is no rule. See if there is a default
                        // rule file.
                        if allow_default {
                            tzfile_default(z, posixrules);
                            if z.use_tzfile {
                                return ;
                            }
                        } else {
                            z.unsupported = Some(Undefined::NoRules);
                        }
                    }
                }
                // Figure out the standard <-> DST rules.
                let (ok0, r0, pa) = parse_rule(tz, p, z.rule0.clone(), true);
                z.rule0 = r0;
                if ok0 {
                    let (_ok1, r1, _pb) = parse_rule(tz, pa, z.rule1.clone(), false);
                    z.rule1 = r1;
                }
            } else {
                // There is no DST.
                z.rule1.name = z.rule0.name.clone();
                z.rule1.offset = z.rule0.offset;
            }
        }
    }
    update_vars(z);
}

/// The rules glibc falls back to where there is neither a file nor a
/// string: UTC.
pub fn tzset_utc(z: &mut Tz) {
    let utc: [u8; 3] = [85, 84, 67];
    z.default_names = false;
    z.rule0 = rule_zero();
    z.rule1 = rule_zero();
    z.rule0.name = to_vec(utc.as_slice());
    z.rule1.name = to_vec(utc.as_slice());
    z.rule0.change = -1;
    z.rule1.change = -1;
    update_vars(z);
}

/// Four bytes in network byte order as a signed integer.
fn be32(f: &[u8], p: usize) -> (r: Option<i32>) {
    if f.len() < 4 || p > f.len() - 4 {
        return None;
    }
    let v: i64 = f[p] as i64 * 16777216 + f[p + 1] as i64 * 65536 + f[p + 2] as i64 * 256 + f[p
        + 3] as i64;
    if v >= 2147483648 {
        Some((v - 4294967296) as i32)
    } else {
        Some(v as i32)
    }
}

/// Eight bytes in network byte order as a signed integer.
fn be64(f: &[u8], p: usize) -> (r: Option<i64>) {
    if f.len() < 8 || p > f.len() - 8 {
        return None;
    }
    let hi = be32(f, p)?;
    let lo = be32(f, p + 4)?;
    let lo: i64 = if lo < 0 {
        lo as i64 + 4294967296
    } else {
        lo as i64
    };
    Some(hi as i64 * 4294967296 + lo)
}

/// The six counts of a `struct tzhead`, as `decode()` reads them, and its
/// version byte. C keeps the counts in a `size_t`, where a negative one is
/// a huge number.
struct Head {
    version: u8,
    isgmt: i32,
    isstd: i32,
    leaps: i32,
    trans: i32,
    types: i32,
    chars: i32,
}

fn read_head(f: &[u8], p: usize) -> (r: Option<Head>)
    ensures
        r is Some ==> p + 44 <= f.len(),
{
    if f.len() < 44 || p > f.len() - 44 {
        return None;
    }
    // TZ_MAGIC
    if f[p] != 84 || f[p + 1] != 90 || f[p + 2] != 105 || f[p + 3] != 102 {
        return None;
    }
    Some(
        Head {
            version: f[p + 4],
            isgmt: be32(f, p + 20)?,
            isstd: be32(f, p + 24)?,
            leaps: be32(f, p + 28)?,
            trans: be32(f, p + 32)?,
            types: be32(f, p + 36)?,
            chars: be32(f, p + 40)?,
        },
    )
}

/// `a > b` of the two counts as `size_t`.
fn more(a: i32, b: i32) -> bool {
    if (a < 0) == (b < 0) {
        a > b
    } else {
        a < 0
    }
}

/// The counts of the header whose data is read.
struct Counts {
    isgmt: usize,
    isstd: usize,
    leaps: usize,
    trans: usize,
    types: usize,
    chars: usize,
}

/// The counts, where none is negative: no memory is large enough for a
/// negative one.
fn counts(h: &Head) -> (r: Option<Counts>)
    ensures
        r matches Some(c) ==> {
            &&& c.isgmt <= 2147483647
            &&& c.isstd <= 2147483647
            &&& c.leaps <= 2147483647
            &&& c.trans <= 2147483647
            &&& c.types <= 2147483647
            &&& c.chars <= 2147483647
        },
{
    if h.isgmt < 0 || h.isstd < 0 || h.leaps < 0 || h.trans < 0 || h.types < 0 || h.chars < 0 {
        return None;
    }
    Some(
        Counts {
            isgmt: h.isgmt as usize,
            isstd: h.isstd as usize,
            leaps: h.leaps as usize,
            trans: h.trans as usize,
            types: h.types as usize,
            chars: h.chars as usize,
        },
    )
}

/// Whether a NUL ends the C string that starts at `i`.
fn ended(s: &[u8], i: usize) -> bool {
    let mut j = i;
    while j < s.len()
        decreases s.len() - j,
    {
        if s[j] == 0 {
            return true;
        }
        j += 1;
    }
    false
}

/// The type `i`, and one of zeros where there is none.
fn ty(types: &Vec<TtInfo>, i: usize) -> TtInfo {
    if i < types.len() {
        types[i]
    } else {
        TtInfo { offset: 0, isdst: false, idx: 0, isstd: false, isgmt: false }
    }
}

fn tr(transitions: &Vec<i64>, i: usize) -> i64 {
    if i < transitions.len() {
        transitions[i]
    } else {
        0
    }
}

fn tidx(type_idxs: &Vec<u8>, i: usize) -> usize {
    if i < type_idxs.len() {
        type_idxs[i] as usize
    } else {
        0
    }
}

/// `__tzfile_read()` from the point where the file is open: `f` is its
/// content. Sets `use_tzfile` if the file was taken, and leaves the
/// state as it was but for that flag if it was not.
pub fn tzfile_read(z: &mut Tz, f: &[u8]) {
    z.use_tzfile = false;
    if let Some(()) = tzfile_parse(z, f) {
        z.use_tzfile = true;
    }
}

fn tzfile_parse(z: &mut Tz, f: &[u8]) -> (r: Option<()>) {
    let mut h = read_head(f, 0)?;
    let mut pos: usize = 44;
    if more(h.isstd, h.types) || more(h.isgmt, h.types) {
        return None;
    }
    let mut width: usize = 4;
    if h.version != 0 {
        width = 8;
        // fseek() takes the sum as a long. A negative count moves back,
        // and so can the sum, to anywhere in the file.
        let to_skip: i64 = h.trans as i64 * 5 + h.types as i64 * 6 + h.chars as i64 + h.leaps as i64
            * 8 + h.isstd as i64 + h.isgmt as i64;
        if to_skip < 0 {
            if -to_skip > pos as i64 {
                return None;
            }
            pos = pos - (-to_skip) as usize;
        } else {
            if to_skip as u64 > (f.len() - pos) as u64 {
                return None;
            }
            pos = pos + to_skip as usize;
        }
        h = read_head(f, pos)?;
        pos = pos + 44;
        if more(h.isstd, h.types) || more(h.isgmt, h.types) {
            return None;
        }
    }
    let h = counts(&h)?;
    // The size of the POSIX time zone specification in the file.
    let mut tzspec_len: u64 = 0;
    if width == 8 {
        let rem: u64 = (f.len() - pos) as u64;
        let need: u64 = h.trans as u64 * 9 + h.types as u64 * 6 + h.chars as u64;
        if rem < need {
            return None;
        }
        tzspec_len = rem - need;
        if tzspec_len < h.leaps as u64 * 12 {
            return None;
        }
        tzspec_len = tzspec_len - h.leaps as u64 * 12;
        if tzspec_len < h.isstd as u64 {
            return None;
        }
        tzspec_len = tzspec_len - h.isstd as u64;
        if tzspec_len == 0 || tzspec_len - 1 < h.isgmt as u64 {
            return None;
        }
        tzspec_len = tzspec_len - (h.isgmt as u64 + 1);
        if tzspec_len == 0 {
            return None;
        }
    }
    let mut transitions: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < h.trans
        invariant
            pos <= f.len(),
            width == 4 || width == 8,
        decreases h.trans - i,
    {
        if width == 4 {
            transitions.push(be32(f, pos)? as i64);
        } else {
            transitions.push(be64(f, pos)?);
        }
        if f.len() - pos < width {
            return None;
        }
        pos = pos + width;
        i += 1;
    }
    let mut type_idxs: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < h.trans
        invariant
            pos <= f.len(),
        decreases h.trans - i,
    {
        if pos >= f.len() {
            return None;
        }
        // Check for bogus indices in the data file.
        if f[pos] as usize >= h.types {
            return None;
        }
        type_idxs.push(f[pos]);
        pos = pos + 1;
        i += 1;
    }
    let mut types: Vec<TtInfo> = Vec::new();
    let mut i: usize = 0;
    while i < h.types
        invariant
            pos <= f.len(),
        decreases h.types - i,
    {
        let offset = be32(f, pos)?;
        if f.len() - pos < 6 {
            return None;
        }
        let isdst = f[pos + 4];
        if isdst > 1 {
            return None;
        }
        let idx = f[pos + 5];
        if idx as usize > h.chars {
            // Bogus index in data file.
            return None;
        }
        types.push(TtInfo { offset, isdst: isdst == 1, idx, isstd: false, isgmt: false });
        pos = pos + 6;
        i += 1;
    }
    if f.len() - pos < h.chars {
        return None;
    }
    let mut zone_names = to_vec(vstd::slice::slice_subrange(f, pos, pos + h.chars));
    pos = pos + h.chars;
    let mut leaps: Vec<Leap> = Vec::new();
    let mut i: usize = 0;
    while i < h.leaps
        invariant
            pos <= f.len(),
            width == 4 || width == 8,
        decreases h.leaps - i,
    {
        let transition = if width == 4 {
            be32(f, pos)? as i64
        } else {
            be64(f, pos)?
        };
        if f.len() - pos < width + 4 {
            return None;
        }
        let change = be32(f, pos + width)? as i64;
        leaps.push(Leap { transition, change });
        pos = pos + width + 4;
        i += 1;
    }
    let mut i: usize = 0;
    while i < h.isstd
        invariant
            pos <= f.len(),
        decreases h.isstd - i,
    {
        if pos >= f.len() {
            return None;
        }
        if i < types.len() {
            let mut t = types[i];
            t.isstd = f[pos] != 0;
            types.set(i, t);
        }
        pos = pos + 1;
        i += 1;
    }
    let mut i: usize = 0;
    while i < h.isgmt
        invariant
            pos <= f.len(),
        decreases h.isgmt - i,
    {
        if pos >= f.len() {
            return None;
        }
        if i < types.len() {
            let mut t = types[i];
            t.isgmt = f[pos] != 0;
            types.set(i, t);
        }
        pos = pos + 1;
        i += 1;
    }
    let mut tzspec: Option<Vec<u8>> = None;
    if width == 8 {
        if pos < f.len() && f[pos] == 10 && tzspec_len - 1 <= (f.len() - pos - 1) as u64 {
            let start = pos + 1;
            let raw = vstd::slice::slice_subrange(f, start, start + (tzspec_len - 1) as usize);
            // The string lies behind the abbreviations.
            crate::bytes::append(&mut zone_names, raw);
            zone_names.push(0);
            let spec = cstr_at(raw, 0);
            if spec.len() > 0 {
                tzspec = Some(spec);
            }
        }
    }
    // First "register" all time zone abbreviations.
    let mut i: usize = 0;
    while i < types.len()
        decreases types.len() - i,
    {
        if !ended(zone_names.as_slice(), types[i].idx as usize) {
            z.unsupported = Some(Undefined::OpenName);
        }
        i += 1;
    }
    // Find the standard and daylight time offsets used by the rule file.
    // We choose the offsets in the types of each flavor that are
    // transitioned to earliest in time.
    let nt = transitions.len();
    let mut n0: Option<Vec<u8>> = None;
    let mut n1: Option<Vec<u8>> = None;
    let mut i = nt;
    while i > 0
        decreases i,
    {
        i -= 1;
        let t = ty(&types, tidx(&type_idxs, i));
        if t.isdst {
            if n1.is_none() {
                n1 = Some(cstr_at(zone_names.as_slice(), t.idx as usize));
                if n0.is_some() {
                    break ;
                }
            }
        } else {
            if n0.is_none() {
                n0 = Some(cstr_at(zone_names.as_slice(), t.idx as usize));
                if n1.is_some() {
                    break ;
                }
            }
        }
    }
    let name0 = match n0 {
        Some(n) => n,
        // This should only happen if there are no transition rules.
        None => cstr_at(zone_names.as_slice(), 0),
    };
    let name1 = match n1 {
        Some(n) => n,
        None => name0.clone(),
    };
    if nt == 0 {
        if types.len() == 0 {
            // C reads types[0], which is not there.
            z.unsupported = Some(Undefined::NoType);
        }
        z.rule_stdoff = ty(&types, 0).offset as i64;
        z.rule_dstoff = z.rule_stdoff;
    } else {
        z.rule_stdoff = 0;
        // Search for the last rule with a standard time offset.
        let mut i = nt;
        while i > 0
            decreases i,
        {
            i -= 1;
            let t = ty(&types, tidx(&type_idxs, i));
            if !t.isdst {
                z.rule_stdoff = t.offset as i64;
                break ;
            }
        }
    }
    z.transitions = transitions;
    z.type_idxs = type_idxs;
    z.types = types;
    z.zone_names = zone_names;
    z.leaps = leaps;
    z.tzspec = tzspec;
    z.default_names = false;
    z.tzname0 = name0;
    z.tzname1 = name1;
    Some(())
}

/// `__tzfile_default()`: the user specified a hand-made timezone, but
/// not its DST rules. We will use the names and offsets from the user
/// (those of the two rules), and the rules from the TZDEFRULES file.
fn tzfile_default(z: &mut Tz, posixrules: Option<&[u8]>) {
    let std = z.rule0.name.clone();
    let dst = z.rule1.name.clone();
    let stdoff = z.rule0.offset as i64;
    let dstoff = z.rule1.offset as i64;
    match posixrules {
        Some(f) => tzfile_read(z, f),
        None => {
            z.use_tzfile = false;
        },
    }
    if !z.use_tzfile {
        return ;
    }
    if z.types.len() < 2 {
        z.use_tzfile = false;
        return ;
    }
    // Ignore the zone names read from the file and use the given ones
    // instead.
    let mut names: Vec<u8> = Vec::new();
    crate::bytes::append(&mut names, std.as_slice());
    names.push(0);
    let stdlen = names.len();
    crate::bytes::append(&mut names, dst.as_slice());
    names.push(0);
    // Now correct the transition times for the user-specified standard
    // and daylight offsets from GMT.
    let nt = z.transitions.len();
    let mut transitions: Vec<i64> = Vec::new();
    let mut type_idxs: Vec<u8> = Vec::new();
    let mut isdst = false;
    let mut i: usize = 0;
    while i < nt
        invariant
            nt == z.transitions.len(),
        decreases nt - i,
    {
        let trans_type = ty(&z.types, tidx(&z.type_idxs, i));
        // We will use only types 0 (standard) and 1 (daylight). Fix up
        // this transition to point to whichever matches the flavor of
        // its original type.
        type_idxs.push(
            if trans_type.isdst {
                1
            } else {
                0
            },
        );
        let old = z.transitions[i];
        let delta: i64 = if trans_type.isgmt {
            // The transition time is in GMT. No correction to apply.
            0
        } else if isdst && !trans_type.isstd {
            // The type says this transition is in "local wall clock
            // time", and wall clock time as of the previous transition
            // was DST. Correct for the difference between the rule's DST
            // offset and the user's DST offset.
            match dstoff.checked_sub(z.rule_dstoff) {
                Some(d) => d,
                None => 0,
            }
        } else {
            // This transition is in "local wall clock time", and wall
            // clock time as of this iteration is non-DST.
            match stdoff.checked_sub(z.rule_stdoff) {
                Some(d) => d,
                None => 0,
            }
        };
        transitions.push(
            match old.checked_add(delta) {
                Some(v) => v,
                None => old,
            },
        );
        // The DST state of "local wall clock time" for the next
        // iteration is as specified by this transition.
        isdst = trans_type.isdst;
        i += 1;
    }
    // Now that we adjusted the transitions to the requested offsets,
    // reset the rule_stdoff and rule_dstoff values appropriately.
    z.rule_stdoff = stdoff;
    z.rule_dstoff = dstoff;
    // Reset types 0 and 1 to describe the user's settings.
    let t0 = ty(&z.types, 0);
    let t1 = ty(&z.types, 1);
    let mut types: Vec<TtInfo> = Vec::new();
    types.push(TtInfo { offset: z.rule0.offset, isdst: false, idx: 0, isstd: t0.isstd, isgmt: t0.isgmt });
    types.push(
        TtInfo {
            offset: z.rule1.offset,
            isdst: true,
            // an unsigned char in C
            idx: (stdlen % 256) as u8,
            isstd: t1.isstd,
            isgmt: t1.isgmt,
        },
    );
    z.transitions = transitions;
    z.type_idxs = type_idxs;
    z.types = types;
    z.zone_names = names;
    z.default_names = true;
    // Reset time zone abbreviations to point to the user's
    // abbreviations.
    z.tzname0 = std;
    z.tzname1 = dst;
}

/// `__tz_compute()` with `use_localtime` set: whether daylight saving
/// time holds at `timer`, the name of the zone and its offset. `tm_year`
/// is the year of `timer` in UTC.
fn tz_compute(z: &mut Tz, timer: i64, tm_year: i32) -> (r: (bool, Vec<u8>, i64)) {
    let year: i64 = 1900 + tm_year as i64;
    match compute_change(z.rule0.clone(), year) {
        Ok(r) => {
            z.rule0 = r;
        },
        Err(e) => {
            z.unsupported = Some(e);
        },
    }
    match compute_change(z.rule1.clone(), year) {
        Ok(r) => {
            z.rule1 = r;
        },
        Err(e) => {
            z.unsupported = Some(e);
        },
    }
    let c0 = z.rule0.change;
    let c1 = z.rule1.change;
    // We have to distinguish between northern and southern hemisphere.
    // For the latter the daylight saving time ends in the next year.
    let isdst = if c0 > c1 {
        timer < c1 || timer >= c0
    } else {
        timer >= c0 && timer < c1
    };
    if isdst {
        (true, z.tzname1.clone(), z.rule1.offset as i64)
    } else {
        (false, z.tzname0.clone(), z.rule0.offset as i64)
    }
}

/// What `__tzfile_compute()` finds for a time.
struct Computed {
    isdst: bool,
    zone: Vec<u8>,
    gmtoff: i64,
    leap_correct: i64,
    leap_hit: i32,
}

/// The first transition after `timer`, for a `timer` between the first
/// and the last: glibc's guess, then its linear or binary search.
fn tzfile_search(transitions: &Vec<i64>, timer: i64) -> (i: usize)
    requires
        transitions.len() >= 1,
    ensures
        1 <= i <= transitions.len(),
{
    let nt = transitions.len();
    let mut lo: usize = 0;
    let mut hi: usize = nt - 1;
    // Assume that DST is changing twice a year and guess initial search
    // spot from it. Half of a gregorian year has on average 365.2425 *
    // 86400 / 2 = 15778476 seconds.
    let diff: i128 = transitions[nt - 1] as i128 - timer as i128;
    let g: i128 = if diff >= 0 {
        diff / 15778476
    } else {
        // not reached: timer is before the last transition
        nt as i128
    };
    if g < nt as i128 {
        let mut i: usize = nt - 1 - g as usize;
        if timer < tr(transitions, i) {
            if i < 10 || timer >= tr(transitions, i - 10) {
                // Linear search.
                while i > 1 && timer < tr(transitions, i - 1)
                    invariant
                        i <= nt,
                    decreases i,
                {
                    i -= 1;
                }
                if i == 0 {
                    i = 1;
                }
                return i;
            }
            hi = i - 10;
        } else {
            if nt - i <= 10 || timer < tr(transitions, i + 10) {
                // Linear search.
                while i < nt && timer >= tr(transitions, i)
                    invariant
                        i <= nt,
                    decreases nt - i,
                {
                    i += 1;
                }
                if i == 0 {
                    i = 1;
                }
                return i;
            }
            lo = i + 10;
        }
    }
    // Binary search.
    while lo < hi && hi - lo > 1
        invariant
            hi < nt,
        decreases hi - lo,
    {
        let i = lo + (hi - lo) / 2;
        if timer < tr(transitions, i) {
            hi = i;
        } else {
            lo = i;
        }
    }
    if hi == 0 {
        1
    } else {
        hi
    }
}

/// `__tzfile_compute()`
fn tzfile_compute(z: &mut Tz, timer: i64, use_localtime: bool) -> (r: Computed) {
    let mut out = Computed { isdst: false, zone: Vec::new(), gmtoff: 0, leap_correct: 0, leap_hit: 0 };
    if use_localtime {
        let nt = z.transitions.len();
        let ntypes = z.types.len();
        let mut n0: Option<Vec<u8>> = None;
        let mut n1: Option<Vec<u8>> = None;
        // The index of the type that holds, where the rules of the TZ
        // string did not say.
        let mut found: Option<usize> = None;
        // 0: the place among the transitions is not known yet.
        let mut place: usize = 0;
        if nt == 0 || timer < z.transitions[0] {
            // TIMER is before any transition (or there are no
            // transitions). Choose the first non-DST type (or the first
            // if they're all DST types).
            let mut i: usize = 0;
            while i < ntypes && z.types[i].isdst
                invariant
                    ntypes == z.types.len(),
                decreases ntypes - i,
            {
                if n1.is_none() {
                    n1 = Some(cstr_at(z.zone_names.as_slice(), z.types[i].idx as usize));
                }
                i += 1;
            }
            if i == ntypes {
                i = 0;
            }
            n0 = Some(cstr_at(z.zone_names.as_slice(), ty(&z.types, i).idx as usize));
            if n1.is_none() {
                let mut j = i;
                while j < ntypes
                    invariant
                        ntypes == z.types.len(),
                    decreases ntypes - j,
                {
                    if z.types[j].isdst {
                        n1 = Some(cstr_at(z.zone_names.as_slice(), z.types[j].idx as usize));
                        break ;
                    }
                    j += 1;
                }
            }
            found = Some(i);
        } else if timer >= z.transitions[nt - 1] {
            let spec = match &z.tzspec {
                Some(s) => Some(s.clone()),
                None => None,
            };
            let mut done = false;
            if let Some(spec) = spec {
                // Parse the POSIX TZ-style string.
                tzset_parse_tz(z, spec.as_slice(), None, false);
                // Convert to broken down structure. If this fails do
                // not use the string.
                if let Some(tm) = civil_offtime(timer) {
                    // Use the rules from the TZ string to compute the
                    // change.
                    let (isdst, zone, gmtoff) = tz_compute(z, timer, tm.year);
                    out.isdst = isdst;
                    out.zone = zone;
                    out.gmtoff = gmtoff;
                    // glibc goes on to put the two names of the TZ
                    // string back into tzname[] "if tzspec comes from
                    // posixrules loaded by __tzfile_default", which it
                    // tests by zone_names == &leaps[num_leaps]. Since
                    // the arrays are laid out by alloc_buffer that is
                    // never so, and tzname[] keeps the names of the
                    // string at the end of posixrules.
                    done = true;
                } else {
                    n0 = Some(z.tzname0.clone());
                    n1 = Some(z.tzname1.clone());
                }
            }
            if !done {
                // use_last
                place = nt;
            } else {
                let (c, h) = leap_compute(&z.leaps, timer);
                out.leap_correct = c;
                out.leap_hit = h;
                return out;
            }
        } else {
            // Find the first transition after TIMER, and then pick the
            // type of the transition before it.
            place = tzfile_search(&z.transitions, timer);
        }
        if place > 0 {
            let t = ty(&z.types, tidx(&z.type_idxs, place - 1));
            let name = cstr_at(z.zone_names.as_slice(), t.idx as usize);
            if t.isdst {
                n1 = Some(name);
            } else {
                n0 = Some(name);
            }
            let mut j = place;
            while j < nt
                decreases nt - j,
            {
                let t = ty(&z.types, tidx(&z.type_idxs, j));
                if t.isdst {
                    if n1.is_none() {
                        n1 = Some(cstr_at(z.zone_names.as_slice(), t.idx as usize));
                        if n0.is_some() {
                            break ;
                        }
                    }
                } else {
                    if n0.is_none() {
                        n0 = Some(cstr_at(z.zone_names.as_slice(), t.idx as usize));
                        if n1.is_some() {
                            break ;
                        }
                    }
                }
                j += 1;
            }
            if n0.is_none() {
                n0 = match &n1 {
                    Some(n) => Some(n.clone()),
                    None => None,
                };
            }
            found = Some(tidx(&z.type_idxs, place - 1));
        }
        let info = ty(
            &z.types,
            match found {
                Some(i) => i,
                None => 0,
            },
        );
        if ntypes == 0 {
            z.unsupported = Some(Undefined::NoType);
        }
        let name0 = match n0 {
            Some(n) => n,
            // This should only happen if there are no transition rules.
            // In this case there should be only one single type.
            None => cstr_at(z.zone_names.as_slice(), 0),
        };
        let name1 = match n1 {
            Some(n) => n,
            // There is no daylight saving time.
            None => name0.clone(),
        };
        out.isdst = info.isdst;
        out.zone = if info.isdst {
            name1.clone()
        } else {
            name0.clone()
        };
        out.gmtoff = info.offset as i64;
        z.tzname0 = name0;
        z.tzname1 = name1;
    }
    let (c, h) = leap_compute(&z.leaps, timer);
    out.leap_correct = c;
    out.leap_hit = h;
    out
}

/// The end of `__tzfile_compute()`: the leap second correction for
/// `timer` and how many leap seconds it hits.
fn leap_compute(leaps: &Vec<Leap>, timer: i64) -> (r: (i64, i32))
    ensures
        0 <= r.1 <= 1000000,
{
    // Find the last leap second correction transition time before
    // TIMER.
    let mut i = leaps.len();
    loop
        invariant_except_break
            i <= leaps.len(),
        ensures
            i < leaps.len(),
        decreases i,
    {
        if i == 0 {
            return (0, 0);
        }
        i -= 1;
        if !(timer < leaps[i].transition) {
            break ;
        }
    }
    // Apply its correction.
    let correct = leaps[i].change;
    let mut hit: i32 = 0;
    let before: i64 = if i == 0 {
        0
    } else {
        leaps[i - 1].change
    };
    // Exactly at the transition time.
    if timer == leaps[i].transition && leaps[i].change > before {
        hit = 1;
        while i > 0 && leaps[i - 1].transition < i64::MAX && leaps[i].transition == leaps[i
            - 1].transition + 1 && leaps[i - 1].change < i64::MAX && leaps[i].change == leaps[i
            - 1].change + 1
            invariant
                i < leaps.len(),
                1 <= hit <= 1000000,
            decreases i,
        {
            if hit < 1000000 {
                hit += 1;
            }
            i -= 1;
        }
    }
    (correct, hit)
}

/// `__offtime()`: the fields of `t`, `offset` seconds east of UTC.
/// `None` is `EOVERFLOW`.
fn offtime(t: i64, offset: i64) -> (r: Option<(Tm, i32)>)
    ensures
        r matches Some((tm, yday)) ==> crate::civil::tm_normal(tm) && 0 <= yday <= 400,
{
    let total = t.checked_add(offset)?;
    let tm = civil_offtime(total)?;
    let year: i64 = tm.year as i64 + 1900;
    let yday = mon_yday(isleap(year), tm.mon as usize) + tm.mday as i64 - 1;
    Some((tm, yday as i32))
}

/// `__tz_convert()`: `localtime_r()` where `use_localtime` is set,
/// `gmtime_r()` where it is not.
fn tz_convert(z: &mut Tz, timer: i64, use_localtime: bool) -> (r: Option<LocalTm>) {
    let mut isdst = false;
    let mut zone: Vec<u8> = Vec::new();
    let mut gmtoff: i64 = 0;
    let mut leap_correction: i64 = 0;
    let mut leap_extra_secs: i32 = 0;
    if z.use_tzfile {
        let c = tzfile_compute(z, timer, use_localtime);
        isdst = c.isdst;
        zone = c.zone;
        gmtoff = c.gmtoff;
        leap_correction = c.leap_correct;
        if 0 <= c.leap_hit && c.leap_hit <= 1000000 {
            leap_extra_secs = c.leap_hit;
        }
    } else {
        let tm = civil_offtime(timer)?;
        let (d, n, o) = tz_compute(z, timer, tm.year);
        if use_localtime {
            isdst = d;
            zone = n;
            gmtoff = o;
        }
    }
    if !use_localtime {
        let gmt: [u8; 3] = [71, 77, 84];
        isdst = false;
        zone = to_vec(gmt.as_slice());
        gmtoff = 0;
    }
    let off = gmtoff.checked_sub(leap_correction)?;
    let (mut tm, yday) = offtime(timer, off)?;
    tm.sec = tm.sec + leap_extra_secs;
    tm.isdst = if isdst {
        1
    } else {
        0
    };
    Some(LocalTm { tm, yday, gmtoff, zone })
}

/// `localtime_r()`. `None` is `EOVERFLOW`.
pub fn localtime(z: &mut Tz, t: i64) -> (r: Option<LocalTm>) {
    tz_convert(z, t, true)
}

/// `gmtime_r()`, which a zone file with leap seconds changes.
pub fn gmtime(z: &mut Tz, t: i64) -> (r: Option<LocalTm>) {
    tz_convert(z, t, false)
}

/// `shr (a, 2)`: `a / 4`, rounded towards minus infinity.
fn shr2(a: i64) -> (r: i64)
    requires
        -4_000_000_000_000_000_000 <= a <= 4_000_000_000_000_000_000,
    ensures
        a >= 0 ==> 0 <= r <= a,
        a < 0 ==> a - 3 <= r <= 0,
{
    if a >= 0 {
        a / 4
    } else {
        -((-a + 3) / 4)
    }
}

/// `leapyear()` of `mktime.c`: is YEAR + TM_YEAR_BASE a leap year?
fn leapyear(year: i64) -> bool {
    // (year & 3) == 0 && (year % 100 != 0 || ((year / 100) & 3) == (-
    // (TM_YEAR_BASE / 100) & 3)); the last is 1, and & 3 of a negative
    // quotient is its remainder counted up from a multiple of 4.
    let q = year / 100;
    let q4 = ((q % 4) + 4) % 4;
    year % 4 == 0 && (year % 100 != 0 || q4 == 1)
}

/// `isdst_differ()`: do the values A and B differ according to the rules
/// for tm_isdst? A and B differ if one is zero and the other positive.
fn isdst_differ(a: i32, b: i32) -> bool {
    ((a == 0) != (b == 0)) && 0 <= a && 0 <= b
}

/// The year not being a multiple of 4: `year & 3`.
fn and3(year: i64) -> bool {
    year % 4 != 0
}

/// `a / 25`, rounded towards minus infinity.
fn fdiv25(a: i64) -> (r: i64)
    requires
        -30_000_000_000 <= a <= 30_000_000_000,
    ensures
        -30_000_000_000 <= r <= 30_000_000_000,
{
    if a >= 0 {
        a / 25
    } else {
        -((-a + 24) / 25)
    }
}

/// The part of `ydhms_diff()` that counts leap days: `a4 - a100 + a400`
/// for a year.
fn leap_days(year: i64) -> (r: i64)
    requires
        -20_000_000_000 <= year <= 20_000_000_000,
    ensures
        -90_000_000_000 <= r <= 90_000_000_000,
{
    let a4: i64 = shr2(year) + 475 - if and3(year) {
        0i64
    } else {
        1i64
    };
    let a100 = fdiv25(a4);
    let a400 = shr2(a100);
    a4 - a100 + a400
}

/// `ydhms_diff()`: (YEAR1-YDAY1 HOUR1:MIN1:SEC1) - (YEAR0-YDAY0
/// HOUR0:MIN0:SEC0) in seconds, assuming that the clocks were not
/// adjusted between the timestamps. `None` where the years lie further
/// apart than C allows the caller.
fn ydhms_diff(
    year1: i64,
    yday1: i64,
    hour1: i32,
    min1: i32,
    sec1: i32,
    year0: i32,
    yday0: i32,
    hour0: i32,
    min0: i32,
    sec0: i32,
) -> (r: Option<i64>) {
    if year1 < -20_000_000_000 || year1 > 20_000_000_000 || yday1 < -20_000_000_000 || yday1
        > 20_000_000_000 {
        return None;
    }
    // Compute intervening leap days correctly even if year is negative.
    let la = leap_days(year1);
    let lb = leap_days(year0 as i64);
    let intervening_leap_days: i128 = la as i128 - lb as i128;
    // Compute the desired time without overflowing.
    let years: i128 = year1 as i128 - year0 as i128;
    let days: i128 = 365 * years + yday1 as i128 - yday0 as i128 + intervening_leap_days;
    let hours: i128 = 24 * days + hour1 as i128 - hour0 as i128;
    let minutes: i128 = 60 * hours + min1 as i128 - min0 as i128;
    let seconds: i128 = 60 * minutes + sec1 as i128 - sec0 as i128;
    if seconds < -9_000_000_000_000_000_000 || seconds > 9_000_000_000_000_000_000 {
        return None;
    }
    Some(seconds as i64)
}

/// `long_int_avg()`: the average of A and B, even if A + B would
/// overflow. Round toward positive infinity.
fn long_int_avg(a: i64, b: i64) -> i64 {
    let s: i128 = a as i128 + b as i128;
    // shr (a, 1) + shr (b, 1) + ((a | b) & 1)
    let fa: i128 = if a >= 0 {
        a as i128 / 2
    } else {
        -((-(a as i128) + 1) / 2)
    };
    let fb: i128 = if b >= 0 {
        b as i128 / 2
    } else {
        -((-(b as i128) + 1) / 2)
    };
    let odd: i128 = if a % 2 != 0 || b % 2 != 0 {
        1
    } else {
        0
    };
    let r = fa + fb + odd;
    if s >= 0 && r > i64::MAX as i128 {
        i64::MAX
    } else if r < i64::MIN as i128 || r > i64::MAX as i128 {
        a
    } else {
        r as i64
    }
}

/// `ranged_convert()`: convert `t`; if it is out of range for
/// conversion, adjust it so that it is the nearest in-range value and
/// then convert that. The time that was converted comes back.
fn ranged_convert(z: &mut Tz, local: bool, t: i64) -> (r: Option<(i64, LocalTm)>) {
    if let Some(tm) = tz_convert(z, t, local) {
        return Some((t, tm));
    }
    let mut bad = t;
    let mut ok: i64 = 0;
    let mut oktm: Option<LocalTm> = None;
    // BAD is a known out-of-range value, and OK is a known in-range one.
    // Use binary search to narrow the range between BAD and OK until
    // they differ by 1.
    let mut fuel: u32 = 100;
    while fuel > 0
        decreases fuel,
    {
        fuel -= 1;
        let mid = long_int_avg(ok, bad);
        if mid == ok || mid == bad {
            break ;
        }
        match tz_convert(z, mid, local) {
            Some(tm) => {
                ok = mid;
                oktm = Some(tm);
            },
            None => {
                bad = mid;
            },
        }
    }
    match oktm {
        Some(tm) => Some((ok, tm)),
        None => None,
    }
}

/// `tm_diff()`
fn tm_diff(year: i64, yday: i64, hour: i32, min: i32, sec: i32, tp: &LocalTm) -> (r: Option<i64>) {
    ydhms_diff(year, yday, hour, min, sec, tp.tm.year, tp.yday, tp.tm.hour, tp.tm.min, tp.tm.sec)
}

/// The low 32 bits of `x` as an `int`: what `INT_SUBTRACT_WRAPV` stores
/// into one.
fn wrap_int(x: i128) -> (r: i32)
    requires
        -9_300_000_000_000_000_000 <= x <= 9_300_000_000_000_000_000,
{
    // 2^64 is a multiple of 2^32.
    let u: u128 = (x + 18446744073709551616) as u128;
    let low: u128 = u % 4294967296;
    if low >= 2147483648 {
        (low as i64 - 4294967296) as i32
    } else {
        low as i32
    }
}

/// `__mktime_internal()`: invert `localtime_r()` (`gmtime_r()` where
/// `local` is unset) by probing, starting from the offset that the last
/// call found. `None` is -1 with `EOVERFLOW`; the offset is kept then.
fn mktime_internal(z: &mut Tz, tp: &Tm, local: bool) -> (r: Option<(i64, LocalTm)>) {
    // The maximum number of probes (calls to CONVERT) should be enough
    // to handle any combinations of time zone rule changes, solar time,
    // leap seconds, and oscillations around a spring-forward gap.
    let mut remaining_probes: u32 = 6;
    // Time requested.
    let mut sec = tp.sec;
    let min = tp.min;
    let hour = tp.hour;
    let mday = tp.mday;
    let mon = tp.mon;
    let year_requested = tp.year;
    let isdst = tp.isdst;
    // 1 if the previous probe was DST.
    let mut dst2 = false;
    // Ensure that mon is in range, and set year accordingly.
    let mon_remainder: i64 = (mon % 12) as i64;
    let negative_mon_remainder: i64 = if mon_remainder < 0 {
        1
    } else {
        0
    };
    let mon_years: i64 = (mon / 12) as i64 - negative_mon_remainder;
    let year: i64 = year_requested as i64 + mon_years;
    // Calculate day of year from year, month, and day of month. The
    // result need not be in range.
    let mon_index = mon_remainder + 12 * negative_mon_remainder;
    if mon_index < 0 || mon_index > 11 {
        // not reached
        return None;
    }
    let mon_yday_v: i64 = mon_yday(leapyear(year), mon_index as usize) - 1;
    let yday: i64 = mon_yday_v + mday as i64;
    let off: i64 = if local {
        z.localtime_offset
    } else {
        z.gmtime_offset
    };
    let sec_requested = sec;
    // Handle out-of-range seconds specially, since ydhms_diff assumes
    // every minute has 60 seconds.
    if sec < 0 {
        sec = 0;
    }
    if 59 < sec {
        sec = 59;
    }
    // Invert CONVERT by probing. First assume the same offset as last
    // time.
    let negative_offset_guess: i32 = wrap_int(-(off as i128));
    let t0 = ydhms_diff(year, yday, hour, min, sec, 70, 0, 0, 0, negative_offset_guess)?;
    let mut t = t0;
    let mut t1 = t0;
    let mut t2 = t0;
    let mut tm: LocalTm;
    let mut matched = false;
    // Repeatedly use the error to improve the guess.
    loop
        invariant_except_break
            1 <= remaining_probes <= 6,
        ensures
            true,
        decreases remaining_probes,
    {
        let (tc, c) = ranged_convert(z, local, t)?;
        t = tc;
        tm = c;
        let dt = tm_diff(year, yday, hour, min, sec, &tm)?;
        if dt == 0 {
            matched = true;
            break ;
        }
        if t == t1 && t != t2 && (tm.tm.isdst < 0 || (if isdst < 0 {
            !dst2 || tm.tm.isdst != 0
        } else {
            (isdst != 0) != (tm.tm.isdst != 0)
        })) {
            // We can't possibly find a match, as we are oscillating
            // between two values. The requested time probably falls
            // within a spring-forward gap of size DT. Follow the common
            // practice in this case, which is to return a time that is
            // DT away from the requested time, preferring a time whose
            // tm_isdst differs from the requested value. (If no tm_isdst
            // was requested and only one of the two values has a nonzero
            // tm_isdst, prefer that value.)
            break ;
        }
        remaining_probes -= 1;
        if remaining_probes == 0 {
            return None;
        }
        t1 = t2;
        t2 = t;
        t = t.checked_add(dt)?;
        dst2 = tm.tm.isdst != 0;
    }
    // We have a match. Check whether tm.tm_isdst has the requested
    // value, if any.
    if matched && isdst_differ(isdst, tm.tm.isdst) {
        // tm.tm_isdst has the wrong value. Look for a neighboring time
        // with the right value, and use its UTC offset.
        //
        // Heuristic: probe the adjacent timestamps in both directions,
        // looking for the desired isdst. If none is found within a
        // reasonable duration bound, assume a one-hour DST difference.
        // This should work for all real time zone histories in the tz
        // database.
        //
        // +1 if we wanted standard time but got DST, -1 if the reverse.
        let dst_difference: i64 = (if isdst == 0 {
            1i64
        } else {
            0i64
        }) - (if tm.tm.isdst == 0 {
            1i64
        } else {
            0i64
        });
        // Distance between probes when looking for a DST boundary: the
        // shortest period of DST in tzdata2003a.
        let stride: i64 = 601200;
        // In TZDB 2021e, the longest period of DST (or of non-DST), in
        // which the DST (or adjacent DST) difference is not one hour.
        let duration_max: i64 = 457243209;
        // Search in both directions, so the maximum distance is half
        // the duration; add the stride to avoid off-by-1 problems.
        let delta_bound: i64 = duration_max / 2 + stride;
        let mut found = false;
        // delta = stride, 2 * stride, ... below delta_bound; for each,
        // direction -1 and then 1.
        let mut n: i64 = 0;
        while n < 2 * 381
            invariant
                0 <= n <= 2 * 381,
                stride == 601200,
                delta_bound == 229222804,
            decreases 2 * 381 - n,
        {
            let delta: i64 = stride * (n / 2 + 1);
            let step: i64 = if n % 2 == 0 {
                -delta
            } else {
                delta
            };
            n += 1;
            if delta >= delta_bound {
                break ;
            }
            if let Some(ot0) = t.checked_add(step) {
                let (ot, otm) = ranged_convert(z, local, ot0)?;
                if !isdst_differ(isdst, otm.tm.isdst) {
                    // We found the desired tm_isdst. Extrapolate back
                    // to the desired time.
                    let d = tm_diff(year, yday, hour, min, sec, &otm)?;
                    if let Some(gt) = ot.checked_add(d) {
                        if let Some(c) = tz_convert(z, gt, local) {
                            t = gt;
                            tm = c;
                            found = true;
                            break ;
                        }
                    }
                }
            }
        }
        if !found {
            // No unusual DST offset was found nearby. Assume one-hour
            // DST.
            let hour: i64 = if dst_difference > 0 {
                60 * 60
            } else if dst_difference < 0 {
                -(60 * 60)
            } else {
                0
            };
            t = t.checked_add(hour)?;
            tm = tz_convert(z, t, local)?;
        }
    }
    // offset_found: set *OFFSET to the low-order bits of T - T0 -
    // NEGATIVE_OFFSET_GUESS. This is just a heuristic to speed up the
    // next mktime call.
    let offset: i128 = t as i128 - t0 as i128 - negative_offset_guess as i128;
    let offset: i64 = if offset < i64::MIN as i128 || offset > i64::MAX as i128 {
        // not reached: both times are within a year that fits an int
        0
    } else {
        offset as i64
    };
    if local {
        z.localtime_offset = offset;
    } else {
        z.gmtime_offset = offset;
    }
    if sec_requested != tm.tm.sec {
        // Adjust time to reflect the tm_sec requested, not the
        // normalized value. Also, repair any damage from a false match
        // due to a leap second.
        let mut sec_adjustment: i64 = if sec == 0 && tm.tm.sec == 60 {
            1
        } else {
            0
        };
        sec_adjustment = sec_adjustment - sec as i64;
        sec_adjustment = sec_adjustment + sec_requested as i64;
        t = t.checked_add(sec_adjustment)?;
        tm = tz_convert(z, t, local)?;
    }
    Some((t, tm))
}

/// `mktime()`: the time of the fields in `tp`, of which only the day of
/// the week is not read, and the fields put right. `None` is -1 with
/// `EOVERFLOW`, which leaves the caller's fields alone.
pub fn mktime(z: &mut Tz, tp: &Tm) -> (r: Option<(i64, LocalTm)>) {
    mktime_internal(z, tp, true)
}

/// `timegm()`. It clears `tm_isdst` in the caller's fields also where it
/// fails.
pub fn timegm(z: &mut Tz, tp: &Tm) -> (r: Option<(i64, LocalTm)>) {
    let mut t = *tp;
    t.isdst = 0;
    mktime_internal(z, &t, false)
}

/// The calls of the C library that turn times into fields and back, for
/// code that makes them one after the other. What they answer depends on
/// the calls before, and `mktime()` reads `TZ` and the file of the local
/// zone again each time (it starts with `tzset()`), which is I/O and up to
/// the implementation. Nothing is promised about the answers: who uses
/// this checks what it needs of them.
pub trait CTime {
    /// `mktime()`: the time and the fields put right, `None` for -1 with
    /// `EOVERFLOW`.
    fn mktime(&mut self, tm: &Tm) -> (r: Option<(i64, LocalTm)>);

    /// `timegm()`
    fn timegm(&mut self, tm: &Tm) -> (r: Option<(i64, LocalTm)>);

    /// `localtime_r()`
    fn localtime(&mut self, t: i64) -> (r: Option<LocalTm>);

    /// `gmtime_r()`
    fn gmtime(&mut self, t: i64) -> (r: Option<LocalTm>);

    /// Whether the zone in use has leap seconds. `gmtime_r()` and
    /// `timegm()` are the plain ones of [`crate::civil`] where it has not.
    fn has_leaps(&mut self) -> bool;

    /// The answer cannot be the C library's.
    fn set_unsupported(&mut self, why: Undefined);
}

/// The C library while neither `TZ` nor the file of its zone changes.
impl CTime for Tz {
    fn mktime(&mut self, tm: &Tm) -> (r: Option<(i64, LocalTm)>) {
        mktime(self, tm)
    }

    fn timegm(&mut self, tm: &Tm) -> (r: Option<(i64, LocalTm)>) {
        timegm(self, tm)
    }

    fn localtime(&mut self, t: i64) -> (r: Option<LocalTm>) {
        localtime(self, t)
    }

    fn gmtime(&mut self, t: i64) -> (r: Option<LocalTm>) {
        gmtime(self, t)
    }

    fn has_leaps(&mut self) -> bool {
        self.leaps.len() > 0
    }

    fn set_unsupported(&mut self, why: Undefined) {
        self.unsupported = Some(why);
    }
}

} // verus!
