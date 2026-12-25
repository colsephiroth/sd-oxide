// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for calendar expressions: each expression goes
//! through `systemd-analyze calendar` of a systemd v263 build and through
//! `sd_unit_file::calendar`. Compared are whether it parses and with which
//! error, the normalized form, the warning about a day of the week that
//! contradicts a fixed date, and the next elapses after a base time
//! (to the second, which is what `systemd-analyze` prints; several in a
//! row, each from the one before, so that a wrong fraction of a second
//! shows as a wrong second later).
//!
//! Both sides run with the same `TZ`, one of [`TZS`]: UTC, zones with and
//! without daylight saving time, with offsets that are not whole hours,
//! and `TZ` strings with rules and without. The system ships no zone with
//! leap seconds, so one case in five runs instead under a generated
//! leap-second zone file (`common::leap_zone_files`), which both sides read
//! from the same path, to exercise the leap-second branch of the
//! conversions. Our side
//! keeps one [`Clock`] per case, as the oracle has one C library per
//! process, so the state `mktime()` carries from one call to the next is
//! compared too. The times are compared as `systemd-analyze` prints them
//! without the name of the zone, which is `format_timestamp()`'s and
//! compared in `time_differential.rs`: the line `(in UTC)` where it prints
//! one (where it takes local time not to be UTC), the local time
//! otherwise.
//!
//! The expressions are those of upstream's own test
//! (`src/test/test-calendarspec.c`), the examples of systemd.time(7), and
//! generated ones: well-formed expressions of random parts, the same with
//! bytes changed, and strings of random pieces.
//!
//! The test also plants six kinds of bugs in our result and expects each
//! to be noticed, and two in the computation (local time taken for UTC,
//! the zone an expression names ignored), which show wherever the zone
//! matters.
//!
//! Environment:
//! - `SD_ORACLE_ANALYZE`: `systemd-analyze` of the v263 build. The test is
//!   skipped when it is unset.
//! - `SD_ORACLE_CASES`: generated cases (default 6000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::calendar;
use sd_unit_file::localtime::Clock;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

/// Elapses asked for per expression.
const ITERATIONS: usize = 5;

struct Case {
    input: Vec<u8>,
    /// Microseconds since the epoch.
    base: u64,
    /// `$TZ`: one of [`TZS`], or the absolute path of a generated
    /// leap-second zone file.
    tz: String,
}

/// What either side makes of a case.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Outcome {
    /// The message of the errno value.
    ParseError(String),
    Parsed {
        normalized: String,
        /// The day of the week of the date, where the warning says that the
        /// expression names another one and never elapses.
        conflict: Option<String>,
        /// `None` where our side does not compute it (glibc's behaviour is
        /// undefined, which it is for no case here).
        next: Option<Next>,
    },
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Next {
    /// The elapses, as `systemd-analyze` prints them; none is `never`.
    At(Vec<String>),
    Error(String),
}

fn strerror(e: i32) -> String {
    match e {
        calendar::ENOENT => "No such file or directory".to_owned(),
        22 => "Invalid argument".to_owned(),
        34 => "Numerical result out of range".to_owned(),
        calendar::EDEADLK => "Resource deadlock avoided".to_owned(),
        calendar::ENOBUFS => "No buffer space available".to_owned(),
        _ => format!("errno {e}"),
    }
}

/// `Thu 2026-01-29 12:00:00`, in UTC as `gmtime_r()` has it or in local
/// time. The clock is a copy: upstream formats after everything else.
fn timestamp(clock: &Clock, usec: u64, utc: bool) -> String {
    let mut clock = clock.clone();
    let secs = (usec / 1_000_000) as i64;
    let l = if utc { clock.gmtime(secs) } else { clock.localtime(secs) }.expect("a time within range");
    let tm = l.tm;
    format!(
        "{} {:04}-{:02}-{:02} {:02}:{:02}:{:02}",
        ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"][tm.wday as usize],
        tm.year + 1900,
        tm.mon + 1,
        tm.mday,
        tm.hour,
        tm.min,
        tm.sec
    )
}

/// `utc_lines`: for each elapse, whether the oracle printed an `(in UTC)`
/// line with it. That is `in_utc_timezone()` of `systemd-analyze`, which
/// is not ported: it reads `timezone` and `daylight`, and those follow
/// the last time the C library converted (Africa/Casablanca has months
/// without an offset).
fn ours(case: &Case, utc_lines: &[bool], bug: Option<Bug>) -> Outcome {
    let mut clock = Clock::new(Some(case.tz.as_bytes()), None);
    let zone = clock.local_zone();
    let mut spec = match calendar::from_string(&case.input, &zone, &mut clock) {
        Ok(s) => s,
        Err(e) => return Outcome::ParseError(strerror(e)),
    };
    let zone = clock.local_zone();
    let normalized = String::from_utf8_lossy(&calendar::calendar_spec_to_string(&spec, &zone)).into_owned();
    let conflict = calendar::calendar_spec_weekday_conflicts(&spec)
        .map(|d| ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"][d as usize].to_owned());
    match bug {
        // Local time taken for UTC.
        Some(Bug::AsUtc) => {
            spec.utc = true;
            spec.timezone = None;
        }
        // The zone the expression names, or says the daylight saving
        // time of, ignored.
        Some(Bug::NoZone) => {
            spec.timezone = None;
            spec.dst = -1;
        }
        None => {}
    }
    let mut at = Vec::new();
    let mut n = case.base;
    for i in 0..ITERATIONS {
        match calendar::calendar_spec_next_usec(&spec, n, &mut clock) {
            calendar::Next::At(next) => {
                at.push(timestamp(&clock, next, utc_lines.get(i).copied().unwrap_or(false)));
                n = next;
            }
            calendar::Next::Err(calendar::ENOENT) => break,
            calendar::Next::Err(e) => {
                return Outcome::Parsed { normalized, conflict, next: Some(Next::Error(strerror(e))) }
            }
            calendar::Next::Unsupported => return Outcome::Parsed { normalized, conflict, next: None },
        }
    }
    Outcome::Parsed { normalized, conflict, next: Some(Next::At(at)) }
}

/// A bug planted in the computation, not in its result.
#[derive(Clone, Copy)]
enum Bug {
    AsUtc,
    NoZone,
}

/// The text after the last `: ` of an error message.
fn message(stderr: &str, prefix: &str) -> Option<String> {
    let line = stderr.lines().find(|l| l.starts_with(prefix))?;
    Some(line.rsplit_once(": ")?.1.to_owned())
}

/// The oracle's result, and for each elapse whether it is the one of an
/// `(in UTC)` line.
fn theirs(analyze: &str, case: &Case) -> (Outcome, Vec<bool>) {
    let out = Command::new(analyze)
        .env("TZ", &case.tz)
        .env("SYSTEMD_COLORS", "0")
        .env("SYSTEMD_LOG_LEVEL", "warning")
        .arg("calendar")
        .arg(format!("--base-time=@{}.{:06}", case.base / 1_000_000, case.base % 1_000_000))
        .arg(format!("--iterations={ITERATIONS}"))
        .arg("--")
        .arg(OsStr::from_bytes(&case.input))
        .output()
        .unwrap_or_else(|e| panic!("cannot run oracle {analyze}: {e}"));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if let Some(m) = message(&stderr, "Failed to parse calendar specification") {
        return (Outcome::ParseError(m), Vec::new());
    }
    // Without the name of the zone.
    let time = |v: &str| v.rsplit_once(' ').map_or(v, |x| x.0).to_owned();
    let mut normalized = None;
    let mut at = Vec::new();
    let mut utc_lines = Vec::new();
    for line in stdout.lines() {
        let line = line.trim_start();
        if let Some(v) = line.strip_prefix("Normalized form: ") {
            normalized = Some(v.to_owned());
        } else if let Some(v) = line.strip_prefix("Next elapse: ") {
            if v != "never" {
                at.push(time(v));
                utc_lines.push(false);
            }
        } else if line.starts_with("Iteration #") {
            at.push(time(line.split_once(": ").expect("an iteration with a time").1));
            utc_lines.push(false);
        } else if let Some(v) = line.strip_prefix("(in UTC): ") {
            // In place of the local time before it.
            at.pop();
            utc_lines.pop();
            at.push(time(v));
            utc_lines.push(true);
        }
    }
    let normalized = normalized
        .unwrap_or_else(|| panic!("no normalized form for {:?}:\n{stdout}\n{stderr}", String::from_utf8_lossy(&case.input)));
    let next = match message(&stderr, "Failed to determine next elapse") {
        Some(m) => Next::Error(m),
        None => Next::At(at),
    };
    // "... (which is a Tue), so this timer will never elapse."
    let conflict = stderr
        .lines()
        .find(|l| l.starts_with("Weekday constraint does not match the fixed date"))
        .and_then(|l| Some(l.split_once("(which is a ")?.1.split_once(')')?.0.to_owned()));
    (Outcome::Parsed { normalized, conflict, next: Some(next) }, utc_lines)
}

/// `None` where the two agree, as far as ours goes.
fn compare(case: &Case, ours: &Outcome, theirs: &Outcome) -> Option<String> {
    let same = match (ours, theirs) {
        (
            Outcome::Parsed { normalized: a, conflict: c, next: None },
            Outcome::Parsed { normalized: b, conflict: d, .. },
        ) => a == b && c == d,
        (a, b) => a == b,
    };
    (!same).then(|| {
        format!(
            "TZ={:?} {:?} after {}:\n  ours   {ours:?}\n  theirs {theirs:?}",
            case.tz,
            String::from_utf8_lossy(&case.input),
            case.base
        )
    })
}

// ---------------------------------------------------------------------------
// Cases.
// ---------------------------------------------------------------------------

/// Every string literal of upstream's test, whatever it is used for there:
/// the expressions it expects to parse and those it expects to fail.
fn upstream_test_strings() -> Vec<Vec<u8>> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../src/test/test-calendarspec.c");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut out = Vec::new();
    let mut rest = text.as_str();
    while let Some(start) = rest.find('"') {
        let body = &rest[start + 1..];
        let Some(end) = body.find('"') else { break };
        let s = &body[..end];
        if !s.is_empty() && !s.contains('\\') && !s.contains('%') {
            out.push(s.as_bytes().to_vec());
        }
        rest = &body[end + 1..];
    }
    assert!(out.len() > 100, "found only {} strings in {}", out.len(), path.display());
    out
}

const MAN_PAGE: &[&str] = &[
    "Sat,Thu,Mon..Wed,Sat..Sun",
    "Mon,Sun 12-*-* 2,1:23",
    "Wed *-1",
    "Wed..Wed,Wed *-1",
    "Wed, 17:48",
    "Wed..Sat,Tue 12-10-15 1:2:3",
    "*-*-7 0:0:0",
    "10-15",
    "monday *-12-* 17:00",
    "Mon,Fri *-*-3,1,2 *:30:45",
    "12,14,13,12:20,10,30",
    "12..14:10,20,30",
    "mon,fri *-1/2-1,3 *:30:45",
    "03-05 08:05:40",
    "08:05:40",
    "05:40",
    "Sat,Sun 12-05 08:05:40",
    "Sat,Sun 08:05:40",
    "2003-03-05 05:40",
    "05:40:23.4200004/3.1700005",
    "2003-02..04-05",
    "2003-03-05 05:40 UTC",
    "2003-03-05",
    "03-05",
    "hourly",
    "daily",
    "daily UTC",
    "monthly",
    "weekly",
    "weekly Pacific/Auckland",
    "yearly",
    "annually",
    "*:2/3",
    "minutely",
    "quarterly",
    "semiannually",
    "*-*~1",
    "Mon *-05~07/1",
    "*-02~3..5",
    "@1493187147",
    "@1493187147 UTC",
    "@0",
    "@-1",
    "@ 12",
    "@+12",
    "@18446744073709551615",
    "@18446744073709551616",
    "@99999999999999",
];

const DAYS: &[&str] = &[
    "Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun", "monday", "TUESDAY", "wednesday", "Thursday", "friday",
    "saturday", "sunday", "mon", "sun", "Mond", "Su",
];

const ZONES: &[&str] = &[
    "", "", "", "", "", "", "", "", "", " UTC", " utc", " Europe/Berlin", " Asia/Tokyo", " America/New_York", " Foo/Bar",
    " UTC UTC", " CET", " GMT", "UTC", " CEST", " EST", " EDT", " IST", " NZDT", " Australia/Lord_Howe", " cet",
];

/// The values of `TZ` the cases run with: half of them UTC, then zones
/// north and south of the equator, with half hours, with a summer time
/// of half an hour, with a winter time (Dublin), a name
/// that is not a zone (UTC then), and strings with rules.
const TZS: &[&str] = &[
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "UTC",
    "Europe/Berlin",
    "Europe/Berlin",
    "America/New_York",
    "America/New_York",
    "Asia/Kolkata",
    "Australia/Lord_Howe",
    "America/St_Johns",
    "Pacific/Auckland",
    "Europe/Dublin",
    "Africa/Casablanca",
    "Asia/Tokyo",
    "Europe/Lisbon",
    "America/Sao_Paulo",
    "GMT",
    "Foo/Bar",
    "",
    ":Europe/London",
    "CET-1CEST,M3.5.0,M10.5.0/3",
    // No rules: those of the file posixrules, set up again by each mktime().
    "CET-1CEST",
    "FOO3BAR",
    "EST5EDT,M3.2.0,M11.1.0",
    "<+0330>-3:30",
    "AEST-10AEDT,M10.1.0,M4.1.0/3",
    "XXX3YYY,J60/0,J300/25",
];

/// A value of a field that runs from `min` to `max`, as a number and as
/// text; now and then one outside the field, or spelled with a zero in
/// front.
fn number(rng: &mut Rng, min: u64, max: u64) -> (u64, String) {
    let v = match rng.below(150) {
        0 => rng.next() % 100_000,
        1 => max + 1 + rng.next() % 3,
        2 => min.saturating_sub(1),
        _ => min + rng.next() % (max - min + 1),
    };
    (v, if rng.below(8) == 0 { format!("0{v}") } else { v.to_string() })
}

fn fraction(rng: &mut Rng) -> String {
    match rng.below(6) {
        0 => format!(".{}", rng.below(1000)),
        1 => format!(".{:07}", rng.below(10_000_000)),
        _ => String::new(),
    }
}

/// One chain: `*`, or components with ranges and repetitions, mostly
/// ranges that rise and steps that fit.
fn chain(rng: &mut Rng, min: u64, max: u64, usec: bool) -> String {
    if rng.below(4) == 0 {
        return "*".to_owned();
    }
    let mut out = String::new();
    for i in 0..=rng.below(8).saturating_sub(4) {
        if i > 0 {
            out.push(',');
        }
        let (a, text) = number(rng, min, max);
        out.push_str(&text);
        if usec {
            out.push_str(&fraction(rng));
        }
        let mut span = max.saturating_sub(a);
        if rng.below(4) == 0 {
            let (b, text) = if rng.below(10) == 0 || a >= max { number(rng, min, max) } else { number(rng, a, max) };
            out.push_str("..");
            out.push_str(&text);
            if usec {
                out.push_str(&fraction(rng));
            }
            span = b.saturating_sub(a);
        }
        if rng.below(4) == 0 {
            let step = if rng.below(10) == 0 { rng.next() % 70 } else { 1 + rng.next() % (span.max(1)) };
            out.push('/');
            out.push_str(&step.to_string());
            if usec {
                out.push_str(&fraction(rng));
            }
        }
    }
    out
}

fn weekdays(rng: &mut Rng) -> String {
    let mut out = String::new();
    for i in 0..=rng.below(3) {
        if i > 0 {
            out.push_str(rng.pick(&[",", ",", "..", "-"]));
        }
        out.push_str(rng.pick(DAYS));
    }
    out.push_str(rng.pick(&[" ", " ", "  ", ", ", ""]));
    out
}

/// An expression of the documented shape, mostly.
fn well_formed(rng: &mut Rng) -> String {
    let mut out = String::new();
    // A day of the week and one date, which agree one time in seven.
    if rng.below(12) == 0 {
        return format!(
            "{} {}-{}-{}{}",
            rng.pick(&["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun", "Mon,Wed", "Sat..Sun"]),
            1970 + rng.below(230),
            1 + rng.below(12),
            1 + rng.below(31),
            rng.pick(&["", "", " 12:00", " UTC", " Europe/Berlin"]),
        );
    }
    if rng.below(3) == 0 {
        out.push_str(&weekdays(rng));
    }
    let date = rng.below(4);
    if date >= 2 {
        if date == 3 {
            let year = match rng.below(6) {
                0 => chain(rng, 0, 99, false),
                1 => "*".to_owned(),
                _ => chain(rng, 1970, 2199, false),
            };
            out.push_str(&year);
            out.push('-');
        }
        out.push_str(&chain(rng, 1, 12, false));
        if rng.below(4) == 0 {
            out.push('~');
            out.push_str(&chain(rng, 1, 28, false));
        } else {
            out.push('-');
            out.push_str(&chain(rng, 1, 31, false));
        }
    }
    if date < 2 || rng.below(2) == 0 {
        if date >= 2 {
            out.push(' ');
        }
        out.push_str(&chain(rng, 0, 23, false));
        out.push(':');
        out.push_str(&chain(rng, 0, 59, false));
        if rng.below(2) == 0 {
            out.push(':');
            out.push_str(&chain(rng, 0, 59, true));
        }
    }
    out.push_str(rng.pick(ZONES));
    out
}

const PIECES: &[&str] = &[
    "*", "*", "-", "-", "~", ":", ":", " ", " ", ",", "..", ".", "/", "0", "1", "2", "7", "12", "28", "29", "30", "31",
    "59", "60", "70", "99", "100", "1970", "2026", "2199", "2200", "0.5", ".25", "1.9999995", "Mon", "Fri", "Sun",
    "daily", "weekly", "hourly", "minutely", "monthly", "yearly", "annually", "anually", "quarterly", "biannually",
    "bi-annually", "semiannually", "semi-annually", "DAILY", "UTC", " UTC", " Europe/Berlin", "@", "@1700000000",
    "2147483647", "2147483648", "4294967296", "18446744073709551615", "99999999999999999999", "\t", "+", "x",
    "\u{e4}",
];

fn pieces(rng: &mut Rng) -> String {
    (0..1 + rng.below(8)).map(|_| rng.pick(PIECES)).collect()
}

fn mutate(rng: &mut Rng, s: &str) -> Vec<u8> {
    let mut b = s.as_bytes().to_vec();
    for _ in 0..1 + rng.below(2) {
        let c = *rng.pick(&[b"*", b"-", b"~", b":", b",", b".", b"/", b" ", b"0", b"9", b"M", b"@"]);
        if b.is_empty() || rng.below(3) == 0 {
            let at = rng.below(b.len() + 1);
            b.insert(at, c[0]);
        } else if rng.below(2) == 0 {
            let at = rng.below(b.len());
            b[at] = c[0];
        } else {
            let at = rng.below(b.len());
            b.remove(at);
        }
    }
    b
}

/// A chain longer than upstream allows, and the longest it allows.
fn long_chains() -> Vec<Vec<u8>> {
    [240, 241, 242, 300]
        .iter()
        .map(|n| {
            let list: Vec<String> = (0..*n).map(|i| (i % 60).to_string()).collect();
            format!("*:{}", list.join(",")).into_bytes()
        })
        .collect()
}

fn base_time(rng: &mut Rng) -> u64 {
    const DAY: u64 = 86_400_000_000;
    match rng.below(11) {
        // 2026-01-01 00:00:00 UTC
        0 => 1_767_225_600_000_000,
        // The end of February of a leap year and of another year.
        1 => 1_709_164_800_000_000 + rng.next() % (2 * DAY),
        2 => 1_772_236_800_000_000 + rng.next() % (2 * DAY),
        // The last years upstream goes to.
        3 => 7_258_118_400_000_000 - rng.next() % (400 * DAY),
        // Around the days of 2026 on which clocks change somewhere:
        // 8 and 29 March, 5 April, 27 September, 4 and 25 October,
        // 1 November.
        6 | 7 => {
            const CHANGES: &[u64] =
                &[1_772_928_000, 1_774_742_400, 1_775_347_200, 1_790_467_200, 1_791_072_000, 1_792_886_400, 1_793_491_200];
            let day = CHANGES[rng.below(CHANGES.len())];
            (day - 86_400) * 1_000_000 + rng.next() % (2 * DAY)
        }
        4 => rng.next() % 1_000_000,
        5 => (rng.next() % 4_102_444_800) * 1_000_000 + 999_999,
        _ => rng.next() % 4_102_444_800_000_000,
    }
}

/// `leaps`: absolute paths of generated leap-second zone files. One case
/// in five runs under one of them (both the oracle and our side point `TZ`
/// at the same file), so the leap-second branch of `mktime_or_timegm_usec()`
/// and `localtime_or_gmtime_usec_zone()` is exercised; the rest run under
/// [`TZS`].
fn cases(n: usize, seed: u64, leaps: &[String]) -> Vec<Case> {
    let mut rng = Rng(seed);
    let mut inputs: Vec<Vec<u8>> = upstream_test_strings();
    inputs.extend(MAN_PAGE.iter().map(|s| s.as_bytes().to_vec()));
    inputs.extend(long_chains());
    for i in 0..n {
        inputs.push(match i % 8 {
            0..=4 => well_formed(&mut rng).into_bytes(),
            5 | 6 => {
                let s = well_formed(&mut rng);
                mutate(&mut rng, &s)
            }
            _ => pieces(&mut rng).into_bytes(),
        });
    }
    inputs
        .into_iter()
        // An argument cannot hold a NUL, and the table of systemd-analyze
        // puts a line break of the expression into its output.
        .filter(|i| !i.contains(&0) && !i.contains(&b'\n'))
        .map(|input| {
            let base = base_time(&mut rng);
            let tz = if !leaps.is_empty() && rng.below(5) == 0 {
                leaps[rng.below(leaps.len())].clone()
            } else {
                (*rng.pick(TZS)).to_owned()
            };
            Case { input, base, tz }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Planted bugs.
// ---------------------------------------------------------------------------

/// Our result with one thing wrong, or `None` where this result has no
/// place for that bug.
fn plant(bug: usize, o: &Outcome) -> Option<Outcome> {
    match (bug, o) {
        // Another error.
        (0, Outcome::ParseError(m)) => {
            Some(Outcome::ParseError(if m == "Invalid argument" { strerror(34) } else { strerror(22) }))
        }
        // An error where there is none.
        (1, Outcome::Parsed { .. }) => Some(Outcome::ParseError(strerror(22))),
        // A chain that is not sorted: the first two of a list swapped.
        (2, Outcome::Parsed { normalized, conflict, next }) => {
            let comma = normalized.find(',')?;
            let b = normalized.as_bytes();
            let digit = |i: usize| b.get(i).is_some_and(u8::is_ascii_digit);
            if !(comma >= 2 && digit(comma - 2) && digit(comma - 1) && digit(comma + 1) && digit(comma + 2)) {
                return None;
            }
            let mut swapped = b.to_vec();
            swapped.swap(comma - 2, comma + 1);
            swapped.swap(comma - 1, comma + 2);
            if swapped == b {
                return None;
            }
            Some(Outcome::Parsed {
                normalized: String::from_utf8(swapped).ok()?,
                conflict: conflict.clone(),
                next: next.clone(),
            })
        }
        // An elapse too many.
        (3, Outcome::Parsed { normalized, conflict, next: Some(Next::At(at)) }) if at.len() < ITERATIONS => {
            let mut at = at.clone();
            at.push("Thu 2026-01-01 00:00:00".to_owned());
            Some(Outcome::Parsed { normalized: normalized.clone(), conflict: conflict.clone(), next: Some(Next::At(at)) })
        }
        // The second elapse again in place of the third.
        (4, Outcome::Parsed { normalized, conflict, next: Some(Next::At(at)) }) if at.len() >= 3 && at[1] != at[2] => {
            let mut at = at.clone();
            at[2] = at[1].clone();
            Some(Outcome::Parsed { normalized: normalized.clone(), conflict: conflict.clone(), next: Some(Next::At(at)) })
        }
        // The warning about a day of the week that contradicts the date,
        // dropped or made up.
        (5, Outcome::Parsed { normalized, conflict, next }) if conflict.is_some() || normalized.starts_with("Mon ") => {
            let conflict = if conflict.is_some() { None } else { Some("Tue".to_owned()) };
            Some(Outcome::Parsed { normalized: normalized.clone(), conflict, next: next.clone() })
        }
        _ => None,
    }
}

const BUGS: usize = 8;

#[test]
fn calendar_matches_upstream() {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing calendar expressions");
        return;
    }
    let Ok(analyze) = std::env::var("SD_ORACLE_ANALYZE") else {
        eprintln!("SD_ORACLE_ANALYZE not set, not comparing calendar expressions");
        return;
    };
    let version = Command::new(&analyze)
        .arg("--version")
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).lines().next().unwrap_or("").to_owned())
        .unwrap_or_else(|e| panic!("cannot run oracle {analyze}: {e}"));
    eprintln!("oracle: {analyze}: {version}");
    let n = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(6000);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    // Leap-second zones the system does not ship: generated here, and read
    // by both the oracle and our side from the same files.
    let (leap_dir, leaps) = common::leap_zone_files(seed, 8);
    let cases = cases(n, seed, &leaps);
    let leap_cases = cases.iter().filter(|c| leaps.iter().any(|z| z == &c.tz)).count();

    // Each case: the difference if there is one, what we made of it, and
    // which planted bugs the comparison noticed.
    let results: Vec<(Option<String>, Outcome, [Option<bool>; BUGS])> = {
        let rows = parallel(&cases, |case| {
            let (b, utc_lines) = theirs(&analyze, case);
            let a = ours(case, &utc_lines, None);
            let mut noticed = [None; BUGS];
            for (bug, slot) in noticed.iter_mut().enumerate() {
                let wrong = match bug {
                    6 => Some(ours(case, &utc_lines, Some(Bug::AsUtc))),
                    7 => Some(ours(case, &utc_lines, Some(Bug::NoZone))),
                    _ => plant(bug, &a),
                };
                if let Some(wrong) = wrong {
                    *slot = Some(compare(case, &wrong, &b).is_some());
                }
            }
            // parallel() collects strings; carry the rest in one.
            Some(format!(
                "{}\u{1}{}\u{1}{}",
                compare(case, &a, &b).unwrap_or_default(),
                match &a {
                    Outcome::ParseError(_) => "error",
                    Outcome::Parsed { next: None, .. } => "zone",
                    Outcome::Parsed { next: Some(Next::At(at)), .. } if at.is_empty() => "never",
                    Outcome::Parsed { .. } => "next",
                },
                noticed.iter().map(|n| match n {
                    None => '-',
                    Some(true) => 'y',
                    Some(false) => 'n',
                }).collect::<String>()
            ))
        });
        rows.iter()
            .map(|r| {
                let mut f = r.split('\u{1}');
                let (diff, kind, noticed) = (f.next().unwrap(), f.next().unwrap(), f.next().unwrap());
                let mut flags = [None; BUGS];
                for (slot, c) in flags.iter_mut().zip(noticed.chars()) {
                    *slot = match c {
                        'y' => Some(true),
                        'n' => Some(false),
                        _ => None,
                    };
                }
                let outcome = match kind {
                    "error" => Outcome::ParseError(String::new()),
                    "zone" => Outcome::Parsed { normalized: String::new(), conflict: None, next: None },
                    "never" => {
                        Outcome::Parsed { normalized: String::new(), conflict: None, next: Some(Next::At(Vec::new())) }
                    }
                    _ => Outcome::Parsed {
                        normalized: String::new(),
                        conflict: None,
                        next: Some(Next::At(vec![String::new()])),
                    },
                };
                ((!diff.is_empty()).then(|| diff.to_owned()), outcome, flags)
            })
            .collect()
    };

    let _ = std::fs::remove_dir_all(&leap_dir);
    let count = |f: &dyn Fn(&Outcome) -> bool| results.iter().filter(|r| f(&r.1)).count();
    eprintln!("{leap_cases} of {} expressions ran under a generated leap-second zone", results.len());
    eprintln!(
        "{} expressions: {} rejected, {} with elapses, {} that never elapse, {} in a state of the time zone code that glibc leaves undefined (normalized form only)",
        results.len(),
        count(&|o| matches!(o, Outcome::ParseError(_))),
        count(&|o| matches!(o, Outcome::Parsed { next: Some(Next::At(at)), .. } if !at.is_empty())),
        count(&|o| matches!(o, Outcome::Parsed { next: Some(Next::At(at)), .. } if at.is_empty())),
        count(&|o| matches!(o, Outcome::Parsed { next: None, .. })),
    );
    assert_eq!(count(&|o| matches!(o, Outcome::Parsed { next: None, .. })), 0, "no value of TZ here is undefined in glibc");
    let failures: Vec<String> = results.iter().filter_map(|r| r.0.clone()).collect();
    report("cases", cases.len(), &failures, &version);
    for bug in 0..BUGS {
        let planted = results.iter().filter(|r| r.2[bug].is_some()).count();
        let noticed = results.iter().filter(|r| r.2[bug] == Some(true)).count();
        eprintln!("planted bug {bug}: noticed in {noticed} of {planted} expressions");
        assert!(planted > 0, "planted bug {bug} fits no expression");
        if bug >= 6 {
            // A bug in the computation shows only where local time is
            // not UTC, or the expression names a zone.
            assert!(noticed > planted / 20, "planted bug {bug} went unnoticed");
        } else {
            assert_eq!(noticed, planted, "planted bug {bug} went unnoticed");
        }
    }
}
