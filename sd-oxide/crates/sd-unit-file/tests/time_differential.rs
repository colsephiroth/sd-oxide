// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for time spans and timestamps: generated cases go
//! through `format_timespan()`, `parse_time()`, `format_timestamp_style()`,
//! `format_timestamp_relative_full()` and `parse_timestamp()` of a systemd
//! v263 build (`tools/oracle/time-oracle.c`) and through ours.
//!
//! The cases are dealt out to the values of `TZ` in [`TZS`], one oracle
//! process for each: UTC, zones with and without daylight saving time,
//! and `TZ` strings, plus a few generated leap-second zone files
//! (`common::leap_zone_files`), which the system does not ship and which
//! both the oracle and our side read from the same path, to exercise the
//! leap-second branch of the conversions. Our side keeps a [`Clock`] per process and gives it
//! every call in the oracle's order, so that the state the C library
//! carries from one call to the next (the offset `mktime()` starts its
//! search from, `tzname[]`) is compared too.
//!
//! A timestamp may depend on the time it is read at ("now", "today",
//! "16:34"). The oracle reads its own clock, so such a case is compared
//! with our result for the time just before the oracle started and for the
//! time just after it ended: every form grows with the clock, so upstream's
//! result has to lie between the two.
//!
//! `format_timestamp_relative_full()` reads the clock twice, once in the
//! oracle and once in the function. The spans asked for are whole seconds
//! and a half, of a second or more, so the microseconds in between change
//! nothing; the forms for less than a second are left to the unit tests.
//!
//! Inputs for `parse_timestamp()`: the string literals of
//! `src/test/test-time-util.c`, generated timestamps of well-formed parts,
//! the same with bytes changed, and relative forms.
//!
//! The test also plants six kinds of bugs in our result and expects each
//! to be noticed.
//!
//! Environment:
//! - `SD_ORACLE_TIME`: the oracle binary, built with
//!   `tools/oracle/build-time-oracle.sh`. When it is unset the test builds
//!   one from the v263 build `SD_ORACLE_LIBSYSTEMD` names, and is skipped
//!   when that is unset too.
//! - `SD_ORACLE_CASES`: cases per function (default 20000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{built_oracle, report, Rng};
use sd_unit_file::localtime::Clock;
use sd_unit_file::parse::parse_time;
use sd_unit_file::timestamp::{
    format_timespan, format_timestamp_relative, format_timestamp_style, parse_timestamp, Parsed, TimestampStyle,
};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

const BUGS: usize = 6;

/// What our side answers where glibc's behaviour is undefined, which it
/// is for no case here.
const UNSUPPORTED: &str = "unsupported";

/// The values of `TZ`, one oracle process each: UTC three times, zones
/// north and south of the equator, with half hours, with a summer time of
/// half an hour, with a winter time (Dublin), with months without an
/// offset (Casablanca), a name that is no zone (UTC then), strings with
/// rules, and strings that name daylight saving time without rules, which
/// come from the file `posixrules`, set up again by each `mktime()`.
const TZS: &[&str] = &[
    "UTC",
    "Europe/Berlin",
    "UTC",
    "America/New_York",
    "Asia/Kolkata",
    "Australia/Lord_Howe",
    "UTC",
    "Europe/Dublin",
    "Africa/Casablanca",
    "CET-1CEST,M3.5.0,M10.5.0/3",
    "<+0330>-3:30",
    "Foo/Bar",
    "Pacific/Auckland",
    "",
    "CET-1CEST",
    "FOO3BAR",
];

enum Case {
    Span { t: u64, accuracy: u64 },
    ParseTime { unit: u64, input: Vec<u8> },
    Style { style: usize, size: usize, t: u64 },
    Relative { ago: bool, implicit_left: bool, delta: u64 },
    Timestamp { input: Vec<u8> },
}

fn hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".to_owned();
    }
    b.iter().fold(String::new(), |mut s, c| {
        let _ = write!(s, "{c:02x}");
        s
    })
}

fn style_of(n: usize) -> TimestampStyle {
    [
        TimestampStyle::Pretty,
        TimestampStyle::Us,
        TimestampStyle::Utc,
        TimestampStyle::UsUtc,
        TimestampStyle::Unix,
        TimestampStyle::Date,
    ][n]
}

fn text(v: Option<Vec<u8>>) -> String {
    match v {
        Some(v) => format!("ok {}", String::from_utf8_lossy(&v)),
        None => "null".to_owned(),
    }
}

fn number(r: Result<u64, i32>) -> String {
    match r {
        Ok(v) => format!("ok {v}"),
        Err(e) => format!("err {e}"),
    }
}

fn parsed(r: Parsed) -> String {
    match r {
        Parsed::At(v) => format!("ok {v}"),
        Parsed::Err(e) => format!("err {e}"),
        Parsed::Unsupported => UNSUPPORTED.to_owned(),
    }
}

impl Case {
    fn line(&self) -> String {
        match self {
            Case::Span { t, accuracy } => format!("S {t} {accuracy}\n"),
            Case::ParseTime { unit, input } => format!("P {unit} {}\n", hex(input)),
            Case::Style { style, size, t } => format!("F {style} {size} {t}\n"),
            Case::Relative { ago, implicit_left, delta } => {
                format!("R {} {} {delta}\n", if *ago { '-' } else { '+' }, u8::from(*implicit_left))
            }
            Case::Timestamp { input } => format!("T {}\n", hex(input)),
        }
    }

    fn show(&self) -> String {
        match self {
            Case::ParseTime { unit, input } => format!("parse_time({:?}, {unit})", String::from_utf8_lossy(input)),
            Case::Timestamp { input } => format!("parse_timestamp({:?})", String::from_utf8_lossy(input)),
            other => other.line().trim_end().to_owned(),
        }
    }

    /// Our answers in the oracle's format: for the clock just before the
    /// oracle ran and just after, each with a time zone state of its own.
    /// `bug` plants one of the bugs; `None` where that bug does not fit
    /// the case.
    fn ours(&self, clocks: &mut (Clock, Clock), before: u64, after: u64, bug: Option<usize>) -> Option<(String, String)> {
        let same = |s: String| Some((s.clone(), s));
        match self {
            Case::Span { t, accuracy } => {
                let accuracy = match bug {
                    None => *accuracy,
                    // Planted bug 0: the accuracy is not looked at.
                    Some(0) => 0,
                    Some(_) => return None,
                };
                same(text(Some(format_timespan(*t, accuracy))))
            }
            Case::ParseTime { unit, input } => {
                if bug.is_some() {
                    return None;
                }
                same(number(parse_time(input, *unit)))
            }
            Case::Style { style, size, t } => {
                let style = match bug {
                    None => *style,
                    // Planted bug 1: microseconds where none were asked
                    // for, and none where they were.
                    Some(1) => [1, 0, 3, 2, 4, 5][*style],
                    // Planted bug 4: local time is taken to be UTC.
                    Some(4) => {
                        *clocks = (Clock::new(Some(b"UTC"), None), Clock::new(Some(b"UTC"), None));
                        *style
                    }
                    Some(_) => return None,
                };
                let a = text(format_timestamp_style(*t, style_of(style), *size, &mut clocks.0));
                let b = text(format_timestamp_style(*t, style_of(style), *size, &mut clocks.1));
                Some((a, b))
            }
            Case::Relative { ago, implicit_left, delta } => {
                if bug.is_some() {
                    return None;
                }
                let now = 2_000_000_000_000_000u64;
                let t = if *ago { now - delta } else { now + delta };
                same(text(format_timestamp_relative(t, now, *implicit_left)))
            }
            Case::Timestamp { input } => {
                let mut input = input.clone();
                match bug {
                    None => {}
                    // Planted bug 2: an offset to the west is read as one
                    // to the east.
                    Some(2) => {
                        let n = input.len();
                        let at = (n.saturating_sub(6)..n).rev().find(|&i| input[i] == b'-' && i > 0)?;
                        if !input[at + 1..].iter().all(|c| c.is_ascii_digit() || *c == b':') || at + 1 == n {
                            return None;
                        }
                        input[at] = b'+';
                    }
                    // Planted bug 3: the day of the week is not checked.
                    Some(3) => {
                        let sp = input.iter().position(|&c| c == b' ')?;
                        if !input[..sp].iter().all(u8::is_ascii_alphabetic) || sp < 3 {
                            return None;
                        }
                        input.drain(..=sp);
                    }
                    // Planted bug 5: local time is taken to be UTC.
                    Some(5) => {
                        *clocks = (Clock::new(Some(b"UTC"), None), Clock::new(Some(b"UTC"), None));
                    }
                    Some(_) => return None,
                }
                let a = parse_timestamp(&input, before, &mut clocks.0);
                let b = parse_timestamp(&input, after, &mut clocks.1);
                Some((parsed(a), parsed(b)))
            }
        }
    }
}

/// Whether upstream's answer is the one we give, or lies between the two
/// we give.
fn agrees(theirs: &str, ours: &(String, String)) -> bool {
    if theirs == ours.0 || theirs == ours.1 {
        return true;
    }
    let value = |s: &str| s.strip_prefix("ok ").and_then(|v| v.parse::<u64>().ok());
    match (value(theirs), value(&ours.0), value(&ours.1)) {
        (Some(t), Some(lo), Some(hi)) => lo <= t && t <= hi,
        _ => false,
    }
}

fn magnitude(rng: &mut Rng) -> u64 {
    match rng.below(12) {
        0 => 0,
        1 => u64::MAX,
        2 => 253_402_214_399_000_000 + rng.below(3) as u64 - 1,
        3 => rng.below(2_000_000) as u64,
        4 => [1_000_000u64, 60_000_000, 3_600_000_000, 86_400_000_000, 604_800_000_000, 2_629_800_000_000, 31_557_600_000_000]
            [rng.below(7)]
            * (1 + rng.below(3) as u64)
            + rng.below(3) as u64
            - 1,
        // Around today.
        5..=7 => 1_000_000_000_000_000 + rng.next() % 1_500_000_000_000_000,
        _ => rng.next() >> rng.below(64),
    }
}

const SPAN_PIECES: &[&str] = &[
    "1", "5", "12", "30", "100", "0", "1.5", ".5", "2.", "0.000001", "18446744073709551615", "99999999999",
    "s", "sec", "min", "m", "h", "hr", "d", "day", "days", "w", "week", "month", "M", "y", "years", "ms", "msec", "us",
    "usec", "µs", "μs", "ns", " ", " ", "  ", "\t", "infinity", "-", "+", "e", "x", ".", "1e3",
];

fn span_text(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    for _ in 0..1 + rng.below(6) {
        out.extend_from_slice(rng.pick(SPAN_PIECES).as_bytes());
    }
    out
}

const DAYS: &[&str] = &["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun", "Monday", "tuesday", "WEDNESDAY", "Thursday", "friday", "Saturday", "sunday"];
const MONTHS: &[&str] = &["Jan", "feb", "March", "apr", "May", "june", "Jul", "AUGUST", "Sep", "sept", "October", "nov", "Dec"];
const ZONES: &[&str] = &[
    " UTC", "Z", " Z", "+00:00", "-08:00", "+0530", " +05", " -03:00", " +0900", " -1200", " +2400", " +2500", "+05:60",
    " utc", " GMT", " Asia/Tokyo", " Europe/Berlin", " CET", " UTC UTC", " +5", "-0800", " -00:30", "+09", " \t+02",
    " CEST", " EST", " EDT", " IST", " NZDT", " America/New_York", " Australia/Lord_Howe", " Europe/Dublin", " cest",
    " +0330", " CET", " CEST", " EDT", " Europe/Berlin", " America/New_York",
];

/// Days of 2026 on which clocks change somewhere: year, month, day.
const CHANGES: &[(usize, usize, usize)] =
    &[(2026, 3, 8), (2026, 3, 29), (2026, 4, 5), (2026, 9, 27), (2026, 10, 4), (2026, 10, 25), (2026, 11, 1)];
const RELATIVE: &[&str] = &[
    "now", "today", "yesterday", "tomorrow", "+5min", "-5days", "+1y 2month", "3h ago", "2 days left", "1us ago",
    "@0", "@1", "@1700000000", "@2147483647.5", "@infinity", "@", "@-1", "+", "-", " ago", " left", "infinity ago",
    "5 left", "9999y left", "100y ago", "Today", "NOW", "+infinity", "-0",
];
const JUNK: &[u8] = b"0123456789-:. TZ+/@_xAa\t";

fn two(rng: &mut Rng, max: usize, loose: bool) -> String {
    let v = rng.below(max + 1);
    if loose && rng.below(4) == 0 {
        format!("{v}")
    } else {
        format!("{v:02}")
    }
}

/// A timestamp of well-formed parts, now and then with parts that are
/// not.
fn timestamp_text(rng: &mut Rng) -> Vec<u8> {
    let mut s = String::new();
    let loose = rng.below(3) == 0;
    let year = match rng.below(10) {
        0 => rng.below(10000),
        1 => 1968 + rng.below(4),
        2 => 9998 + rng.below(2),
        _ => 1970 + rng.below(140),
    };
    let mday_max = if rng.below(20) == 0 { 33 } else { 28 };
    let (mon, mday) = (1 + rng.below(12), 1 + rng.below(mday_max));
    // One time in five, the small hours of a day on which clocks change.
    let near = rng.below(5) == 0;
    let (year, mon, mday) = if near { CHANGES[rng.below(CHANGES.len())] } else { (year, mon, mday) };
    let form = rng.below(10);
    if rng.below(3) == 0 {
        // The right day now and then, else any.
        let name = if rng.below(2) == 0 && form < 7 && (1970..=9999).contains(&year) && mday <= 28 {
            let days = sd_verified::civil::timegm(&sd_verified::civil::Tm {
                year: year as i32 - 1900,
                mon: mon as i32 - 1,
                mday: mday as i32,
                hour: 0,
                min: 0,
                sec: 0,
                wday: 0,
                isdst: 0,
            })
            .map_or(0, |r| r.1.wday as usize);
            // tm_wday counts from Sunday, the table from Monday.
            DAYS[(days + 6) % 7 + if rng.below(2) == 0 { 7 } else { 0 }]
        } else {
            rng.pick(DAYS)
        };
        s.push_str(name);
        s.push(' ');
    }
    match form {
        0..=4 => {
            if loose {
                let _ = write!(s, "{year}-{mon}-{mday}");
            } else {
                let _ = write!(s, "{year:04}-{mon:02}-{mday:02}");
            }
        }
        5 => {
            let _ = write!(s, "{:02}-{}-{}", year % 100, if loose { format!("{mon}") } else { format!("{mon:02}") }, mday);
        }
        6 => {
            let _ = write!(s, "{}{}{}", rng.pick(MONTHS), rng.pick(&["", " ", "  "]), mday);
        }
        _ => {}
    }
    let time = form >= 6 || rng.below(4) != 0;
    if time {
        if form < 7 {
            s.push_str(rng.pick(&[" ", " ", " ", "T", "T", "  ", "\t", ""]));
        }
        let hour_max = if near {
            3
        } else if rng.below(20) == 0 {
            25
        } else {
            23
        };
        let _ = write!(s, "{}:{}", two(rng, hour_max, loose), two(rng, 59, loose));
        if rng.below(3) != 0 {
            let sec_max = if rng.below(10) == 0 { 62 } else { 59 };
            let _ = write!(s, ":{}", two(rng, sec_max, loose));
            if rng.below(3) == 0 {
                s.push('.');
                for _ in 0..rng.below(9) {
                    s.push(char::from(b'0' + rng.below(10) as u8));
                }
            }
        }
    }
    if rng.below(2) == 0 {
        s.push_str(rng.pick(ZONES));
    }
    s.into_bytes()
}

fn mutate(rng: &mut Rng, mut s: Vec<u8>) -> Vec<u8> {
    for _ in 0..1 + rng.below(2) {
        let c = JUNK[rng.below(JUNK.len())];
        match rng.below(3) {
            0 if !s.is_empty() => {
                let i = rng.below(s.len());
                s[i] = c;
            }
            1 if !s.is_empty() => {
                s.remove(rng.below(s.len()));
            }
            _ => s.insert(rng.below(s.len() + 1), c),
        }
    }
    s
}

/// The string literals of upstream's own tests.
fn upstream_literals() -> Vec<Vec<u8>> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../src/test/test-time-util.c");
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

fn cases(n: usize, seed: u64) -> Vec<Case> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    for _ in 0..n {
        let accuracy = match rng.below(6) {
            0 => 0,
            1 => 1,
            2 => [10u64, 100, 1000, 10_000, 100_000, 1_000_000, 60_000_000, 3_600_000_000, 86_400_000_000][rng.below(9)],
            3 => u64::MAX,
            _ => rng.next() >> rng.below(64),
        };
        out.push(Case::Span { t: magnitude(&mut rng), accuracy });
    }
    for _ in 0..n {
        let unit = [1u64, 1000, 1_000_000, 60_000_000, 3_600_000_000][rng.below(5)];
        out.push(Case::ParseTime { unit, input: span_text(&mut rng) });
    }
    for _ in 0..n {
        let size = match rng.below(4) {
            0 => 1 + rng.below(48),
            1 => 256,
            _ => 39,
        };
        out.push(Case::Style { style: rng.below(6), size, t: magnitude(&mut rng) });
    }
    for _ in 0..n {
        let seconds = match rng.below(8) {
            0 => 1 + rng.below(400) as u64,
            1 => 1 + rng.below(100_000) as u64,
            2 => 1 + rng.below(4_000_000) as u64,
            3 => 1 + rng.next() % 400_000_000,
            // Each threshold and the second before it.
            _ => [60u64, 300, 3600, 21_600, 86_400, 90_000, 172_800, 604_800, 2_629_800, 5_259_600, 31_557_600, 63_115_200]
                [rng.below(12)]
                - rng.below(2) as u64,
        };
        out.push(Case::Relative { ago: rng.below(2) == 0, implicit_left: rng.below(2) == 0, delta: seconds * 1_000_000 + 500_000 });
    }
    for input in upstream_literals() {
        out.push(Case::Timestamp { input });
    }
    for i in 0..n {
        let input = match i % 8 {
            0..=4 => timestamp_text(&mut rng),
            5 | 6 => {
                let s = timestamp_text(&mut rng);
                mutate(&mut rng, s)
            }
            _ => {
                let mut s = rng.pick(RELATIVE).as_bytes().to_vec();
                if rng.below(4) == 0 {
                    s.extend_from_slice(rng.pick(ZONES).as_bytes());
                }
                if rng.below(4) == 0 {
                    s = mutate(&mut rng, s);
                }
                s
            }
        };
        // The oracle reads C strings, one per line of hex.
        if !input.contains(&0) {
            out.push(Case::Timestamp { input });
        }
    }
    out
}

fn clock() -> u64 {
    let d = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap();
    d.as_secs() * 1_000_000 + u64::from(d.subsec_micros())
}

#[test]
fn time_matches_upstream() {
    let Some(oracle) = built_oracle("time-oracle", "SD_ORACLE_TIME") else {
        return;
    };
    let oracle = oracle.to_string_lossy();
    let n = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(20000);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let cases = cases(n, seed);

    // The system ships no zone with leap seconds, so a few generated
    // leap-second zone files are added to [`TZS`]: both the oracle process
    // and our [`Clock`] for one read it from the same path, so the cases
    // dealt to it exercise the leap-second branch of the conversions.
    let (leap_dir, leaps) = common::leap_zone_files(seed, 4);
    let tzs: Vec<String> = TZS.iter().map(|s| (*s).to_owned()).chain(leaps.iter().cloned()).collect();
    let leap_cases = (0..cases.len()).filter(|i| i % tzs.len() >= TZS.len()).count();

    // One oracle process per value of TZ, with every case whose number
    // falls to it: its answers, and the clock before and after.
    let mut theirs: Vec<String> = vec![String::new(); cases.len()];
    let mut clock_of = Vec::new();
    for (j, tz) in tzs.iter().enumerate() {
        let mine: Vec<usize> = (0..cases.len()).filter(|i| i % tzs.len() == j).collect();
        let input: String = mine.iter().map(|&i| cases[i].line()).collect();
        let before = clock();
        let mut child = Command::new(oracle.as_ref())
            .env("TZ", tz)
            .env_remove("TZDIR")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot run oracle {oracle}: {e}"));
        let mut stdin = child.stdin.take().unwrap();
        let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
        let out = child.wait_with_output().unwrap();
        writer.join().unwrap().unwrap();
        let after = clock();
        assert!(out.status.success(), "oracle {oracle} failed: {}", out.status);
        let lines: Vec<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
        assert_eq!(lines.len(), mine.len(), "the oracle answered {} of {} cases", lines.len(), mine.len());
        for (&i, line) in mine.iter().zip(lines) {
            theirs[i] = line.to_owned();
        }
        clock_of.push((before, after));
    }
    let mut clocks: Vec<(Clock, Clock)> = tzs
        .iter()
        .map(|tz| (Clock::new(Some(tz.as_bytes()), None), Clock::new(Some(tz.as_bytes()), None)))
        .collect();

    let mut failures = Vec::new();
    let mut counts = [0usize; 5];
    let (mut accepted, mut unsupported, mut clock_bound) = (0, 0, 0);
    let mut planted = [0usize; BUGS];
    let mut noticed = [0usize; BUGS];
    for (i, (case, theirs)) in cases.iter().zip(&theirs).enumerate() {
        let (before, after) = clock_of[i % tzs.len()];
        let clocks = &mut clocks[i % tzs.len()];
        // A planted bug starts from the state this case starts from.
        let start = clocks.clone();
        let ours = case.ours(clocks, before, after, None).unwrap();
        let kind = match case {
            Case::Span { .. } => 0,
            Case::ParseTime { .. } => 1,
            Case::Style { .. } => 2,
            Case::Relative { .. } => 3,
            Case::Timestamp { .. } => 4,
        };
        counts[kind] += 1;
        if ours.0 == UNSUPPORTED || ours.1 == UNSUPPORTED {
            unsupported += 1;
            continue;
        }
        if kind == 4 {
            if theirs.starts_with("ok ") {
                accepted += 1;
            }
            if ours.0 != ours.1 {
                clock_bound += 1;
            }
        }
        if !agrees(theirs, &ours) {
            failures.push(format!(
                "TZ={:?} {}\n    upstream: {theirs}\n    ours:     {} .. {}",
                tzs[i % tzs.len()],
                case.show(),
                ours.0,
                ours.1
            ));
        }
        for bug in 0..BUGS {
            if let Some(wrong) = case.ours(&mut start.clone(), before, after, Some(bug)) {
                if wrong != ours {
                    planted[bug] += 1;
                    if !agrees(theirs, &wrong) {
                        noticed[bug] += 1;
                    }
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&leap_dir);
    eprintln!("{leap_cases} of {} cases ran under a generated leap-second zone", cases.len());
    eprintln!(
        "{} time spans printed, {} parsed, {} timestamps printed, {} relative, {} parsed: {} accepted, {} that depend on the clock; {} cases in a state of the time zone code that glibc leaves undefined (not compared)",
        counts[0], counts[1], counts[2], counts[3], counts[4], accepted, clock_bound, unsupported
    );
    assert_eq!(unsupported, 0, "no value of TZ here is undefined in glibc");
    report("cases", cases.len(), &failures, "systemd 263");
    for bug in 0..BUGS {
        eprintln!("planted bug {bug}: noticed in {} of {} cases it changes", noticed[bug], planted[bug]);
        assert!(planted[bug] > 0, "planted bug {bug} fits no case");
        assert!(noticed[bug] > 0, "planted bug {bug} went unnoticed");
    }
}
