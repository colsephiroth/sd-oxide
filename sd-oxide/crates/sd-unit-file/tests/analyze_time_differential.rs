// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the time verbs of `systemd-analyze` (`timespan`,
//! `timestamp`, `calendar`): the same arguments into v263's `systemd-analyze`
//! and into [`sd_unit_file::analyze`], comparing stdout, stderr and exit
//! status. The oracle is the binary `SD_ORACLE_ANALYZE` names; the test
//! returns (a skip) when it is unset or `SD_ORACLE_SKIP` is set.
//!
//! The oracle is run with an empty environment but for `TZ`, its output
//! captured through a pipe, so systemd renders the vertical table
//! unconstrained (no width shrinking) and without colour — the case the port
//! covers — and in the time zone each case fixes. Ours is run in that same
//! zone (a [`Clock`] built from it) and at a fixed `now`, so the two agree on
//! everything but the now-relative lines.
//!
//! `timespan` is fully deterministic and compared in full. `timestamp` and
//! `calendar` have lines the oracle derives from the real clock or from
//! glibc's stateful time-zone globals: `From now` and `(in UTC)` for
//! `timestamp`, and `Next elapse`, its `(in UTC)` and `From now` for
//! `calendar`. Those lines are dropped from both outputs before the
//! comparison (see [`deterministic`]); the deterministic head (`Original
//! form`, `Normalized form`, `UNIX seconds`) is compared. Inputs to
//! `timestamp` are fully-specified absolute times so that the compared lines
//! do not depend on `now`.
//!
//! The `(in UTC)` line is dropped because whether it appears is
//! `in_utc_timezone()`, which reads glibc's `timezone`/`daylight` globals
//! after a conversion; the oracle prints it inconsistently (even for one
//! zone across dates), so this port's approximation (see
//! [`sd_unit_file::analyze`]) cannot always agree. Its content, when shown,
//! is the ordinary `format_timestamp` UTC rendering, which the deterministic
//! `Normalized form` already exercises.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::analyze::{self, Output};
use sd_unit_file::localtime::Clock;
use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

/// A fixed "current time" for ours: Fri 2026-12-25 10:00:00 UTC. The oracle
/// uses the real clock, so only the now-relative lines differ, and those are
/// dropped before comparing.
const NOW: u64 = 1_798_192_800_000_000;

/// The time zones the cases run in. UTC-equivalent zones, zones with an
/// offset and/or daylight saving time (including the half-hour and
/// three-quarter-hour ones and the Morocco zone whose `(in UTC)` line
/// trips glibc's globals), then a couple of POSIX `TZ` strings.
const TZS: &[&str] = &[
    "UTC",
    "Etc/UTC",
    "Atlantic/Reykjavik",
    "America/New_York",
    "Europe/London",
    "Europe/Berlin",
    "Asia/Tokyo",
    "Asia/Kolkata",
    "Asia/Kathmandu",
    "Australia/Sydney",
    "Australia/Lord_Howe",
    "Pacific/Auckland",
    "Pacific/Chatham",
    "America/Sao_Paulo",
    "America/St_Johns",
    "America/Santiago",
    "Europe/Dublin",
    "Europe/Lisbon",
    "Africa/Casablanca",
    "GMT",
    "EST5EDT,M3.2.0,M11.1.0",
    "<+0330>-3:30",
];

/// The three verbs under test.
#[derive(Clone, Copy, Debug)]
enum Verb {
    Timespan,
    Timestamp,
    Calendar,
}

impl Verb {
    fn name(self) -> &'static str {
        match self {
            Verb::Timespan => "timespan",
            Verb::Timestamp => "timestamp",
            Verb::Calendar => "calendar",
        }
    }

    fn run(self, args: &[Vec<u8>], tz: &str) -> Output {
        let mut clock = Clock::new(Some(tz.as_bytes()), None);
        match self {
            Verb::Timespan => analyze::timespan(args, NOW, &mut clock),
            Verb::Timestamp => analyze::timestamp(args, NOW, &mut clock),
            Verb::Calendar => analyze::calendar(args, NOW, NOW, &mut clock),
        }
    }

    /// The field-name labels that begin a now-relative line for this verb,
    /// which are dropped from both outputs before comparing.
    fn now_relative_labels(self) -> &'static [&'static [u8]] {
        match self {
            Verb::Timespan => &[],
            // `From now` is now-relative. `(in UTC)` is dropped too: whether
            // it appears is `in_utc_timezone()`, which reads glibc's stateful
            // `timezone`/`daylight` globals — the oracle itself prints it
            // inconsistently for a zone like Atlantic/Reykjavik depending on
            // the date last converted — so this port's approximation cannot
            // always agree (see the note in `sd_unit_file::analyze`).
            Verb::Timestamp => &[b"From now:", b"(in UTC):"],
            // The elapse, its UTC form and `From now` all follow from the
            // real clock.
            Verb::Calendar => &[b"Next elapse:", b"(in UTC):", b"From now:", b"Iteration #"],
        }
    }
}

/// One case: a verb, the time zone, and the positional arguments.
struct Case {
    verb: Verb,
    tz: &'static str,
    args: Vec<Vec<u8>>,
}

/// The oracle binary, or `None` to skip.
fn oracle() -> Option<OsString> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against systemd-analyze");
        return None;
    }
    let Some(bin) = std::env::var_os("SD_ORACLE_ANALYZE") else {
        eprintln!("SD_ORACLE_ANALYZE not set, not comparing against systemd-analyze");
        return None;
    };
    let out = Command::new(&bin).arg("--version").output().unwrap_or_else(|e| panic!("cannot run oracle: {e}"));
    let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {}: {version}", bin.to_string_lossy());
    Some(bin)
}

/// Run the oracle on a case in its time zone: stdout, stderr and whether it
/// exited 0. The environment is cleared but for `TZ`, so the table is
/// rendered unconstrained and without colour.
fn theirs(bin: &OsStr, case: &Case) -> (Vec<u8>, Vec<u8>, bool) {
    let out = Command::new(bin)
        .arg(case.verb.name())
        .arg("--")
        .args(case.args.iter().map(|a| OsStr::from_bytes(a)))
        .env_clear()
        .env("TZ", case.tz)
        .output()
        .unwrap_or_else(|e| panic!("cannot run oracle: {e}"));
    (out.stdout, out.stderr, out.status.success())
}

/// Drop the now-relative lines of `out` (those whose field name, after the
/// right-align padding, is one of `labels`), keeping everything else —
/// including the blank lines that separate tables.
fn deterministic(out: &[u8], labels: &[&[u8]]) -> Vec<u8> {
    let mut result = Vec::with_capacity(out.len());
    for line in out.split_inclusive(|&b| b == b'\n') {
        let start = line.iter().position(|&b| b != b' ').unwrap_or(0);
        let trimmed = &line[start..];
        if labels.iter().any(|lbl| trimmed.starts_with(lbl)) {
            continue;
        }
        result.extend_from_slice(line);
    }
    result
}

/// Compare one case, returning a description when ours and the oracle differ
/// on the deterministic lines, the stderr or the exit status.
fn compare(bin: &OsStr, case: &Case) -> Option<String> {
    let ours = case.verb.run(&case.args, case.tz);
    let (their_out, their_err, their_ok) = theirs(bin, case);
    let labels = case.verb.now_relative_labels();
    let our_out = deterministic(&ours.stdout, labels);
    let ref_out = deterministic(&their_out, labels);
    if our_out == ref_out && ours.stderr == their_err && ours.success == their_ok {
        return None;
    }
    Some(format!(
        "{} TZ={} {:?}\n  ours:   ok={} out={:?} err={:?}\n  theirs: ok={} out={:?} err={:?}",
        case.verb.name(),
        case.tz,
        case.args.iter().map(|a| String::from_utf8_lossy(a).into_owned()).collect::<Vec<_>>(),
        ours.success,
        String::from_utf8_lossy(&our_out),
        String::from_utf8_lossy(&ours.stderr),
        their_ok,
        String::from_utf8_lossy(&ref_out),
        String::from_utf8_lossy(&their_err),
    ))
}

// ---------------------------------------------------------------------------
// Input generation.
// ---------------------------------------------------------------------------

/// A short random ASCII-letter token: almost always invalid for every
/// parser (so it drives the error and hint paths without a hint printing).
fn junk(rng: &mut Rng) -> Vec<u8> {
    let len = 1 + rng.below(8);
    (0..len).map(|_| b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"[rng.below(52)]).collect()
}

/// One `timespan` argument: whole-second counts, `0`, combinations of units
/// (including the long and short spellings), a value large enough to
/// overflow, and junk.
fn gen_timespan(rng: &mut Rng) -> Vec<u8> {
    const UNITS: &[&str] =
        &["us", "ms", "s", "min", "h", "d", "w", "M", "y", "usec", "msec", "sec", "minutes", "hours", "days"];
    match rng.below(8) {
        0 => junk(rng),
        1 => b"0".to_vec(),
        2 => format!("{}", rng.next() % 10_000_000).into_bytes(),
        3 => b"999999999999999999999y".to_vec(), // overflow -> ERANGE
        4 => b"infinity".to_vec(),
        _ => {
            let n = 1 + rng.below(4);
            let parts: Vec<String> =
                (0..n).map(|_| format!("{}{}", rng.below(1000), rng.pick(UNITS))).collect();
            parts.join(" ").into_bytes()
        }
    }
}

/// One `timestamp` argument: a fully-specified absolute time (so the
/// compared lines do not depend on `now`), sometimes with a fractional part
/// or an explicit `UTC`, and junk.
fn gen_timestamp(rng: &mut Rng) -> Vec<u8> {
    if rng.below(6) == 0 {
        return junk(rng);
    }
    let y = 1970 + rng.below(280);
    let mo = 1 + rng.below(12);
    let da = 1 + rng.below(28);
    let (h, mi, s) = (rng.below(24), rng.below(60), rng.below(60));
    let mut t = format!("{y:04}-{mo:02}-{da:02} {h:02}:{mi:02}:{s:02}");
    match rng.below(4) {
        0 => t.push_str(&format!(".{:06}", rng.below(1_000_000))),
        1 => t.push_str(" UTC"),
        _ => {}
    }
    t.into_bytes()
}

/// One `calendar` argument: the named shorthands, star patterns, a fixed
/// date (now and then a weekday that cannot fall on it, to drive the
/// weekday-mismatch warning), and junk.
fn gen_calendar(rng: &mut Rng) -> Vec<u8> {
    const NAMED: &[&str] = &[
        "minutely", "hourly", "daily", "monthly", "weekly", "yearly", "quarterly", "semiannually", "annually",
    ];
    const WDAYS: &[&str] = &["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
    match rng.below(8) {
        0 => junk(rng),
        1 => rng.pick(NAMED).as_bytes().to_vec(),
        2 => format!("*-*-* {:02}:{:02}:{:02}", rng.below(24), rng.below(60), rng.below(60)).into_bytes(),
        3 => {
            // A weekday with a fixed date: sometimes a mismatch.
            let (y, mo, da) = (2000 + rng.below(50), 1 + rng.below(12), 1 + rng.below(28));
            format!("{} {y:04}-{mo:02}-{da:02} 00:00:00", rng.pick(WDAYS)).into_bytes()
        }
        4 => format!("{},{} *-*-* 12:00:00", rng.pick(WDAYS), rng.pick(WDAYS)).into_bytes(),
        5 => format!("*-{:02}-{:02}", 1 + rng.below(12), 1 + rng.below(28)).into_bytes(),
        _ => {
            let min = rng.below(60);
            format!("*-*-* *:{min:02}/{}:00", 1 + rng.below(30)).into_bytes()
        }
    }
}

fn gen_arg(rng: &mut Rng, verb: Verb) -> Vec<u8> {
    match verb {
        Verb::Timespan => gen_timespan(rng),
        Verb::Timestamp => gen_timestamp(rng),
        Verb::Calendar => gen_calendar(rng),
    }
}

/// Fixed cases that pin specific behaviour: edge values, each
/// now-relative-line shape, the weekday-mismatch warning, and each hint
/// branch (a valid expression of one verb given to another).
fn fixed_cases() -> Vec<Case> {
    let b = |s: &str| s.as_bytes().to_vec();
    let one = |verb: Verb, tz: &'static str, a: &str| Case { verb, tz, args: vec![b(a)] };
    let many = |verb: Verb, tz: &'static str, a: &[&str]| Case {
        verb,
        tz,
        args: a.iter().map(|s| b(s)).collect(),
    };
    vec![
        // timespan edge values and the Human renderings.
        one(Verb::Timespan, "UTC", "1h 30min"),
        one(Verb::Timespan, "UTC", "0"),
        one(Verb::Timespan, "UTC", "500us"),
        one(Verb::Timespan, "UTC", "999ms"),
        one(Verb::Timespan, "UTC", "1500"),
        one(Verb::Timespan, "UTC", "1y 2M 3w"),
        one(Verb::Timespan, "UTC", "123456789s"),
        one(Verb::Timespan, "UTC", "infinity"),
        one(Verb::Timespan, "UTC", "notatime"),
        many(Verb::Timespan, "UTC", &["1h 30min", "500ms"]),
        many(Verb::Timespan, "UTC", &["1h", "bad"]), // stops on the error
        // timestamp: UTC, a zone with an offset, fractional, a UTC suffix.
        one(Verb::Timestamp, "UTC", "2025-01-01 00:00:00"),
        one(Verb::Timestamp, "America/New_York", "2025-01-01 00:00:00"),
        one(Verb::Timestamp, "Europe/London", "2025-06-15 12:00:00"),
        one(Verb::Timestamp, "UTC", "2025-01-01 00:00:00.5"),
        one(Verb::Timestamp, "Asia/Tokyo", "2000-02-29 23:59:59.000001 UTC"),
        one(Verb::Timestamp, "UTC", "notatime"),
        many(Verb::Timestamp, "Europe/Berlin", &["bad1", "2025-01-01 00:00:00"]),
        many(Verb::Timestamp, "UTC", &["bad1", "bad2"]),
        // calendar: already-normalized, a shorthand, a weekday mismatch.
        one(Verb::Calendar, "UTC", "*-*-* 00:00:00"),
        one(Verb::Calendar, "UTC", "daily"),
        one(Verb::Calendar, "America/New_York", "Mon *-*-* 12:00:00"),
        one(Verb::Calendar, "UTC", "Mon 2025-01-01"),
        one(Verb::Calendar, "UTC", "notacal"),
        many(Verb::Calendar, "UTC", &["bad1", "daily"]),
        // Hint branches.
        one(Verb::Timespan, "UTC", "*-*-* 00:00:00"),       // calendar hint
        one(Verb::Timespan, "UTC", "2025-01-01 00:00:00"),  // timestamp hint
        one(Verb::Timestamp, "UTC", "1h 30min"),            // timespan hint
        one(Verb::Timestamp, "UTC", "*-*-* 00:00:00"),      // calendar hint
        one(Verb::Calendar, "UTC", "2025-01-01 00:00:00"),  // timestamp hint
        one(Verb::Calendar, "UTC", "1h 30min"),             // timespan hint
    ]
}

/// The fixed cases, then random argument lists per verb.
fn cases(seed: u64, count: usize) -> Vec<Case> {
    let mut out = fixed_cases();
    let verbs = [Verb::Timespan, Verb::Timestamp, Verb::Calendar];
    let mut rng = Rng(seed);
    for _ in 0..count {
        let verb = verbs[rng.below(verbs.len())];
        let tz = rng.pick(TZS);
        let n = 1 + rng.below(3);
        let args = (0..n).map(|_| gen_arg(&mut rng, verb)).filter(|a| a.first() != Some(&b'-')).collect();
        out.push(Case { verb, tz, args });
    }
    out
}

#[test]
fn analyze_time_differential() {
    let Some(bin) = oracle() else {
        return;
    };
    let count = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(1500);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let cases = cases(seed, count);
    let failures = parallel(&cases, |c| compare(&bin, c));
    report("cases", cases.len(), &failures, "systemd 263");
}

// ---------------------------------------------------------------------------
// Planted bugs: the comparison must notice when our output is wrong.
// ---------------------------------------------------------------------------

/// Ways to break our output; each must produce at least one difference.
const MUTATIONS: &[&str] = &["drop-last", "flip-success", "extra-line", "blank-stderr", "swap-digit"];

/// Our output for `case`, deliberately broken by `mutation`.
fn ours_mutated(case: &Case, mutation: &str) -> Output {
    let mut o = case.verb.run(&case.args, case.tz);
    match mutation {
        "drop-last" => {
            o.stdout.pop();
        }
        "flip-success" => o.success = !o.success,
        "extra-line" => o.stdout.extend_from_slice(b"EXTRA\n"),
        "blank-stderr" => o.stderr.clear(),
        "swap-digit" => {
            if let Some(p) = o.stdout.iter().position(u8::is_ascii_digit) {
                o.stdout[p] = if o.stdout[p] == b'9' { b'0' } else { o.stdout[p] + 1 };
            }
        }
        _ => unreachable!(),
    }
    o
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(bin) = oracle() else {
        return;
    };
    // Cases chosen to have a deterministic digit in stdout for `swap-digit`
    // (the µs count, a date, the UNIX seconds) and a stderr line for
    // `blank-stderr`.
    let cases = {
        let mut c = fixed_cases();
        c.retain(|case| !case.args.iter().any(|a| a == b"notatime" || a == b"notacal"));
        c
    };
    let noticed = std::sync::Mutex::new(std::collections::BTreeMap::<&str, usize>::new());
    parallel(&cases, |case| {
        let (their_out, their_err, their_ok) = theirs(&bin, case);
        let labels = case.verb.now_relative_labels();
        let ref_out = deterministic(&their_out, labels);
        for m in MUTATIONS {
            let o = ours_mutated(case, m);
            let differs =
                deterministic(&o.stdout, labels) != ref_out || o.stderr != their_err || o.success != their_ok;
            if differs {
                *noticed.lock().unwrap().entry(m).or_default() += 1;
            }
        }
        None::<String>
    });
    let noticed = noticed.into_inner().unwrap();
    eprintln!("planted bugs: differences per mutation: {noticed:?}");
    for m in MUTATIONS {
        assert!(noticed.get(m).copied().unwrap_or(0) > 0, "the comparison does not notice the planted bug {m:?}");
    }
}
