// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for `systemd-analyze compare-versions`: generated
//! `V1 [OP] V2` argument lists go to `systemd-analyze` of systemd v263 and
//! through ours (`analyze::compare_versions()`). The standard output, the
//! standard error and the exit status must match, byte for byte.
//!
//! The cases cover the two-argument form (`V1 V2`, which prints the ordering
//! and exits 12/11/0) and the three-argument form (`V1 OP V2`, which exits
//! 0/1), with operators that are textual (`lt`), symbolic (`<`), fnmatch
//! (`$=`, which this verb does not allow), unknown, empty or valid with
//! trailing characters, and with version strings that are empty, hold the
//! `_`/`+` separators, or hold disallowed characters (a `/`, a space, a byte
//! above 0x7f) that make the verb warn on standard error.
//!
//! `planted_bugs_are_noticed` runs the comparison with our side changed in
//! one way at a time and fails unless each change is noticed.
//!
//! Environment:
//! - `SD_ORACLE_ANALYZE`: `systemd-analyze` of v263. The test is skipped
//!   when it is unset.
//! - `SD_ORACLE_CASES`: cases (default 2000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::analyze;
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

struct Settings {
    analyze: String,
    version: String,
    cases: usize,
    seed: u64,
}

fn settings(default_cases: usize) -> Option<Settings> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing compare-versions");
        return None;
    }
    let Ok(analyze) = std::env::var("SD_ORACLE_ANALYZE") else {
        eprintln!("SD_ORACLE_ANALYZE not set, not comparing compare-versions");
        return None;
    };
    let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let out = Command::new(&analyze).arg("--version").output().unwrap_or_else(|e| panic!("cannot run {analyze}: {e}"));
    let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {analyze}: {version}");
    Some(Settings { analyze, version, cases, seed })
}

/// One invocation: the two or three arguments after `compare-versions`.
struct Case {
    args: Vec<Vec<u8>>,
}

/// What both sides are compared on.
#[derive(PartialEq, Eq)]
struct Outcome {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    exit: i32,
}

/// A version string. Mostly valid characters, so the orderings are
/// exercised; sometimes a disallowed one, so the warning is. Never starts
/// with `-` and is never `--`, which `systemd-analyze` would read as an
/// option rather than a positional argument.
fn version(rng: &mut Rng) -> Vec<u8> {
    // A weighted palette: digits and separators dominate; a tail of
    // disallowed bytes (`/`, space, `*`, `%`, and bytes above 0x7f).
    const PALETTE: &[u8] = b"0000111223456789aabzAZ...--~~^^__++/ *%";
    let len = rng.below(8);
    let mut s = Vec::with_capacity(len);
    for i in 0..len {
        let c = if rng.below(12) == 0 {
            // Occasionally a byte above 0x7f, which is always disallowed.
            0x80u8 + (rng.below(0x80) as u8)
        } else {
            PALETTE[rng.below(PALETTE.len())]
        };
        // getopt reads a leading '-' as an option; keep it out of the front.
        if i == 0 && c == b'-' {
            s.push(b'0');
        } else {
            s.push(c);
        }
    }
    if s == b"--" {
        s = b"0".to_vec();
    }
    s
}

/// An operator argument for the three-argument form.
fn operator(rng: &mut Rng) -> Vec<u8> {
    const VALID: &[&[u8]] = &[
        b"lt", b"le", b"eq", b"ne", b"ge", b"gt", b"<", b"<=", b"==", b"!=", b">=", b">", b"<>", b"=", b"$=", b"!$=",
    ];
    match rng.below(10) {
        0..=5 => VALID[rng.below(VALID.len())].to_vec(),
        6 => Vec::new(),
        7 => {
            // A valid operator with a trailing character: the "unknown
            // operator" path that prints the remainder.
            let mut op = VALID[rng.below(VALID.len())].to_vec();
            op.push(b"xyz.!"[rng.below(5)]);
            op
        }
        _ => {
            // Junk of letters and symbols, likely unknown; never a leading
            // '-' (an option to getopt).
            const JUNK: &[u8] = b"abcxyz<>=!$lteqn";
            let len = 1 + rng.below(3);
            (0..len).map(|_| JUNK[rng.below(JUNK.len())]).collect()
        }
    }
}

fn generate(rng: &mut Rng) -> Case {
    let v1 = version(rng);
    let v2 = version(rng);
    // Three in ten invocations carry an explicit operator.
    let args = if rng.below(10) < 3 { vec![v1, operator(rng), v2] } else { vec![v1, v2] };
    Case { args }
}

fn theirs(s: &Settings, case: &Case) -> Outcome {
    let out = Command::new(&s.analyze)
        .arg("compare-versions")
        .args(case.args.iter().map(|a| OsStr::from_bytes(a)))
        .env_clear()
        .output()
        .unwrap_or_else(|e| panic!("cannot run {}: {e}", s.analyze));
    Outcome { stdout: out.stdout, stderr: out.stderr, exit: out.status.code().unwrap_or(-1) }
}

/// A bug planted in our side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mutation {
    /// The older/newer exit codes 12 and 11 are swapped.
    SwapOlderNewer,
    /// The disallowed-character warning is not printed.
    DropWarning,
    /// The operator-form success/failure (exit 0/1) is flipped.
    FlipOpExit,
    /// The "unknown operator" message is not printed.
    DropUnknownOp,
}

const MUTATIONS: &[Mutation] =
    &[Mutation::SwapOlderNewer, Mutation::DropWarning, Mutation::FlipOpExit, Mutation::DropUnknownOp];

fn ours(case: &Case, mutation: Option<Mutation>) -> Outcome {
    let refs: Vec<&[u8]> = case.args.iter().map(Vec::as_slice).collect();
    let out = analyze::compare_versions(&refs);
    let (stdout, mut stderr, mut exit) = (out.stdout, out.stderr, i32::from(out.exit));
    match mutation {
        Some(Mutation::SwapOlderNewer) => {
            exit = match exit {
                11 => 12,
                12 => 11,
                e => e,
            };
        }
        Some(Mutation::DropWarning) => {
            stderr = drop_lines(&stderr, b"Version string ");
        }
        Some(Mutation::FlipOpExit) => {
            // The operator form prints nothing on standard output.
            if stdout.is_empty() {
                exit = match exit {
                    0 => 1,
                    1 => 0,
                    e => e,
                };
            }
        }
        Some(Mutation::DropUnknownOp) => {
            stderr = drop_lines(&stderr, b"Unknown operator ");
        }
        None => {}
    }
    Outcome { stdout, stderr, exit }
}

/// `buf` with every line that begins with `prefix` removed.
fn drop_lines(buf: &[u8], prefix: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for line in buf.split_inclusive(|&c| c == b'\n') {
        if !line.starts_with(prefix) {
            out.extend_from_slice(line);
        }
    }
    out
}

fn describe(case: &Case, a: &Outcome, b: &Outcome) -> String {
    let show = |o: &Outcome| {
        format!(
            "exit={} stdout={:?} stderr={:?}",
            o.exit,
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    let args: Vec<String> = case.args.iter().map(|a| String::from_utf8_lossy(a).into_owned()).collect();
    format!("{args:?}\n  theirs {}\n  ours   {}", show(a), show(b))
}

fn cases(s: &Settings, n: usize) -> Vec<Case> {
    let mut rng = Rng(s.seed | 1);
    (0..n).map(|_| generate(&mut rng)).collect()
}

/// How many cases reached each behaviour the comparison relies on.
fn coverage(work: &[Case]) -> BTreeMap<&'static str, usize> {
    let mut seen: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut bump = |k| *seen.entry(k).or_default() += 1;
    for case in work {
        let o = ours(case, None);
        if case.args.len() == 2 {
            match o.exit {
                12 => bump("older"),
                11 => bump("newer"),
                _ => bump("equal"),
            }
        } else {
            if o.stderr.windows(16).any(|w| w == b"Unknown operator") {
                bump("unknown-op");
            } else if o.exit == 0 {
                bump("op-holds");
            } else {
                bump("op-fails");
            }
        }
        if o.stderr.windows(14).any(|w| w == b"Version string") {
            bump("warning");
        }
    }
    seen
}

#[test]
fn compare_versions_match_upstream() {
    let Some(s) = settings(2000) else {
        return;
    };
    let work = cases(&s, s.cases);
    let failures = parallel(&work, |case| {
        let (a, b) = (theirs(&s, case), ours(case, None));
        (a != b).then(|| describe(case, &a, &b))
    });
    let seen = coverage(&work);
    eprintln!("coverage: {seen:?}");
    // The generators have to reach each behaviour, or the comparison says
    // little.
    if s.cases >= 1000 {
        for kind in ["older", "newer", "equal", "op-holds", "op-fails", "unknown-op", "warning"] {
            assert!(seen.get(kind).copied().unwrap_or(0) > 0, "no case was {kind}");
        }
    }
    report("compare-versions", work.len(), &failures, &s.version);
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(s) = settings(2000) else {
        return;
    };
    let work = cases(&s, s.cases.min(1500));
    let noticed = parallel(&work, |case| {
        let a = theirs(&s, case);
        let hits: Vec<String> = MUTATIONS.iter().filter(|m| ours(case, Some(**m)) != a).map(|m| format!("{m:?}")).collect();
        (!hits.is_empty()).then(|| hits.join(","))
    });
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for n in noticed.iter().flat_map(|h| h.split(',')) {
        *count.entry(n.to_owned()).or_default() += 1;
    }
    eprintln!("planted bugs: differences per mutation: {count:?}");
    for m in MUTATIONS {
        assert!(count.get(&format!("{m:?}")).copied().unwrap_or(0) > 0, "the comparison does not notice the planted bug {m:?}");
    }
}
