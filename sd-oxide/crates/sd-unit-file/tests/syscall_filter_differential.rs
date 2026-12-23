// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for `systemd-analyze syscall-filter`: the dump of the
//! whole set table and generated lists of NAME arguments go to
//! `systemd-analyze` of systemd v263 and through ours
//! (`analyze::syscall_filter()`). The standard output, the standard error
//! and the exit status must match, byte for byte.
//!
//! Two forms are covered, both deterministic (no running kernel involved):
//!   * the whole-table dump under `--quiet`
//!     (`analyze::syscall_filter(&[], true)` versus
//!     `systemd-analyze --quiet syscall-filter`), one fixed case; and
//!   * one to three NAME arguments
//!     (`analyze::syscall_filter(&names, false)` versus
//!     `systemd-analyze syscall-filter NAME...`), drawn from the valid set
//!     names (which all begin with `@`) and from invalid names (`@bogus`,
//!     `mount` without its `@`, `foo`), so the per-set dump, the blank-line
//!     separator and the "not found" error-and-stop (exit 1) are all
//!     exercised.
//!
//! The non-quiet no-argument tail (the "Ungrouped System Calls" and
//! "Unlisted System Calls" sections) is deferred and not implemented, so it
//! is not compared here.
//!
//! `planted_bugs_are_noticed` runs the comparison with our side changed in
//! one way at a time (a member dropped, members reordered, the help text
//! altered, the "not found" error swallowed) and fails unless each change is
//! noticed.
//!
//! Environment:
//! - `SD_ORACLE_ANALYZE`: `systemd-analyze` of v263. The test is skipped
//!   when it is unset.
//! - `SD_ORACLE_CASES`: named cases (default 300); the whole-table case is
//!   always run in addition.
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::analyze;
use sd_unit_file::syscall_filter::{self, SyscallFilterSet, SYSCALL_FILTER_SETS};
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
        eprintln!("SD_ORACLE_SKIP set, not comparing syscall-filter");
        return None;
    }
    let Ok(analyze) = std::env::var("SD_ORACLE_ANALYZE") else {
        eprintln!("SD_ORACLE_ANALYZE not set, not comparing syscall-filter");
        return None;
    };
    let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let out = Command::new(&analyze).arg("--version").output().unwrap_or_else(|e| panic!("cannot run {analyze}: {e}"));
    let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {analyze}: {version}");
    Some(Settings { analyze, version, cases, seed })
}

/// One invocation.
enum Case {
    /// The whole-table dump: `--quiet syscall-filter` with no NAME.
    WholeTable,
    /// `syscall-filter NAME...` with the given names.
    Named(Vec<Vec<u8>>),
}

/// What both sides are compared on.
#[derive(PartialEq, Eq)]
struct Outcome {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    exit: i32,
}

/// The names of all sets (each begins with `@`).
fn valid_names() -> Vec<Vec<u8>> {
    SYSCALL_FILTER_SETS.iter().map(|s| s.name.to_vec()).collect()
}

/// A pool of names that are not sets.
const INVALID_NAMES: &[&[u8]] =
    &[b"@bogus", b"mount", b"foo", b"default", b"@", b"@sandboxx", b"", b"KNOWN", b"@Mount"];

/// One NAME argument: mostly a valid set name, sometimes an invalid one.
fn name(rng: &mut Rng, valid: &[Vec<u8>]) -> Vec<u8> {
    if rng.below(3) == 0 {
        INVALID_NAMES[rng.below(INVALID_NAMES.len())].to_vec()
    } else {
        valid[rng.below(valid.len())].clone()
    }
}

fn generate(rng: &mut Rng, valid: &[Vec<u8>]) -> Case {
    let count = 1 + rng.below(3);
    Case::Named((0..count).map(|_| name(rng, valid)).collect())
}

fn theirs(s: &Settings, case: &Case) -> Outcome {
    let mut cmd = Command::new(&s.analyze);
    match case {
        Case::WholeTable => {
            cmd.arg("--quiet").arg("syscall-filter");
        }
        Case::Named(names) => {
            cmd.arg("syscall-filter").args(names.iter().map(|n| OsStr::from_bytes(n)));
        }
    }
    let out = cmd.env_clear().output().unwrap_or_else(|e| panic!("cannot run {}: {e}", s.analyze));
    Outcome { stdout: out.stdout, stderr: out.stderr, exit: out.status.code().unwrap_or(-1) }
}

/// A bug planted in our side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mutation {
    /// The last member of each dumped set is dropped.
    DropMember,
    /// The members of each dumped set are printed in reverse order.
    MisorderMembers,
    /// The help text is altered.
    WrongHelp,
    /// An unknown NAME is skipped silently instead of erroring and stopping.
    SwallowNotFound,
}

const MUTATIONS: &[Mutation] =
    &[Mutation::DropMember, Mutation::MisorderMembers, Mutation::WrongHelp, Mutation::SwallowNotFound];

/// Our side: `analyze::syscall_filter()` verbatim, or, with a mutation, the
/// output rebuilt with one rule changed.
fn ours(case: &Case, mutation: Option<Mutation>) -> Outcome {
    match mutation {
        None => {
            let out = match case {
                Case::WholeTable => analyze::syscall_filter(&[], true),
                Case::Named(names) => {
                    let refs: Vec<&[u8]> = names.iter().map(Vec::as_slice).collect();
                    analyze::syscall_filter(&refs, false)
                }
            };
            Outcome { stdout: out.stdout, stderr: out.stderr, exit: i32::from(out.exit) }
        }
        Some(m) => render_mutated(case, m),
    }
}

/// Dump one set with a mutation applied to its rendering.
fn dump(out: &mut Vec<u8>, set: &SyscallFilterSet, m: Mutation) {
    out.extend_from_slice(set.name);
    out.push(b'\n');
    out.extend_from_slice(b"    # ");
    out.extend_from_slice(set.help);
    if m == Mutation::WrongHelp {
        out.push(b'X');
    }
    out.push(b'\n');
    let mut members: Vec<&[u8]> = set.members.to_vec();
    if m == Mutation::MisorderMembers {
        members.reverse();
    }
    if m == Mutation::DropMember {
        members.pop();
    }
    for member in members {
        out.extend_from_slice(b"    ");
        out.extend_from_slice(member);
        out.push(b'\n');
    }
}

fn render_mutated(case: &Case, m: Mutation) -> Outcome {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    match case {
        Case::WholeTable => {
            for (i, set) in SYSCALL_FILTER_SETS.iter().enumerate() {
                if i > 0 {
                    stdout.push(b'\n');
                }
                dump(&mut stdout, set, m);
            }
        }
        Case::Named(names) => {
            for (i, name) in names.iter().enumerate() {
                if i > 0 {
                    stdout.push(b'\n');
                }
                match syscall_filter::find(name) {
                    Some(set) => dump(&mut stdout, set, m),
                    None => {
                        if m == Mutation::SwallowNotFound {
                            continue;
                        }
                        stderr.extend_from_slice(b"Filter set \"");
                        stderr.extend_from_slice(name);
                        stderr.extend_from_slice(b"\" not found.\n");
                        return Outcome { stdout, stderr, exit: 1 };
                    }
                }
            }
        }
    }
    Outcome { stdout, stderr, exit: 0 }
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
    let label = match case {
        Case::WholeTable => "--quiet syscall-filter".to_owned(),
        Case::Named(names) => {
            let args: Vec<String> = names.iter().map(|n| String::from_utf8_lossy(n).into_owned()).collect();
            format!("syscall-filter {args:?}")
        }
    };
    format!("{label}\n  theirs {}\n  ours   {}", show(a), show(b))
}

fn cases(s: &Settings, n: usize) -> Vec<Case> {
    let valid = valid_names();
    let mut rng = Rng(s.seed | 1);
    let mut work = vec![Case::WholeTable];
    work.extend((0..n).map(|_| generate(&mut rng, &valid)));
    work
}

/// How many cases reached each behaviour the comparison relies on.
fn coverage(work: &[Case]) -> BTreeMap<&'static str, usize> {
    let mut seen: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut bump = |k| *seen.entry(k).or_default() += 1;
    for case in work {
        match case {
            Case::WholeTable => bump("whole-table"),
            Case::Named(names) => {
                if names.len() > 1 {
                    bump("multi-name");
                }
                if names.iter().any(|n| syscall_filter::find(n).is_some()) {
                    bump("valid-name");
                }
                if names.iter().any(|n| syscall_filter::find(n).is_none()) {
                    bump("invalid-name");
                }
            }
        }
    }
    seen
}

#[test]
fn syscall_filter_matches_upstream() {
    let Some(s) = settings(300) else {
        return;
    };
    let work = cases(&s, s.cases);
    let failures = parallel(&work, |case| {
        let (a, b) = (theirs(&s, case), ours(case, None));
        (a != b).then(|| describe(case, &a, &b))
    });
    let seen = coverage(&work);
    eprintln!("coverage: {seen:?}");
    if s.cases >= 100 {
        for kind in ["whole-table", "multi-name", "valid-name", "invalid-name"] {
            assert!(seen.get(kind).copied().unwrap_or(0) > 0, "no case was {kind}");
        }
    }
    report("cases", work.len(), &failures, &s.version);
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(s) = settings(300) else {
        return;
    };
    let work = cases(&s, s.cases);
    let noticed = parallel(&work, |case| {
        let a = theirs(&s, case);
        let hits: Vec<String> =
            MUTATIONS.iter().filter(|m| ours(case, Some(**m)) != a).map(|m| format!("{m:?}")).collect();
        (!hits.is_empty()).then(|| hits.join(","))
    });
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for n in noticed.iter().flat_map(|h| h.split(',')) {
        *count.entry(n.to_owned()).or_default() += 1;
    }
    eprintln!("planted bugs: differences per mutation: {count:?}");
    for m in MUTATIONS {
        assert!(
            count.get(&format!("{m:?}")).copied().unwrap_or(0) > 0,
            "the comparison does not notice the planted bug {m:?}"
        );
    }
}
