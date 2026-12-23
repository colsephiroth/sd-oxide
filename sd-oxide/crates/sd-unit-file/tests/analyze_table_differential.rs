// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the `systemd-analyze` table verbs (`exit-status`,
//! `architectures`, `capability`): the same arguments into v263's
//! `systemd-analyze` and into [`sd_unit_file::analyze`], comparing stdout,
//! stderr and exit status. The oracle is the binary `SD_ORACLE_ANALYZE`
//! names; the test returns (a skip) when it is unset or `SD_ORACLE_SKIP`
//! is set.
//!
//! The oracle is always run with an empty environment and its output
//! captured through a pipe, so systemd renders its tables unconstrained (no
//! width shrinking or ellipsization) and without colour — the case the port
//! covers.
//!
//! Positional arguments that begin with `-` are left out: `systemd-analyze`
//! hands those to `getopt_long` as options, which is the command-line
//! front end, not the table port.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::analyze::{self, Output};
use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

/// The three verbs under test.
#[derive(Clone, Copy, Debug)]
enum Verb {
    ExitStatus,
    Architectures,
    Capability,
}

impl Verb {
    fn name(self) -> &'static str {
        match self {
            Verb::ExitStatus => "exit-status",
            Verb::Architectures => "architectures",
            Verb::Capability => "capability",
        }
    }

    fn run(self, args: &[Vec<u8>]) -> Output {
        match self {
            Verb::ExitStatus => analyze::exit_status(args),
            Verb::Architectures => analyze::architectures(args),
            Verb::Capability => analyze::capabilities(args),
        }
    }
}

/// One case: a verb and its positional arguments.
struct Case {
    verb: Verb,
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

/// Run the oracle on a case: its stdout, stderr and whether it exited 0.
fn theirs(bin: &OsStr, case: &Case) -> (Vec<u8>, Vec<u8>, bool) {
    let out = Command::new(bin)
        .arg(case.verb.name())
        .args(case.args.iter().map(|a| OsStr::from_bytes(a)))
        .env_clear()
        .output()
        .unwrap_or_else(|e| panic!("cannot run oracle: {e}"));
    (out.stdout, out.stderr, out.status.success())
}

/// Compare one case, returning a description when ours and the oracle differ.
fn compare(bin: &OsStr, case: &Case) -> Option<String> {
    let ours = case.verb.run(&case.args);
    let (their_out, their_err, their_ok) = theirs(bin, case);
    if ours.stdout == their_out && ours.stderr == their_err && ours.success == their_ok {
        return None;
    }
    Some(format!(
        "{} {:?}\n  ours:   ok={} out={:?} err={:?}\n  theirs: ok={} out={:?} err={:?}",
        case.verb.name(),
        case.args.iter().map(|a| String::from_utf8_lossy(a).into_owned()).collect::<Vec<_>>(),
        ours.success,
        String::from_utf8_lossy(&ours.stdout),
        String::from_utf8_lossy(&ours.stderr),
        their_ok,
        String::from_utf8_lossy(&their_out),
        String::from_utf8_lossy(&their_err),
    ))
}

// ---------------------------------------------------------------------------
// Case generation.
// ---------------------------------------------------------------------------

/// Decimal/hex/octal/binary renderings of a small number, plus a few
/// out-of-range and malformed tokens, as byte arguments.
fn number_tokens(rng: &mut Rng) -> Vec<u8> {
    let n = rng.below(300); // spans valid and out-of-range values
    match rng.below(8) {
        0 => format!("{n}"),
        1 => format!("0x{n:x}"),
        2 => format!("0o{n:o}"),
        3 => format!("0b{n:b}"),
        4 => format!("+{n}"),
        5 => format!("0{n:o}"), // leading-zero octal
        6 => format!("{n} "),   // trailing space -> malformed
        _ => format!("{n}x"),   // trailing junk -> malformed
    }
    .into_bytes()
}

/// A short random ASCII letter token (almost always an unknown name).
fn junk_token(rng: &mut Rng) -> Vec<u8> {
    let len = 1 + rng.below(8);
    (0..len).map(|_| b"abcdefghijklmnopqrstuvwxyz_ABCDEFGHIJKLMNOPQRSTUVWXYZ"[rng.below(52)]).collect()
}

/// One argument token for `verb`.
fn gen_arg(rng: &mut Rng, verb: Verb) -> Vec<u8> {
    match verb {
        Verb::ExitStatus => match rng.below(4) {
            0 => sd_unit_file::exit_status::MAPPINGS[rng.below(sd_unit_file::exit_status::MAPPINGS.len())]
                .1
                .as_bytes()
                .to_vec(),
            1 => number_tokens(rng),
            2 => junk_token(rng),
            _ => {
                // A case variant of a real name (should not match).
                let name = sd_unit_file::exit_status::MAPPINGS[rng.below(sd_unit_file::exit_status::MAPPINGS.len())].1;
                name.to_ascii_lowercase().into_bytes()
            }
        },
        Verb::Architectures => match rng.below(4) {
            0 => {
                let n = rng.below(sd_unit_file::architecture::NAMES.len());
                sd_unit_file::architecture::NAMES[n].as_bytes().to_vec()
            }
            1 => rng.pick(&[&b"native"[..], b"uname", b"secondary"]).to_vec(),
            2 => junk_token(rng),
            _ => {
                let n = rng.below(sd_unit_file::architecture::NAMES.len());
                sd_unit_file::architecture::NAMES[n].to_ascii_uppercase().into_bytes()
            }
        },
        Verb::Capability => match rng.below(4) {
            0 => {
                let n = rng.below(sd_unit_file::capability::CAPABILITIES.len());
                sd_unit_file::capability::CAPABILITIES[n].as_bytes().to_vec()
            }
            1 => number_tokens(rng),
            2 => junk_token(rng),
            _ => {
                let n = rng.below(sd_unit_file::capability::CAPABILITIES.len());
                sd_unit_file::capability::CAPABILITIES[n].to_ascii_uppercase().into_bytes()
            }
        },
    }
}

/// All the cases: a whole-dump per verb, then random argument lists. Any
/// token starting with `-` is dropped (see the module note).
fn cases(seed: u64, count: usize) -> Vec<Case> {
    let verbs = [Verb::ExitStatus, Verb::Architectures, Verb::Capability];
    let mut out: Vec<Case> = verbs.iter().map(|&verb| Case { verb, args: Vec::new() }).collect();
    let mut rng = Rng(seed);
    for _ in 0..count {
        let verb = verbs[rng.below(verbs.len())];
        let n = rng.below(4);
        let args: Vec<Vec<u8>> =
            (0..n).map(|_| gen_arg(&mut rng, verb)).filter(|a| a.first() != Some(&b'-')).collect();
        out.push(Case { verb, args });
    }
    out
}

#[test]
fn analyze_table_differential() {
    let Some(bin) = oracle() else {
        return;
    };
    let count = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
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
    let mut o = case.verb.run(&case.args);
    match mutation {
        "drop-last" => {
            o.stdout.pop();
        }
        "flip-success" => o.success = !o.success,
        "extra-line" => o.stdout.extend_from_slice(b"EXTRA\n"),
        "blank-stderr" => o.stderr.clear(),
        "swap-digit" => {
            // Turn the first ASCII digit in stdout into a different one.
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
    // A smaller set is plenty to catch a systematic break.
    let cases = cases(0x00C0_FFEE, 400);
    let noticed = std::sync::Mutex::new(std::collections::BTreeMap::<&str, usize>::new());
    parallel(&cases, |case| {
        let (their_out, their_err, their_ok) = theirs(&bin, case);
        for m in MUTATIONS {
            let o = ours_mutated(case, m);
            let differs = o.stdout != their_out || o.stderr != their_err || o.success != their_ok;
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
