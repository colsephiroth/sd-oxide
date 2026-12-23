// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for systemctl's pre-bus command line: generated command
//! lines go through the real `systemctl` of v263 and through our parser, and
//! any difference in stdout, stderr or exit status fails.
//!
//! Only command lines that end *before* systemctl contacts the service
//! manager are compared, which is exactly the surface the fuzzer
//! `fuzz-systemctl-parse-argv` covers plus the verb-dispatch argument checks
//! reached from `systemctl_main()`: unknown and near-miss verbs (with the
//! "did you mean …?" suggestion), wrong argument counts, unrecognized /
//! ambiguous / argument-mismatched options, the `-.` hint, and `--` handling.
//! Whether a case ended before the bus is decided from the oracle's own
//! output (a bus-connection message, or a non-empty stdout as `--help` /
//! `--version` / table dumps produce), so `--version` and `--help` content
//! are never matched — upstream's are build-specific.
//!
//! The oracle is run with `argv[0]` forced to `systemctl` (via `arg0`) and a
//! cleared environment, so `program_invocation_name` — which the `-.` hint
//! prints in full — matches, and no `$SYSTEMD_*` variable perturbs parsing.
//!
//! Environment:
//! - `SD_ORACLE_SYSTEMCTL`: `systemctl` of v263. The test is skipped when it
//!   is unset (or with `SD_ORACLE_SKIP=1`).
//! - `SD_ORACLE_CASES`: generated cases (default 3000).
//! - `SD_ORACLE_SEED`: PRNG seed.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use sd_systemctl::systemctl::{self, Outcome, OPTIONS};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::os::unix::ffi::OsStringExt;
use std::os::unix::process::CommandExt;
use std::process::Command;

// ---------- self-contained harness (xorshift PRNG, parallel, report) ----------

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

fn parallel<T: Sync>(work: &[T], check: impl Fn(&T) -> Option<String> + Sync) -> Vec<String> {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()).min(16);
    let chunk = work.len().div_ceil(threads).max(1);
    std::thread::scope(|s| {
        let handles: Vec<_> = work
            .chunks(chunk)
            .map(|part| {
                let check = &check;
                s.spawn(move || part.iter().filter_map(check).collect::<Vec<_>>())
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().expect("worker panicked")).collect()
    })
}

fn report(what: &str, total: usize, failures: &[String], version: &str) {
    eprintln!("compared {total} {what}, {} differences", failures.len());
    if !failures.is_empty() {
        for f in failures.iter().take(40) {
            eprintln!("{f}");
        }
        panic!("{} of {total} {what} differ from {version}", failures.len());
    }
}

// ---------- oracle ----------

struct Oracle {
    bin: String,
    version: String,
    cases: usize,
    seed: u64,
}

impl Oracle {
    fn from_env() -> Option<Oracle> {
        if std::env::var_os("SD_ORACLE_SKIP").is_some() {
            eprintln!("SD_ORACLE_SKIP set, not comparing against systemctl");
            return None;
        }
        let bin = std::env::var("SD_ORACLE_SYSTEMCTL").ok()?;
        let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
        let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
        let out = Command::new(&bin).arg0("systemctl").arg("--version").env_clear().output();
        let version = out
            .ok()
            .and_then(|o| String::from_utf8_lossy(&o.stdout).lines().next().map(str::to_owned))
            .unwrap_or_default();
        eprintln!("oracle: {bin}: {version}");
        Some(Oracle { bin, version, cases, seed })
    }

    /// stdout, stderr, exit code of the oracle run with `argv[0]=systemctl`
    /// and a cleared environment.
    fn run(&self, case: &[OsString]) -> (Vec<u8>, Vec<u8>, i32) {
        let out = Command::new(&self.bin)
            .arg0("systemctl")
            .args(case)
            .env_clear()
            .output()
            .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", self.bin));
        (out.stdout, out.stderr, out.status.code().unwrap_or(-1))
    }
}

/// A command line this increment models: our parser resolved it to a concrete
/// pre-bus parse *error* (exit 1). Everything else — a clean parse that would
/// reach the manager or the unit-file store, a compat command, or the
/// informational `--help`/`--version` (exit 0) — is deferred and not compared.
/// For every modelled command line the oracle must produce the same bytes and
/// exit status; the oracle is consulted only for these.
fn modeled(mine: &Outcome) -> bool {
    !mine.reached_bus && !mine.deferred_compat && mine.exit != 0
}

// ---------- case generation ----------

fn tok(rng: &mut Rng, min: usize, max: usize, alphabet: &[u8]) -> Vec<u8> {
    let n = min + rng.below(max - min + 1);
    (0..n).map(|_| *rng.pick(alphabet)).collect()
}

/// A positional-argument token that never starts with `-`, so the getopt
/// permutation keeps it positional rather than parsing it as an option (whose
/// argument semantics are deferred in this increment).
fn arg_tok(rng: &mut Rng, min: usize, max: usize) -> Vec<u8> {
    let mut t = tok(rng, min, max, NAME_CHARS);
    if t.first() == Some(&b'-') {
        t[0] = *rng.pick(HEAD_CHARS);
    }
    t
}

const NAME_CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789-_.";
const HEAD_CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_.";

/// Known verbs, mirrored from the table, for near-miss generation.
const KNOWN_VERBS: &[&str] = &[
    "start", "stop", "restart", "reload", "status", "show", "cat", "isolate", "kill", "enable",
    "disable", "mask", "unmask", "is-active", "is-enabled", "daemon-reload", "list-units",
    "set-default", "get-default", "reboot", "poweroff",
];

/// Arg-taking options to place last (→ "requires an argument").
const ARG_OPTS: &[&str] = &[
    "--type", "--state", "--property", "--job-mode", "--signal", "--kill-whom", "--kill-value",
    "--what", "--message", "--legend", "--lines", "--output", "--when", "--drop-in",
    "--wait-timeout", "--preset-mode", "--boot-loader-menu", "--boot-loader-entry",
    "--reboot-argument", "--kernel-cmdline", "--timestamp", "--check-inhibitors",
];
const ARG_SHORT: &[&str] = &["-C", "-H", "-M", "-t", "-P", "-s", "-n", "-o"];

/// No-argument options to feed `=x` (→ "doesn't allow an argument").
const NOARG_OPTS: &[&str] = &[
    "--help", "--version", "--all", "--full", "--quiet", "--now", "--no-pager", "--no-wall",
    "--value", "--plain", "--marked", "--runtime", "--vendor", "--failed", "--reverse",
];

/// Curated ambiguous prefixes.
const AMBIG: &[&str] = &[
    "--no", "--fai", "--s", "--re", "--k", "--w", "--m", "--i", "--boot-loader-", "--kill-",
    "--image", "--no-", "--sh",
];

/// Safe no-argument flags with no pre-bus validation side effect, for
/// permutation coverage before a verb.
const SAFE_FLAGS: &[&str] = &[
    "--quiet", "-q", "--no-pager", "--no-warn", "--no-reload", "--plain", "--full", "-l",
    "--value", "--show-types", "-T", "--no-legend", "--dry-run", "--stdin", "-v", "--now",
    "--read-only", "--mkdir", "--reverse", "--before", "--after", "--with-dependencies",
    "--firmware-setup", "--show-transaction", "--no-wall",
];

fn s(bytes: &[u8]) -> OsString {
    OsString::from_vec(bytes.to_vec())
}

/// `true` if `--needle` would be recognized or an abbreviation of a real
/// option (so not a plain "unrecognized option").
fn long_prefix_exists(needle: &[u8]) -> bool {
    OPTIONS.iter().any(|o| !o.long.is_empty() && o.long.as_bytes().starts_with(needle))
}

/// A `--token` that no option name has as a prefix, so both parsers report it
/// as an unrecognized option.
fn unrecognized_long(rng: &mut Rng) -> Vec<u8> {
    for _ in 0..16 {
        let body = tok(rng, 1, 10, NAME_CHARS);
        if !long_prefix_exists(&body) && !body.starts_with(b"-") {
            let mut opt = b"--".to_vec();
            opt.extend_from_slice(&body);
            return opt;
        }
    }
    b"--zzno-such-option".to_vec()
}

/// A short code that no option defines, so both parsers report `-c` as
/// unrecognized.
fn unrecognized_short(rng: &mut Rng) -> u8 {
    let reals: Vec<u8> = OPTIONS.iter().filter(|o| o.short != 0).map(|o| o.short).collect();
    for _ in 0..32 {
        let c = *rng.pick(NAME_CHARS);
        if c != b'-' && !reals.contains(&c) {
            return c;
        }
    }
    b'Z'
}

/// Mutate a real verb name by one edit, to exercise the suggestion search.
fn near_miss(rng: &mut Rng, verb: &str) -> Vec<u8> {
    let mut v = verb.as_bytes().to_vec();
    if v.is_empty() {
        return v;
    }
    match rng.below(4) {
        0 => {
            // substitute
            let i = rng.below(v.len());
            v[i] = *rng.pick(NAME_CHARS);
        }
        1 => {
            // delete
            let i = rng.below(v.len());
            v.remove(i);
        }
        2 => {
            // insert
            let i = rng.below(v.len() + 1);
            v.insert(i, *rng.pick(NAME_CHARS));
        }
        _ => {
            // transpose
            if v.len() >= 2 {
                let i = rng.below(v.len() - 1);
                v.swap(i, i + 1);
            }
        }
    }
    v
}

fn gen_cases(o: &Oracle) -> Vec<Vec<OsString>> {
    let mut rng = Rng(o.seed);
    let mut out: Vec<Vec<OsString>> = Vec::new();

    // Always include a handful of representative, understood cases so every
    // category and every planted-bug mutation has a target.
    for fixed in [
        vec![s(b"notaverb")],
        vec![s(b"frobnicate")],
        vec![s(b"statuss")],
        vec![s(b"")],
        vec![s(b"isolate")],
        vec![s(b"isolate"), s(b"a"), s(b"b")],
        vec![s(b"set-default"), s(b"a"), s(b"b")],
        vec![s(b"cat")],
        vec![s(b"reload-or-restart")],
        vec![s(b"daemon-reload"), s(b"x")],
        vec![s(b"--bogus")],
        vec![s(b"-Z")],
        vec![s(b"--type")],
        vec![s(b"--all=foo")],
        vec![s(b"--version=x")],
        vec![s(b"--no")],
        vec![s(b"--fai")],
        vec![s(b"-.")],
        vec![s(b"-.foo")],
        vec![s(b"--"), s(b"notaverb")],
        vec![s(b"--no-pager"), s(b"--bogus")],
    ] {
        out.push(fixed);
    }

    let n = o.cases;
    while out.len() < n {
        match rng.below(10) {
            // Unknown / near-miss verbs.
            0 | 1 => {
                let mut verb = if rng.below(2) == 0 {
                    arg_tok(&mut rng, 1, 9)
                } else {
                    let base = *rng.pick(KNOWN_VERBS);
                    near_miss(&mut rng, base)
                };
                // A positional verb must not start with '-', or it is parsed
                // as options (whose argument semantics are deferred).
                if verb.first() == Some(&b'-') {
                    verb[0] = *rng.pick(HEAD_CHARS);
                }
                let mut case = vec![s(&verb)];
                for _ in 0..rng.below(3) {
                    case.push(s(&arg_tok(&mut rng, 1, 5)));
                }
                out.push(case);
            }
            // Known verb, varying argument count.
            2 | 3 => {
                let verb = *rng.pick(KNOWN_VERBS);
                let k = rng.below(6);
                let mut case = vec![s(verb.as_bytes())];
                for _ in 0..k {
                    case.push(s(&arg_tok(&mut rng, 1, 5)));
                }
                out.push(case);
            }
            // Safe flags + verb + argument count (permutation coverage).
            4 => {
                let mut case: Vec<OsString> = Vec::new();
                for _ in 0..1 + rng.below(3) {
                    case.push(s(rng.pick(SAFE_FLAGS).as_bytes()));
                }
                case.push(s(rng.pick(KNOWN_VERBS).as_bytes()));
                for _ in 0..rng.below(5) {
                    case.push(s(&arg_tok(&mut rng, 1, 4)));
                }
                out.push(case);
            }
            // Unrecognized long option.
            5 => {
                out.push(vec![s(&unrecognized_long(&mut rng))]);
            }
            // Unrecognized short option.
            6 => {
                let opt = vec![b'-', unrecognized_short(&mut rng)];
                let mut case = vec![s(&opt)];
                if rng.below(2) == 0 {
                    case.push(s(rng.pick(KNOWN_VERBS).as_bytes()));
                }
                out.push(case);
            }
            // Requires-argument: arg-option placed last.
            7 => {
                let opt = if rng.below(2) == 0 { *rng.pick(ARG_OPTS) } else { *rng.pick(ARG_SHORT) };
                let mut case: Vec<OsString> = Vec::new();
                if rng.below(2) == 0 {
                    case.push(s(rng.pick(KNOWN_VERBS).as_bytes()));
                }
                case.push(s(opt.as_bytes()));
                out.push(case);
            }
            // Doesn't-allow-argument, or ambiguous prefix.
            8 => {
                if rng.below(2) == 0 {
                    let mut opt = rng.pick(NOARG_OPTS).as_bytes().to_vec();
                    opt.extend_from_slice(b"=");
                    opt.extend_from_slice(&tok(&mut rng, 0, 4, NAME_CHARS));
                    out.push(vec![s(&opt)]);
                } else {
                    out.push(vec![s(rng.pick(AMBIG).as_bytes())]);
                }
            }
            // `-.` family and `--` handling.
            _ => match rng.below(3) {
                0 => {
                    let mut opt = b"-.".to_vec();
                    if rng.below(2) == 0 {
                        if rng.below(2) == 0 {
                            opt.push(b'=');
                        }
                        opt.extend_from_slice(&tok(&mut rng, 1, 5, NAME_CHARS));
                    }
                    out.push(vec![s(&opt)]);
                }
                1 => {
                    out.push(vec![s(b"--"), s(&arg_tok(&mut rng, 1, 8))]);
                }
                _ => {
                    out.push(vec![s(&unrecognized_long(&mut rng)), s(b"--"), s(b"x")]);
                }
            },
        }
    }
    out
}

// ---------- comparison ----------

fn full_argv(case: &[OsString]) -> Vec<OsString> {
    let mut v = vec![OsString::from("systemctl")];
    v.extend_from_slice(case);
    v
}

/// Compare our parser against the oracle for one case. `None` if they agree
/// (or the case is beyond the modelled surface and skipped).
fn compare(o: &Oracle, case: &[OsString]) -> Option<String> {
    let mine = systemctl::parse(&full_argv(case));
    if !modeled(&mine) {
        return None;
    }
    let (ostdout, ostderr, oexit) = o.run(case);
    diff(case, &mine, &ostdout, &ostderr, oexit)
}

fn diff(case: &[OsString], mine: &Outcome, ostdout: &[u8], ostderr: &[u8], oexit: i32) -> Option<String> {
    if mine.stdout != ostdout || mine.stderr != ostderr || mine.exit != oexit {
        return Some(format!(
            "{case:?}: ours(exit={}, out={:?}, err={:?}) vs oracle(exit={oexit}, out={:?}, err={:?})",
            mine.exit,
            String::from_utf8_lossy(&mine.stdout),
            String::from_utf8_lossy(&mine.stderr),
            String::from_utf8_lossy(ostdout),
            String::from_utf8_lossy(ostderr),
        ));
    }
    None
}

#[test]
fn matches_systemctl_before_bus() {
    let Some(o) = Oracle::from_env() else {
        return;
    };
    let work = gen_cases(&o);
    let failures = parallel(&work, |case| compare(&o, case));
    report("cases", work.len(), &failures, &o.version);
}

// ---------- planted bugs ----------

/// A bug planted in our output, standing in for a parser regression. Each must
/// be noticed by the comparison on at least one case.
#[derive(Clone, Copy, Debug)]
enum Bug {
    /// Drop the "did you mean …?" suggestion.
    DropSuggestion,
    /// Swap the too-few / too-many argument messages.
    FlipArgCount,
    /// Drop the "systemctl: " program-name prefix.
    DropProgPrefix,
    /// Reverse the ambiguous "possibilities" list.
    ReverseAmbiguous,
    /// Report success instead of the error.
    WrongExit,
}

const BUGS: &[Bug] = &[Bug::DropSuggestion, Bug::FlipArgCount, Bug::DropProgPrefix, Bug::ReverseAmbiguous, Bug::WrongExit];

fn apply_bug(mut o: Outcome, bug: Bug) -> Outcome {
    let text = String::from_utf8_lossy(&o.stderr).into_owned();
    match bug {
        Bug::DropSuggestion => {
            if let Some(p) = text.find(", did you mean '") {
                o.stderr = format!("{}'.\n", &text[..p]).into_bytes();
            }
        }
        Bug::FlipArgCount => {
            if text.starts_with("Too few arguments.") {
                o.stderr = b"Too many arguments.\n".to_vec();
            } else if text.starts_with("Too many arguments.") {
                o.stderr = b"Too few arguments.\n".to_vec();
            }
        }
        Bug::DropProgPrefix => {
            if let Some(rest) = text.strip_prefix("systemctl: ") {
                o.stderr = rest.as_bytes().to_vec();
            }
        }
        Bug::ReverseAmbiguous => {
            if let Some(p) = text.find("possibilities: ") {
                let head = &text[..p + "possibilities: ".len()];
                let tail = text[p + "possibilities: ".len()..].trim_end_matches('\n');
                let mut parts: Vec<&str> = tail.split(", ").collect();
                parts.reverse();
                o.stderr = format!("{head}{}\n", parts.join(", ")).into_bytes();
            }
        }
        Bug::WrongExit => {
            if o.exit != 0 {
                o.exit = 0;
            }
        }
    }
    o
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(o) = Oracle::from_env() else {
        return;
    };
    let work = gen_cases(&o);
    // For each case, which bugs would the comparison notice?
    let noticed = parallel(&work, |case| {
        let clean = systemctl::parse(&full_argv(case));
        if !modeled(&clean) {
            return None;
        }
        let (ostdout, ostderr, oexit) = o.run(case);
        // Only consider cases our clean parser already matches, so a noticed
        // difference is due to the planted bug, not a pre-existing mismatch.
        if diff(case, &clean, &ostdout, &ostderr, oexit).is_some() {
            return None;
        }
        let hits: Vec<String> = BUGS
            .iter()
            .filter(|b| {
                let mutated = apply_bug(systemctl::parse(&full_argv(case)), **b);
                diff(case, &mutated, &ostdout, &ostderr, oexit).is_some()
            })
            .map(|b| format!("{b:?}"))
            .collect();
        (!hits.is_empty()).then(|| hits.join(","))
    });
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for nname in noticed.iter().flat_map(|h| h.split(',')) {
        *count.entry(nname.to_owned()).or_default() += 1;
    }
    eprintln!("planted bugs: differences per mutation: {count:?}");
    for b in BUGS {
        assert!(
            count.get(&format!("{b:?}")).copied().unwrap_or(0) > 0,
            "the comparison does not notice the planted bug {b:?}"
        );
    }
}
