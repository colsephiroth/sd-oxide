// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test: generated strings go through upstream's
//! `systemd-escape` and through our code, and any difference fails.
//!
//! Environment:
//! - `SD_ORACLE_ESCAPE`: path of the `systemd-escape` to compare against
//!   (default: `systemd-escape` from `$PATH`).
//! - `SD_ORACLE_CASES`: cases per mode (default 2000, four modes).
//! - `SD_ORACLE_SEED`: PRNG seed (default fixed, so runs are reproducible).
//! - `SD_ORACLE_SKIP=1`: skip, for builds on machines without systemd.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use sd_unit_file::name;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

/// xorshift64*, so the test needs no dependency.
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
    fn pick<'a>(&mut self, items: &[&'a [u8]]) -> &'a [u8] {
        items[self.below(items.len())]
    }
}

/// Fragments that steer generation towards the interesting code paths.
const FRAGMENTS: &[&[u8]] = &[
    b"/", b"/", b"/", b"//", b".", b"..", b"./", b"/.", b"/../", b"-", b"-", b"\\", b"\\x", b"\\x2d",
    b"\\x2f", b"\\x00", b"\\x2", b"\\X41", b"\\xZZ", b"\\x2E", b"@", b":", b"_", b" ", b"\t", b"a",
    b"foo", b"Bar", b"0", b"9", b"dev", b"sda1", b".service", b".mount", b"\xc3\xa4", b"\xe2\x82\xac",
    b"\xff", b"\x80", b"\x01", b"\x7f", b"*", b"?", b"[", b"%", b"$", b"'", b"\"", b"=", b"#", b";",
];

fn gen_case(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    match rng.below(20) {
        // Empty and tiny inputs.
        0 => {
            if rng.below(3) > 0 {
                out.extend_from_slice(rng.pick(FRAGMENTS));
            }
        }
        // Fully random bytes, no NUL (an argv string cannot hold one).
        1 | 2 => {
            for _ in 0..rng.below(40) {
                out.push(1 + rng.below(255) as u8);
            }
        }
        // Long components and long paths, around NAME_MAX and PATH_MAX.
        3 => {
            let comp = [254, 255, 256, 300][rng.below(4)];
            let reps = [1, 2, 15, 16, 17][rng.below(5)];
            for _ in 0..reps {
                out.push(b'/');
                out.extend(std::iter::repeat_n(b'a', comp));
            }
        }
        // Path shaped.
        4..=9 => {
            if rng.below(4) > 0 {
                out.push(b'/');
            }
            for _ in 0..rng.below(8) {
                out.extend_from_slice(rng.pick(FRAGMENTS));
                if rng.below(2) == 0 {
                    out.push(b'/');
                }
            }
        }
        // Fragment soup.
        _ => {
            for _ in 0..1 + rng.below(12) {
                out.extend_from_slice(rng.pick(FRAGMENTS));
            }
        }
    }
    out.retain(|&b| b != 0);
    out
}

#[derive(Clone, Copy, Debug)]
enum Mode {
    Escape,
    PathEscape,
    Unescape,
    PathUnescape,
}

impl Mode {
    fn flags(self) -> &'static [&'static str] {
        match self {
            Mode::Escape => &[],
            Mode::PathEscape => &["--path"],
            Mode::Unescape => &["--unescape"],
            Mode::PathUnescape => &["--unescape", "--path"],
        }
    }

    /// `None` where upstream exits with an error.
    fn ours(self, input: &[u8]) -> Option<Vec<u8>> {
        match self {
            Mode::Escape => Some(name::escape(input).into_bytes()),
            Mode::PathEscape => name::path_escape(input).ok().map(String::into_bytes),
            Mode::Unescape => name::unescape(input).ok(),
            Mode::PathUnescape => name::path_unescape(input).ok(),
        }
    }

    fn oracle(self, bin: &str, input: &[u8]) -> Option<Vec<u8>> {
        let out = Command::new(bin)
            .args(self.flags())
            .arg("--")
            .arg(OsStr::from_bytes(input))
            .output()
            .unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
        if !out.status.success() {
            return None;
        }
        let mut stdout = out.stdout;
        assert_eq!(stdout.pop(), Some(b'\n'), "oracle output must end in a newline");
        Some(stdout)
    }
}

fn show(b: &Option<Vec<u8>>) -> String {
    match b {
        Some(b) => format!("Ok({:?})", String::from_utf8_lossy(b)),
        None => "Err".to_owned(),
    }
}

#[test]
fn matches_systemd_escape() {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against systemd-escape");
        return;
    }
    let bin = std::env::var("SD_ORACLE_ESCAPE").unwrap_or_else(|_| "systemd-escape".to_owned());
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(2000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);

    let version = Command::new(&bin)
        .arg("--version")
        .output()
        .unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
    let version = String::from_utf8_lossy(&version.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {bin}: {version}");

    let mut rng = Rng(seed | 1);
    let mut work = Vec::new();
    for mode in [Mode::Escape, Mode::PathEscape, Mode::Unescape, Mode::PathUnescape] {
        for _ in 0..cases {
            let mut input = gen_case(&mut rng);
            // Half of the unescape inputs are real escaped names, sometimes
            // damaged, so the success path gets exercised too.
            if matches!(mode, Mode::Unescape | Mode::PathUnescape) && rng.below(2) == 0 {
                input = name::escape(&input).into_bytes();
                if rng.below(4) == 0 && !input.is_empty() {
                    let at = rng.below(input.len());
                    input[at] = *rng.pick(FRAGMENTS).first().unwrap_or(&b'x');
                }
            }
            work.push((mode, input));
        }
    }

    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()).min(16);
    let chunk = work.len().div_ceil(threads).max(1);
    let failures: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = work
            .chunks(chunk)
            .map(|part| {
                let bin = &bin;
                s.spawn(move || {
                    let mut bad = Vec::new();
                    for (mode, input) in part {
                        let theirs = mode.oracle(bin, input);
                        let ours = mode.ours(input);
                        if theirs != ours {
                            bad.push(format!(
                                "{mode:?} {:?}\n    upstream: {}\n    ours:     {}",
                                String::from_utf8_lossy(input),
                                show(&theirs),
                                show(&ours)
                            ));
                        }
                    }
                    bad
                })
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().expect("worker panicked")).collect()
    });

    eprintln!("compared {} cases, {} differences", work.len(), failures.len());
    if !failures.is_empty() {
        for f in failures.iter().take(40) {
            eprintln!("{f}");
        }
        panic!("{} of {} cases differ from {version}", failures.len(), work.len());
    }
}
