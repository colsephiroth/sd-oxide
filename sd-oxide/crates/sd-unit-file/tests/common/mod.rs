// SPDX-License-Identifier: LGPL-2.1-or-later
//! Shared by the differential tests: a PRNG, running `systemd-escape`, and
//! comparing many cases in parallel.

#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

/// xorshift64*, so the tests need no dependency.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn pick<'a, T: ?Sized>(&mut self, items: &[&'a T]) -> &'a T {
        items[self.below(items.len())]
    }
}

/// Settings shared by the differential tests, from the environment.
pub struct Oracle {
    pub bin: String,
    pub version: String,
    pub cases: usize,
    pub seed: u64,
}

impl Oracle {
    /// `None` when `SD_ORACLE_SKIP` is set.
    pub fn from_env(default_cases: usize) -> Option<Oracle> {
        if std::env::var_os("SD_ORACLE_SKIP").is_some() {
            eprintln!("SD_ORACLE_SKIP set, not comparing against systemd-escape");
            return None;
        }
        let bin = std::env::var("SD_ORACLE_ESCAPE").unwrap_or_else(|_| "systemd-escape".to_owned());
        let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
        let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
        let out = Command::new(&bin)
            .arg("--version")
            .output()
            .unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
        let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
        eprintln!("oracle: {bin}: {version}");
        Some(Oracle { bin, version, cases, seed })
    }

    /// Run the oracle with `flags`, then `--` and `input`. `None` where it
    /// exits with an error; otherwise stdout without the final newline.
    pub fn run(&self, flags: &[OsString], input: &[u8]) -> Option<Vec<u8>> {
        let out = Command::new(&self.bin)
            .args(flags)
            .arg("--")
            .arg(OsStr::from_bytes(input))
            .output()
            .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", self.bin));
        if !out.status.success() {
            return None;
        }
        let mut stdout = out.stdout;
        assert_eq!(stdout.pop(), Some(b'\n'), "oracle output must end in a newline");
        Some(stdout)
    }
}

pub fn show(b: &Option<Vec<u8>>) -> String {
    match b {
        Some(b) => format!("Ok({:?})", String::from_utf8_lossy(b)),
        None => "Err".to_owned(),
    }
}

/// Run `check` over `work` on several threads and collect the failure
/// reports it returns.
pub fn parallel<T: Sync>(work: &[T], check: impl Fn(&T) -> Option<String> + Sync) -> Vec<String> {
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

/// Print the summary line `tools/stats.sh` reads, the first failures, and
/// fail the test if there are any.
pub fn report(what: &str, total: usize, failures: &[String], version: &str) {
    eprintln!("compared {total} {what}, {} differences", failures.len());
    if !failures.is_empty() {
        for f in failures.iter().take(40) {
            eprintln!("{f}");
        }
        panic!("{} of {total} {what} differ from {version}", failures.len());
    }
}

/// The unit file corpus: the directory `SD_CORPUS` names, or the one in
/// this repository (`sd-oxide/corpus`) when the variable is not set and
/// that directory is there.
#[allow(dead_code)]
pub fn corpus_dir() -> Option<std::path::PathBuf> {
    if let Some(dir) = std::env::var_os("SD_CORPUS") {
        return Some(std::path::PathBuf::from(dir));
    }
    let own = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus");
    own.join("provenance.jsonl").is_file().then_some(own)
}
