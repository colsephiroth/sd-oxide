// SPDX-License-Identifier: LGPL-2.1-or-later
//! Shared by the differential tests: a PRNG, running `systemd-escape`, and
//! comparing many cases in parallel.

#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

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

/// The program `tools/oracle/build-NAME.sh` makes: the one `variable`
/// names or, where it is not set, one built here from the v263 build in
/// `SD_ORACLE_LIBSYSTEMD`, which `tools/gate.sh` sets. `None`, with a line
/// that says so, when neither is there or with `SD_ORACLE_SKIP`.
pub fn built_oracle(name: &str, variable: &str) -> Option<OsString> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against {name}");
        return None;
    }
    if let Some(bin) = std::env::var_os(variable) {
        return Some(bin);
    }
    let Some(build) = std::env::var_os("SD_ORACLE_LIBSYSTEMD") else {
        eprintln!("neither {variable} nor SD_ORACLE_LIBSYSTEMD set, not comparing against {name}");
        return None;
    };
    // Once per test program: its tests run at the same time.
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    let bin = BUILT.get_or_init(|| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let dir = root.join("target/oracles");
        std::fs::create_dir_all(&dir).unwrap();
        let (out, script) = (dir.join(name), root.join(format!("tools/oracle/build-{name}.sh")));
        // The libraries of that build are linked as they are: it is not
        // ours to change.
        let run = Command::new(&script)
            .arg(&build)
            .arg(&out)
            .env("SD_ORACLE_NO_NINJA", "1")
            .output()
            .unwrap_or_else(|e| panic!("cannot run {}: {e}", script.display()));
        assert!(run.status.success(), "{} failed: {}", script.display(), String::from_utf8_lossy(&run.stderr));
        out
    });
    Some(bin.clone().into_os_string())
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

// ---------------------------------------------------------------------------
// Generated time zone files.
//
// The TZif builder and the POSIX `TZ` string generator used by
// `tz_differential`, `calendar_differential` and `time_differential`. It
// lives here so the three tests feed glibc and the port the same bytes
// without each repeating the builder.

fn be32(v: i32, out: &mut Vec<u8>) {
    out.extend_from_slice(&v.to_be_bytes());
}

/// A zone file: version 1, or version 2 with the same data again in 64
/// bits and a `TZ` string. `damaged` is for damage glibc puts up with.
pub fn zone_file(rng: &mut Rng, with_leaps: bool, damaged: bool) -> Vec<u8> {
    let ntypes = 1 + rng.below(4);
    let nabbr = 1 + rng.below(3);
    let mut chars = Vec::new();
    let mut abbr_at = Vec::new();
    for i in 0..nabbr {
        abbr_at.push(chars.len() as u8);
        let n = if rng.below(8) == 0 { 0 } else { 3 + rng.below(3) };
        for k in 0..n {
            chars.push(b'A' + ((i * 7 + k * 3 + rng.below(3)) % 26) as u8);
        }
        chars.push(0);
    }
    if damaged && rng.below(3) == 0 {
        // No NUL at the end of the last abbreviation.
        chars.pop();
    } else if damaged && rng.below(2) == 0 {
        // An index right behind the abbreviations, which glibc takes.
        let last = abbr_at.len() - 1;
        abbr_at[last] = chars.len() as u8;
    }
    let types: Vec<(i32, u8, u8)> = (0..ntypes)
        .map(|_| {
            let off = match rng.below(6) {
                0 => 0,
                1 => 3600 * (rng.below(27) as i32 - 13),
                2 => 900 * (rng.below(100) as i32 - 50),
                3 => rng.below(200_000) as i32 - 100_000,
                _ => 1800 * (rng.below(48) as i32 - 24),
            };
            (off, (rng.below(3) == 0) as u8, abbr_at[rng.below(nabbr)])
        })
        .collect();
    let ntrans = match rng.below(5) {
        0 => 0,
        1 => 1,
        2 => 2 + rng.below(4),
        _ => 5 + rng.below(60),
    };
    let mut t: i64 = match rng.below(3) {
        0 => -2_000_000_000 + rng.below(1_000_000_000) as i64,
        1 => rng.below(1_000_000_000) as i64,
        _ => -100_000_000 + rng.below(200_000_000) as i64,
    };
    let mut trans: Vec<(i64, u8)> = Vec::new();
    for _ in 0..ntrans {
        trans.push((t, rng.below(ntypes) as u8));
        t += match rng.below(5) {
            0 => 1 + rng.below(7200) as i64,
            1 => 601_200,
            2 => 15_778_476 + rng.below(100) as i64 - 50,
            _ => 1_000_000 + rng.below(40_000_000) as i64,
        };
    }
    let mut leaps: Vec<(i64, i32)> = Vec::new();
    if with_leaps {
        let mut lt = trans.first().map_or(0, |x| x.0) + rng.below(50_000_000) as i64;
        let mut corr = 0;
        for _ in 0..1 + rng.below(5) {
            corr += if rng.below(6) == 0 { -1 } else { 1 };
            leaps.push((lt + i64::from(corr.max(0)) - 1, corr));
            lt += 10_000_000 + rng.below(60_000_000) as i64;
        }
    }
    let nisstd = if rng.below(2) == 0 { 0 } else { ntypes };
    let nisgmt = if rng.below(2) == 0 { 0 } else { ntypes };
    let v2 = rng.below(5) != 0;
    let block = |wide: bool, version: u8, rng: &mut Rng| {
        let mut o = Vec::new();
        o.extend_from_slice(b"TZif");
        o.push(version);
        o.extend_from_slice(&[0; 15]);
        be32(nisgmt as i32, &mut o);
        be32(nisstd as i32, &mut o);
        be32(leaps.len() as i32, &mut o);
        be32(trans.len() as i32, &mut o);
        be32(ntypes as i32, &mut o);
        be32(chars.len() as i32, &mut o);
        for (t, _) in &trans {
            if wide {
                o.extend_from_slice(&t.to_be_bytes());
            } else {
                be32(*t as i32, &mut o);
            }
        }
        for (_, i) in &trans {
            o.push(*i);
        }
        for (off, dst, idx) in &types {
            be32(*off, &mut o);
            o.push(*dst);
            o.push(*idx);
        }
        o.extend_from_slice(&chars);
        for (t, c) in &leaps {
            if wide {
                o.extend_from_slice(&t.to_be_bytes());
            } else {
                be32(*t as i32, &mut o);
            }
            be32(*c, &mut o);
        }
        for _ in 0..nisstd {
            o.push(rng.below(2) as u8);
        }
        for _ in 0..nisgmt {
            o.push(rng.below(2) as u8);
        }
        o
    };
    let mut f = block(false, if v2 { b'2' } else { 0 }, rng);
    if damaged && rng.below(2) == 0 {
        // The first header of version 2 says only how much to skip: one
        // count far below zero, and another that makes up for it, most
        // of the time.
        let (at, size) = *rng.pick(&[&(28usize, 8i32), &(32, 5), &(36, 6)]);
        let k = 1 + rng.below(1000) as i32;
        let add = |f: &mut Vec<u8>, at: usize, d: i32| {
            let v = i32::from_be_bytes([f[at], f[at + 1], f[at + 2], f[at + 3]]) + d;
            f[at..at + 4].copy_from_slice(&v.to_be_bytes());
        };
        add(&mut f, at, -k);
        add(&mut f, 40, k * size - if rng.below(8) == 0 { rng.below(200) as i32 } else { 0 });
    }
    if v2 {
        f.extend(block(true, b'2', rng));
        f.push(b'\n');
        if rng.below(4) != 0 {
            f.extend(posix_string(rng, false));
        }
        f.push(b'\n');
    }
    match rng.below(30) {
        0 => f.truncate(rng.below(f.len())),
        1 => {
            let i = rng.below(f.len());
            f[i] ^= 1 << rng.below(8);
        }
        _ => {}
    }
    f
}

fn posix_name(rng: &mut Rng) -> Vec<u8> {
    let mut n = Vec::new();
    if rng.below(4) == 0 {
        n.push(b'<');
        for _ in 0..3 + rng.below(3) {
            n.push(*rng.pick(&[&b'+', &b'-', &b'0', &b'5', &b'a', &b'Z', &b'q']));
        }
        n.push(b'>');
    } else {
        for _ in 0..3 + rng.below(3) {
            n.push(b'A' + rng.below(26) as u8);
        }
    }
    n
}

fn posix_offset(rng: &mut Rng) -> String {
    let sign = *rng.pick(&[&"", &"", &"-", &"+"]);
    match rng.below(6) {
        0 => format!("{sign}{}", rng.below(25)),
        1 => format!("{sign}{}:{:02}", rng.below(15), 15 * rng.below(4)),
        2 => format!("{sign}{}:{}:{}", rng.below(30), rng.below(70), rng.below(70)),
        3 => format!("{sign}{:02}", rng.below(13)),
        _ => format!("{sign}{}", rng.below(13)),
    }
}

fn posix_rule(rng: &mut Rng) -> String {
    let mut r = match rng.below(8) {
        0 => format!("J{}", 1 + rng.below(365)),
        1 => format!("{}", rng.below(366)),
        _ => format!("M{}.{}.{}", 1 + rng.below(12), 1 + rng.below(5), rng.below(7)),
    };
    match rng.below(5) {
        0 => {
            let _ = write!(r, "/{}", rng.below(27));
        }
        1 => {
            let _ = write!(r, "/{}:{:02}:{:02}", rng.below(24), rng.below(60), rng.below(60));
        }
        2 => {
            let _ = write!(r, "/-{}", rng.below(170));
        }
        _ => {}
    }
    r
}

/// A POSIX `TZ` string. One for the end of a zone file has rules
/// whenever it names daylight saving time.
pub fn posix_string(rng: &mut Rng, may_lack_rules: bool) -> Vec<u8> {
    let mut s = posix_name(rng);
    s.extend(posix_offset(rng).bytes());
    if rng.below(4) == 0 {
        return s;
    }
    s.extend(posix_name(rng));
    if rng.below(3) == 0 {
        s.extend(posix_offset(rng).bytes());
    }
    if may_lack_rules && rng.below(4) == 0 {
        if rng.below(4) == 0 {
            s.push(b',');
        }
        return s;
    }
    s.push(b',');
    s.extend(posix_rule(rng).bytes());
    s.push(b',');
    s.extend(posix_rule(rng).bytes());
    s
}

/// Generate `count` TZif files that carry leap seconds and that the port
/// (and so, as `tz_differential` proves, glibc) loads cleanly, into a fresh
/// temporary directory. Returns the directory, which the caller removes once
/// every oracle process and `Clock` has finished reading the files, and the
/// absolute paths, each usable as a value of `TZ`. Each file comes from
/// [`zone_file`] with leaps and without deliberate damage, and is kept only
/// when it parses into a usable zone whose leap table is not empty, so both
/// sides take the leap-second branch of `mktime_or_timegm_usec()` and
/// friends.
pub fn leap_zone_files(seed: u64, count: usize) -> (PathBuf, Vec<String>) {
    use sd_verified::tz::{tz_new, tzfile_read};
    let dir = std::env::temp_dir().join(format!("sd-oxide-leap-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut rng = Rng(seed ^ 0x1ea9_5ec0_11de_f11e);
    let mut files = Vec::new();
    // A bound so a run always ends; valid leap zones are common.
    let limit = count.saturating_mul(1000).max(1000);
    for _ in 0..limit {
        if files.len() >= count {
            break;
        }
        let bytes = zone_file(&mut rng, true, false);
        let mut z = tz_new();
        tzfile_read(&mut z, &bytes);
        // Usable, with leap seconds, and in no state glibc leaves undefined.
        if !z.use_tzfile || z.leaps.is_empty() || z.unsupported.is_some() {
            continue;
        }
        let p = dir.join(format!("leap{}", files.len()));
        std::fs::write(&p, &bytes).unwrap();
        files.push(p.to_string_lossy().into_owned());
    }
    assert_eq!(files.len(), count, "generated {} of {count} leap-second zones", files.len());
    (dir, files)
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
