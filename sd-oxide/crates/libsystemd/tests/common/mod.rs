// SPDX-License-Identifier: LGPL-2.1-or-later
//! Shared by the differential tests of the library: a PRNG and running
//! `tools/oracle/libsystemd-driver.c` over one script with two libraries,
//! upstream's `libsystemd.so.0` and the Rust one.
//!
//! Environment:
//! - `SD_ORACLE_LIBSYSTEMD`: directory with v263's `libsystemd.so.0` to
//!   compare against, built without `-Dsd-oxide=true`. Without it the
//!   tests are skipped.
//! - `SD_OXIDE_LIBSYSTEMD`: directory with the Rust `libsystemd.so.0` and
//!   the `driver` linked against it (default: both are built into
//!   `target/libsystemd` with `tools/build-libsystemd.sh` and
//!   `tools/oracle/build-libsystemd-driver.sh`).
//! - `SD_ORACLE_DUMP`: a file to append upstream's output to; `SD_ORACLE_SLOW`:
//!   print the scripts that take two seconds or more.
//! - `SD_ORACLE_CASES`, `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`: as in the
//!   other differential tests.

#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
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
    pub fn chance(&mut self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }
    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for b in &mut out {
            *b = self.next() as u8;
        }
        out
    }
}

/// A string argument of the driver: `x` and the bytes in hex.
pub fn hex(bytes: &[u8]) -> String {
    let mut s = String::from("x");
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// A string argument that may be NULL.
pub fn opt(bytes: Option<&[u8]>) -> String {
    bytes.map_or_else(|| "-".to_owned(), hex)
}

pub struct Oracle {
    driver: PathBuf,
    ours: PathBuf,
    theirs: Option<PathBuf>,
    pub cases: usize,
    pub seed: u64,
    /// A directory for the sockets and files of the scripts.
    pub dir: PathBuf,
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The options of the v263 build that the library has to be built with to
/// answer the same: `LIBDIR` and `HAVE_SPLIT_BIN` of its `config.h`, as the
/// variables `paths.rs` reads. Without them every distribution whose layout
/// is not Debian's would show as differences of sd-path.
fn layout() -> Vec<(&'static str, String)> {
    let Some(theirs) = std::env::var_os("SD_ORACLE_LIBSYSTEMD").map(PathBuf::from) else {
        return Vec::new();
    };
    let file = theirs.join("config.h");
    let config = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let value = |name: &str| {
        let define = format!("#define {name} ");
        let value = config.lines().find_map(|l| l.strip_prefix(&define));
        value.unwrap_or_else(|| panic!("no {name} in {}", file.display())).trim_matches('"').to_owned()
    };
    vec![("SD_OXIDE_LIBDIR", value("LIBDIR")), ("SD_OXIDE_SPLIT_BIN", value("HAVE_SPLIT_BIN"))]
}

fn build() -> PathBuf {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            if let Some(dir) = std::env::var_os("SD_OXIDE_LIBSYSTEMD") {
                return PathBuf::from(dir);
            }
            let out = root().join("target/libsystemd");
            for (script, arg) in
                [("tools/build-libsystemd.sh", out.clone()), ("tools/oracle/build-libsystemd-driver.sh", out.join("driver"))]
            {
                let status = Command::new(root().join(script))
                    .arg(arg)
                    .arg(&out)
                    .env_remove("CARGO_TARGET_DIR")
                    .envs(layout())
                    .status()
                    .unwrap_or_else(|e| panic!("cannot run {script}: {e}"));
                assert!(status.success(), "{script} failed");
            }
            out
        })
        .clone()
}

impl Oracle {
    /// `None` when `SD_ORACLE_SKIP` is set or `SD_ORACLE_LIBSYSTEMD` is not.
    pub fn from_env(name: &str, default_cases: usize) -> Option<Oracle> {
        if std::env::var_os("SD_ORACLE_SKIP").is_some() {
            eprintln!("SD_ORACLE_SKIP set, not comparing against libsystemd.so.0");
            return None;
        }
        // Not the library the dynamic linker finds: the cases are made for
        // v263 (Arch's 262.2 crashes on some of the invalid arguments), and
        // a library cannot be asked for its version.
        let Some(theirs) = std::env::var_os("SD_ORACLE_LIBSYSTEMD").map(PathBuf::from) else {
            eprintln!("SD_ORACLE_LIBSYSTEMD not set, not comparing against libsystemd.so.0");
            return None;
        };
        let theirs = Some(theirs);
        let ours = build();
        let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
        let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
        let dir = std::env::temp_dir().join(format!("sdo-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        eprintln!(
            "oracle: libsystemd.so.0 of {}; ours: {}",
            theirs.as_ref().map_or("the dynamic linker".into(), |p| p.display().to_string()),
            ours.display()
        );
        Some(Oracle { driver: ours.join("driver"), ours, theirs, cases, seed, dir })
    }

    fn run_with(&self, lib: Option<&Path>, script: &str) -> String {
        let mut cmd = Command::new(&self.driver);
        cmd.env_clear().stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        if let Some(lib) = lib {
            cmd.env("LD_LIBRARY_PATH", lib);
        }
        let mut child = cmd.spawn().unwrap_or_else(|e| panic!("cannot run {}: {e}", self.driver.display()));
        let mut stdin = child.stdin.take().unwrap();
        let text = script.to_owned();
        let writer = std::thread::spawn(move || {
            let _ = stdin.write_all(text.as_bytes());
        });
        let started = std::time::Instant::now();
        let out = child.wait_with_output().unwrap();
        if started.elapsed().as_secs() >= 2 && std::env::var_os("SD_ORACLE_SLOW").is_some() {
            eprintln!("slow ({:?}, {lib:?}):\n{script}", started.elapsed());
        }
        writer.join().unwrap();
        assert!(
            out.status.success(),
            "driver failed ({}): {}\nscript:\n{script}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    }

    /// The output of the script with upstream's library and with ours.
    pub fn run(&self, script: &str) -> (String, String) {
        let both = (self.run_with(self.theirs.as_deref(), script), self.run_with(Some(&self.ours), script));
        if let Some(path) = std::env::var_os("SD_ORACLE_DUMP") {
            // What upstream answered, to see what the generated cases cover.
            let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
            file.write_all(both.0.as_bytes()).unwrap();
        }
        both
    }

    /// Runs a script in which every command is a case of its own: the
    /// number of commands and the commands whose results differ.
    pub fn compare_commands(&self, script: &str) -> (usize, Vec<String>) {
        let (theirs, ours) = self.run(script);
        let split = |s: &str| -> Vec<String> { s.split("\n> ").map(str::to_owned).collect() };
        let (theirs, ours) = (split(&theirs), split(&ours));
        assert_eq!(theirs.len(), ours.len(), "the two runs printed different numbers of commands");
        let mut differences = Vec::new();
        for (t, o) in theirs.iter().zip(&ours) {
            if t != o {
                differences.push(format!("upstream: {t}\nours:     {o}"));
            }
        }
        (theirs.len(), differences)
    }

    /// Runs scripts that are one case each, in parallel: the differences.
    pub fn compare_scripts(&self, scripts: &[String]) -> Vec<String> {
        let threads = std::thread::available_parallelism().map_or(4, usize::from).min(8);
        let chunk = scripts.len().div_ceil(threads).max(1);
        std::thread::scope(|scope| {
            let handles: Vec<_> = scripts
                .chunks(chunk)
                .map(|part| {
                    scope.spawn(move || {
                        let mut differences = Vec::new();
                        for script in part {
                            let (theirs, ours) = self.run(script);
                            if theirs != ours {
                                differences.push(format!("script:\n{script}upstream:\n{theirs}ours:\n{ours}"));
                            }
                        }
                        differences
                    })
                })
                .collect();
            handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
        })
    }

    pub fn report(&self, what: &str, cases: usize, differences: &[String]) {
        for d in differences.iter().take(10) {
            eprintln!("{d}");
        }
        eprintln!("{what}: compared {cases} cases, {} differences", differences.len());
        assert!(differences.is_empty(), "{} differences in {what}", differences.len());
    }
}

impl Drop for Oracle {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// `tools/oracle/bus-oracle.c`: v263's answers for the sd-bus message
/// layer, from a program linked against the internal library of the build
/// `SD_ORACLE_LIBSYSTEMD` names. The Rust is called in the test itself.
pub struct BusOracle {
    bin: PathBuf,
    pub cases: usize,
    pub seed: u64,
}

impl BusOracle {
    /// `None` when `SD_ORACLE_SKIP` is set or `SD_ORACLE_LIBSYSTEMD` is not.
    pub fn from_env(default_cases: usize) -> Option<BusOracle> {
        static BUILT: OnceLock<PathBuf> = OnceLock::new();
        BusOracle::tool("bus-oracle", "sd-bus", &BUILT, default_cases)
    }

    /// The oracle of the JSON text layer, `tools/oracle/json-oracle.c`.
    pub fn json_from_env(default_cases: usize) -> Option<BusOracle> {
        static BUILT: OnceLock<PathBuf> = OnceLock::new();
        BusOracle::tool("json-oracle", "sd-json", &BUILT, default_cases)
    }

    /// `tools/oracle/login-oracle.c`: v263's answers for the sd-login
    /// functions that read files, from a program linked against the
    /// `libsystemd.so.0` of the build `SD_ORACLE_LIBSYSTEMD` names.
    pub fn login(default_cases: usize) -> Option<BusOracle> {
        static BUILT: OnceLock<PathBuf> = OnceLock::new();
        BusOracle::tool("login-oracle", "sd-login", &BUILT, default_cases)
    }

    /// `tools/oracle/path-oracle.c`: what `sd_path_lookup()` and
    /// `sd_path_lookup_strv()` answer, from a program linked against the
    /// `libsystemd.so.0` of the build `SD_ORACLE_LIBSYSTEMD` names.
    pub fn path(default_cases: usize) -> Option<BusOracle> {
        static BUILT: OnceLock<PathBuf> = OnceLock::new();
        BusOracle::tool("path-oracle", "sd-path", &BUILT, default_cases)
    }

    /// `tools/oracle/NAME.c`, built by `tools/oracle/build-NAME.sh`.
    fn tool(name: &str, what: &str, built: &'static OnceLock<PathBuf>, default_cases: usize) -> Option<BusOracle> {
        if std::env::var_os("SD_ORACLE_SKIP").is_some() {
            eprintln!("SD_ORACLE_SKIP set, not comparing against v263's {what}");
            return None;
        }
        let Some(theirs) = std::env::var_os("SD_ORACLE_LIBSYSTEMD").map(PathBuf::from) else {
            eprintln!("SD_ORACLE_LIBSYSTEMD not set, not comparing against v263's {what}");
            return None;
        };
        let bin = built
            .get_or_init(|| {
                let out = root().join(format!("target/{name}/{name}"));
                let script = format!("tools/oracle/build-{name}.sh");
                let status = Command::new(root().join(&script))
                    .arg(&theirs)
                    .arg(&out)
                    .stdout(Stdio::null())
                    .status()
                    .unwrap_or_else(|e| panic!("cannot run {script}: {e}"));
                assert!(status.success(), "{script} failed");
                out
            })
            .clone();
        let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
        let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
        eprintln!("oracle: {} on the {what} of {}", bin.display(), theirs.display());
        Some(BusOracle { bin, cases, seed })
    }

    /// What the oracle prints for the commands, one line each.
    pub fn run(&self, script: &str) -> Vec<String> {
        self.run_with(None, script)
    }

    /// The same program with the Rust `libsystemd.so.0` in the place of
    /// v263's: what the exported functions answer. For an oracle that
    /// uses the public interface only.
    pub fn run_on_ours(&self, script: &str) -> Vec<String> {
        self.run_with(Some(&build()), script)
    }

    /// The library file `run()` calls and the one `run_on_ours()` calls, as
    /// the login oracle's command `library` tells it. Fails unless the
    /// first is that of the v263 build and the second the Rust one.
    pub fn assert_libraries(&self) {
        let theirs = PathBuf::from(std::env::var_os("SD_ORACLE_LIBSYSTEMD").unwrap());
        for (lib, dir) in [(None, theirs), (Some(build()), build())] {
            let loaded = self.run_with(lib.as_deref(), "library\n").concat();
            let file = |p: PathBuf| p.canonicalize().unwrap_or_else(|e| panic!("{}: {e}", p.display()));
            assert_eq!(file(loaded.into()), file(dir.join("libsystemd.so.0")), "the oracle calls the wrong library");
        }
    }

    fn run_with(&self, lib: Option<&Path>, script: &str) -> Vec<String> {
        let mut command = Command::new(&self.bin);
        command.env_clear();
        if let Some(lib) = lib {
            // The program finds v263's library through its runpath, which
            // comes after this.
            command.env("LD_LIBRARY_PATH", lib);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot run {}: {e}", self.bin.display()));
        let mut stdin = child.stdin.take().unwrap();
        let text = script.to_owned();
        let writer = std::thread::spawn(move || {
            let _ = stdin.write_all(text.as_bytes());
        });
        let out = child.wait_with_output().unwrap();
        writer.join().unwrap();
        assert!(out.status.success(), "the oracle failed ({}): {}", out.status, String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).lines().map(str::to_owned).collect()
    }

    /// Compares the oracle's line for each command with ours.
    pub fn compare(&self, what: &str, commands: &[String], ours: &[String]) {
        let theirs = self.run(&commands.iter().map(|c| format!("{c}\n")).collect::<String>());
        assert_eq!(theirs.len(), commands.len(), "the oracle answered {} of {} commands", theirs.len(), commands.len());
        assert_eq!(ours.len(), commands.len());
        let mut differences = 0;
        for ((c, t), o) in commands.iter().zip(&theirs).zip(ours) {
            if t != o {
                differences += 1;
                if differences <= 10 {
                    eprintln!("command:  {c}\nupstream: {t}\nours:     {o}");
                }
            }
        }
        if let Some(path) = std::env::var_os("SD_ORACLE_DUMP") {
            let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
            file.write_all(theirs.join("\n").as_bytes()).unwrap();
        }
        eprintln!("{what}: compared {} cases, {differences} differences", commands.len());
        assert!(differences == 0, "{differences} differences in {what}");
    }

    /// For the test of the test: how many of the oracle's lines differ
    /// from ours.
    pub fn count_differences(&self, commands: &[String], ours: &[String]) -> usize {
        let theirs = self.run(&commands.iter().map(|c| format!("{c}\n")).collect::<String>());
        theirs.iter().zip(ours).filter(|(t, o)| t != o).count()
    }
}
