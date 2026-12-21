// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for specifier expansion: the same strings go through
//! upstream's `unit_full_printf_full()`, `unit_name_printf()`,
//! `install_name_printf()` and `specifier_printf()`, called by a systemd
//! v263 manager in test mode (`tools/oracle/unit-oracle.c`), and through
//! ours. The expanded string or the `errno` must match.
//!
//! Each "world" is one environment (`$HOME`, `$XDG_*`, `$TMPDIR`, an
//! os-release and a machine-info file, ...) that the oracle is started in,
//! once as the system and once as the user manager, and that our side is
//! given through `facts::Getenv`. The facts that come from the machine
//! itself (host name, kernel, boot ID, user database) are read by both
//! sides on their own.
//!
//! Environment:
//! - `SD_ORACLE_UNIT`: the oracle binary, built with
//!   `tools/oracle/build-unit-oracle.sh`. The tests are skipped when it is
//!   unset.
//! - `SD_CORPUS`: a unit file corpus, by default `sd-oxide/corpus` of
//!   this repository (the directory holding
//!   `provenance.jsonl` and `blobs/`). Every value in its unit files that
//!   has a `%` is expanded for the unit the file is for. Skipped when
//!   unset.
//! - `SD_ORACLE_CASES`: generated cases (default 20000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{corpus_dir, report, Rng};
use sd_unit_file::facts::{self, FactsError, UnitInput};
use sd_unit_file::lexer::{lex, Sections};
use sd_unit_file::resolve::Scope;
use sd_unit_file::specifier::{self, Table, LONG_LINE_MAX, UNIT_NAME_MAX};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::io::Write as _;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".to_owned();
    }
    b.iter().fold(String::new(), |mut s, c| {
        let _ = write!(s, "{c:02x}");
        s
    })
}

/// A field where `-` is NULL and `=` the empty string.
fn hex_or_null(b: Option<&[u8]>) -> String {
    match b {
        None => "-".to_owned(),
        Some([]) => "=".to_owned(),
        Some(b) => hex(b),
    }
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// One environment for the oracle and for us.
struct World {
    env: BTreeMap<String, Vec<u8>>,
}

impl World {
    fn getenv(&self, name: &str) -> Option<Vec<u8>> {
        self.env.get(name).cloned()
    }
}

#[derive(Clone)]
enum Printf {
    /// `unit_full_printf_full()` with this limit, `None` for `LONG_LINE_MAX`.
    Full(Option<usize>),
    /// `unit_name_printf()`
    Name,
    /// `install_name_printf()`
    Install { scope: Scope, name: Vec<u8>, default_instance: Option<Vec<u8>>, root: Option<Vec<u8>> },
    /// `specifier_printf()` with `system_and_tmp_specifier_table`
    Generic { max: Option<usize>, root: Option<Vec<u8>> },
}

type UnitChoice = (Vec<u8>, bool, Option<Vec<u8>>, Option<Vec<u8>>);

#[derive(Clone)]
struct Case {
    /// The unit to select first: its name, whether to load it from the unit
    /// path, its fragment path, and the slice we expect a loaded one in.
    unit: Option<UnitChoice>,
    printf: Printf,
    text: Vec<u8>,
}

fn scope_name(scope: Scope) -> &'static str {
    match scope {
        Scope::System => "system",
        Scope::User => "user",
        Scope::Global => "global",
    }
}

impl Case {
    /// The oracle commands of this case: selecting the unit, if any, then
    /// the expansion.
    fn lines(&self) -> String {
        let mut s = String::new();
        if let Some((name, load, fragment, _)) = &self.unit {
            if *load {
                writeln!(s, "load {}", hex(name)).unwrap();
            } else if let Some(f) = fragment {
                writeln!(s, "unit {} {}", hex(name), hex(f)).unwrap();
            } else {
                writeln!(s, "unit {}", hex(name)).unwrap();
            }
        }
        let max = |m: &Option<usize>| m.map_or_else(|| "-".to_owned(), |m| m.to_string());
        match &self.printf {
            Printf::Full(m) => writeln!(s, "full {} {}", max(m), hex(&self.text)),
            Printf::Name => writeln!(s, "name {}", hex(&self.text)),
            Printf::Install { scope, name, default_instance, root } => writeln!(
                s,
                "install {} {} {} {} {}",
                scope_name(*scope),
                hex(name),
                hex_or_null(default_instance.as_deref()),
                hex_or_null(root.as_deref()),
                hex(&self.text)
            ),
            Printf::Generic { max: m, root } => {
                writeln!(s, "generic {} {} {}", max(m), hex_or_null(root.as_deref()), hex(&self.text))
            }
        }
        .unwrap();
        s
    }

    /// Our answers, in the oracle's output format.
    fn ours(&self, scope: Scope, world: &World) -> Vec<String> {
        let getenv = |n: &str| world.getenv(n);
        let mut out = Vec::new();
        let answer = |r: Result<Vec<u8>, specifier::PrintfError>| match r {
            Ok(v) => format!("ok {}", hex(&v)),
            Err(e) => format!("err {}", e.errno()),
        };
        let unit_facts = match &self.unit {
            Some((name, load, fragment, slice)) => {
                // The slice is named for the system manager; a user
                // manager has "app" in place of "system".
                let slice = slice.as_ref().map(|s| match (scope, s.strip_prefix(b"system")) {
                    (Scope::User, Some(rest)) => [b"app", rest].concat(),
                    _ => s.clone(),
                });
                let input = UnitInput {
                    id: name,
                    fragment_path: fragment.as_deref(),
                    slice: slice.as_deref(),
                    cgroup_root: b"",
                };
                match facts::unit(scope, &input, &getenv) {
                    Ok(f) => {
                        out.push("ok -".to_owned());
                        Some(f)
                    }
                    Err(FactsError::InvalidName) => {
                        out.push("err 22".to_owned());
                        None
                    }
                    Err(e) => panic!("cannot gather facts for a {} unit: {e}", if *load { "loaded" } else { "new" }),
                }
            }
            None => None,
        };
        out.push(match (&self.printf, unit_facts) {
            (Printf::Full(max), Some(f)) => {
                answer(specifier::printf(&self.text, max.unwrap_or(LONG_LINE_MAX), Table::UnitFull, scope, &f))
            }
            (Printf::Name, Some(f)) => {
                answer(specifier::printf(&self.text, UNIT_NAME_MAX, Table::UnitName, scope, &f))
            }
            (Printf::Full(_) | Printf::Name, None) => "nounit".to_owned(),
            (Printf::Install { scope, name, default_instance, root }, _) => {
                let f = facts::install(name, default_instance.as_deref(), root.as_deref(), &getenv);
                answer(specifier::printf(&self.text, UNIT_NAME_MAX, Table::InstallName, *scope, &f))
            }
            (Printf::Generic { max, root }, _) => {
                let f = facts::generic(root.as_deref(), &getenv);
                answer(specifier::printf(
                    &self.text,
                    max.unwrap_or(LONG_LINE_MAX),
                    Table::SystemAndTmp,
                    Scope::System,
                    &f,
                ))
            }
        });
        out
    }

    fn describe(&self) -> String {
        let mut s = String::new();
        if let Some((name, load, fragment, _)) = &self.unit {
            write!(
                s,
                "{} {:?} fragment {:?}; ",
                if *load { "load" } else { "unit" },
                String::from_utf8_lossy(name),
                fragment.as_ref().map(|f| String::from_utf8_lossy(f).into_owned())
            )
            .unwrap();
        }
        match &self.printf {
            Printf::Full(m) => write!(s, "full max {m:?}"),
            Printf::Name => write!(s, "name"),
            Printf::Install { scope, name, default_instance, root } => write!(
                s,
                "install {} {:?} default instance {:?} root {:?}",
                scope_name(*scope),
                String::from_utf8_lossy(name),
                default_instance.as_ref().map(|f| String::from_utf8_lossy(f).into_owned()),
                root.as_ref().map(|f| String::from_utf8_lossy(f).into_owned())
            ),
            Printf::Generic { max, root } => write!(
                s,
                "generic max {max:?} root {:?}",
                root.as_ref().map(|f| String::from_utf8_lossy(f).into_owned())
            ),
        }
        .unwrap();
        write!(s, " text {:?}", String::from_utf8_lossy(&self.text)).unwrap();
        s
    }
}

/// Runs the oracle as the manager of `scope` in `world` on all `cases` and
/// returns its output lines.
fn run_oracle(bin: &OsStr, scope: Scope, world: &World, cases: &[Case]) -> Vec<String> {
    let input: String = cases.iter().map(Case::lines).collect();
    let mut cmd = Command::new(bin);
    cmd.arg(if scope == Scope::System { "--system" } else { "--user" }).env_clear();
    for (k, v) in &world.env {
        cmd.env(k, OsStr::from_bytes(v));
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", bin.to_string_lossy()));
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(out.status.success(), "oracle failed: {:?}", out.status);
    String::from_utf8(out.stdout).unwrap().lines().map(str::to_owned).collect()
}

/// How often upstream answered with each `errno`, 0 standing for a unit
/// that could not be made.
type Errors = BTreeMap<u32, usize>;

/// Compares our answers with the oracle's for both managers. Returns the
/// number of cases compared and the oracle's errors.
fn compare(bin: &OsStr, world: &World, cases: &[Case], failures: &mut Vec<String>) -> (usize, Errors) {
    let mut errors = Errors::new();
    for scope in [Scope::System, Scope::User] {
        let theirs = run_oracle(bin, scope, world, cases);
        let mut theirs = theirs.iter();
        for case in cases {
            let ours = case.ours(scope, world);
            let theirs: Vec<&String> = theirs.by_ref().take(ours.len()).collect();
            assert_eq!(theirs.len(), ours.len(), "oracle answered too few lines");
            match theirs.last().map(|l| l.split_once(' ')) {
                Some(Some(("err", e))) => *errors.entry(e.parse().unwrap()).or_default() += 1,
                Some(None) => *errors.entry(0).or_default() += 1,
                _ => {}
            }
            if theirs.iter().map(|s| s.as_str()).ne(ours.iter().map(String::as_str)) {
                let show = |l: &str| match l.split_once(' ') {
                    Some(("ok", h)) => format!("ok {:?}", String::from_utf8_lossy(&unhex(h))),
                    _ => l.to_owned(),
                };
                failures.push(format!(
                    "{} manager, {}\n    upstream: {:?}\n    ours:     {:?}\n    env: {:?}",
                    scope_name(scope),
                    case.describe(),
                    theirs.iter().map(|l| show(l)).collect::<Vec<_>>(),
                    ours.iter().map(|l| show(l)).collect::<Vec<_>>(),
                    world.env.iter().map(|(k, v)| (k, String::from_utf8_lossy(v))).collect::<Vec<_>>(),
                ));
            }
        }
        assert!(theirs.next().is_none(), "oracle answered too many lines");
    }
    (2 * cases.len(), errors)
}

/// `common::parallel()` collects strings: the counts of one batch, then
/// its failures.
fn encode(n: usize, errors: &Errors, failures: &[String]) -> String {
    let errors: Vec<String> = errors.iter().map(|(e, n)| format!("{e}:{n}")).collect();
    format!("{n} {}\n{}", errors.join(","), failures.join("\n\u{1}"))
}

/// Adds the batches up, prints what upstream made of the cases, and
/// returns the number of cases and the failures.
fn summarize(results: &[String]) -> (usize, Vec<String>) {
    let (mut total, mut errors, mut failures) = (0, Errors::new(), Vec::new());
    for r in results {
        let (counts, rest) = r.split_once('\n').unwrap();
        let (n, e) = counts.split_once(' ').unwrap();
        total += n.parse::<usize>().unwrap();
        for (errno, n) in e.split(',').filter_map(|p| p.split_once(':')) {
            *errors.entry(errno.parse().unwrap()).or_default() += n.parse::<usize>().unwrap();
        }
        failures.extend(rest.split("\n\u{1}").filter(|f| !f.is_empty()).map(str::to_owned));
    }
    let refused: usize = errors.values().sum();
    eprintln!("upstream expanded {} strings and refused {refused}", total - refused);
    let by_errno: Vec<String> = errors.iter().map(|(e, n)| format!("{n} with errno {e}")).collect();
    eprintln!("refused: {} (0: no such unit can exist)", by_errno.join(", "));
    (total, failures)
}

// ---------------------------------------------------------------------------
// The scratch tree.
// ---------------------------------------------------------------------------

struct Scratch {
    dir: PathBuf,
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Scratch {
    fn new(tag: &str) -> Scratch {
        let dir = std::env::temp_dir().join(format!("sd-oxide-specifier-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // Symlinks in the temporary directory's own path would show in %y.
        Scratch { dir: dir.canonicalize().unwrap() }
    }

    fn path(&self, rel: &str) -> Vec<u8> {
        self.dir.join(rel).into_os_string().into_encoded_bytes()
    }

    fn write(&self, rel: &str, contents: &[u8]) -> Vec<u8> {
        let p = self.dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(&p, contents).unwrap();
        p.into_os_string().into_encoded_bytes()
    }

    fn mkdir(&self, rel: &str) -> Vec<u8> {
        let p = self.dir.join(rel);
        std::fs::create_dir_all(&p).unwrap();
        p.into_os_string().into_encoded_bytes()
    }

    fn symlink(&self, target: &str, rel: &str) -> Vec<u8> {
        let p = self.dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(target, &p).unwrap();
        p.into_os_string().into_encoded_bytes()
    }

    /// The environment every world starts from.
    fn base_world(&self) -> World {
        let mut env = BTreeMap::new();
        env.insert("XDG_RUNTIME_DIR".to_owned(), self.mkdir("runtime"));
        env.insert("SYSTEMD_UNIT_PATH".to_owned(), self.mkdir("units"));
        if let Some(home) = std::env::var_os("HOME") {
            env.insert("HOME".to_owned(), home.into_encoded_bytes());
        }
        World { env }
    }
}

// ---------------------------------------------------------------------------
// Generators.
// ---------------------------------------------------------------------------

const ENV_FILE_PIECES: &[&[u8]] = &[
    b"ID=",
    b"VERSION_ID=",
    b"BUILD_ID=",
    b"VARIANT_ID=",
    b"IMAGE_ID=",
    b"IMAGE_VERSION=",
    b"PRETTY_HOSTNAME=",
    b"ID =",
    b" ID=",
    b"OTHER=",
    b"ID",
    b"\n",
    b"\n",
    b"\n",
    b"\r",
    b" ",
    b"\t",
    b"word",
    b"1.2",
    b"a b",
    b"\"",
    b"'",
    b"\\",
    b"\\\n",
    b"$",
    b"`",
    b"#",
    b";",
    b"# comment\n",
    b"=",
    b"\"quoted value\"",
    b"'single quoted'",
    b"\"esc \\\" \\$ \\n\"",
    b"\xc3\xa9",
    b"%",
    b"\"a\\\rb\"",
    b"\\ ",
    b"x \\ \n",
];

/// The first seven of `ENV_FILE_PIECES`: the keys that are read.
const ENV_FILE_KEYS: usize = 7;

fn gen_env_file(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    for _ in 0..rng.below(12) {
        if rng.below(3) == 0 {
            // Anything.
            for _ in 0..rng.below(6) {
                out.extend_from_slice(rng.pick(ENV_FILE_PIECES));
            }
        } else {
            // A key that matters and some value.
            out.extend_from_slice(ENV_FILE_PIECES[rng.below(ENV_FILE_KEYS)]);
            for _ in 0..rng.below(4) {
                out.extend_from_slice(ENV_FILE_PIECES[ENV_FILE_KEYS + rng.below(ENV_FILE_PIECES.len() - ENV_FILE_KEYS)]);
            }
            if rng.below(8) != 0 {
                out.push(b'\n');
            }
        }
    }
    match rng.below(40) {
        0 => out.push(0xff),
        1 => out.push(0),
        _ => {}
    }
    out
}

/// A root directory for `install_name_printf()` and `specifier_printf()`,
/// with or without a machine ID and an os-release file.
fn gen_root(rng: &mut Rng, scratch: &Scratch, n: usize) -> Vec<u8> {
    let root = format!("root{n}");
    scratch.mkdir(&root);
    let id: &[u8] = match rng.below(12) {
        0 => b"",
        1 => b"uninitialized\n",
        2 => b"uninitialized",
        3 => b"uninitializedX",
        4 => b"00000000000000000000000000000000\n",
        5 => b"0123456789abcdef0123456789abcdef",
        6 => b"0123456789ABCDEF0123456789abcdef\n",
        7 => b"01234567-89ab-cdef-0123-456789abcdef\n",
        8 => b"0123456789abcdef0123456789abcdeg\n",
        9 => b"0123456789abcdef0123456789abcdef\n\n",
        10 => b"0123456789abcdef0123456789abcde\n",
        _ => b"fedcba9876543210fedcba9876543210\n",
    };
    if rng.below(6) != 0 {
        scratch.write(&format!("{root}/etc/machine-id"), id);
    }
    match rng.below(6) {
        0 => {}
        1 => {
            scratch.write(&format!("{root}/usr/lib/os-release"), &gen_env_file(rng));
        }
        2 => {
            // A symlink that only resolves inside the root.
            scratch.write(&format!("{root}/usr/lib/os-release"), &gen_env_file(rng));
            scratch.symlink("/usr/lib/os-release", &format!("{root}/etc/os-release"));
        }
        _ => {
            scratch.write(&format!("{root}/etc/os-release"), &gen_env_file(rng));
        }
    }
    scratch.path(&root)
}

fn gen_world(rng: &mut Rng, scratch: &Scratch, n: usize) -> World {
    let mut world = scratch.base_world();
    let dir = scratch.mkdir(&format!("w{n}/dir"));
    scratch.mkdir(&format!("w{n}/dir/sub"));
    let file = scratch.write(&format!("w{n}/file"), b"");
    let mut odd = dir.clone();
    odd.extend_from_slice(b"//./sub/");
    let paths: Vec<Vec<u8>> = vec![
        dir.clone(),
        odd,
        file,
        scratch.path(&format!("w{n}/missing")),
        b"relative/path".to_vec(),
        b"/".to_vec(),
        b"/a/../b".to_vec(),
        b"".to_vec(),
        b"/trailing/".to_vec(),
    ];
    for var in
        ["HOME", "SHELL", "XDG_STATE_HOME", "XDG_CACHE_HOME", "XDG_CONFIG_HOME", "XDG_DATA_HOME", "TMPDIR", "TEMP", "TMP"]
    {
        match rng.below(3) {
            0 => {
                world.env.insert(var.to_owned(), paths[rng.below(paths.len())].clone());
            }
            1 => {
                world.env.remove(var);
            }
            _ => {}
        }
    }
    match rng.below(10) {
        0..=2 => {}
        3 => {
            world.env.insert("SYSTEMD_OS_RELEASE".to_owned(), scratch.path(&format!("w{n}/missing")));
        }
        _ => {
            let f = scratch.write(&format!("w{n}/os-release"), &gen_env_file(rng));
            world.env.insert("SYSTEMD_OS_RELEASE".to_owned(), f);
        }
    }
    if rng.below(2) == 0 {
        let f = scratch.write(&format!("w{n}/machine-info"), &gen_env_file(rng));
        world.env.insert("SYSTEMD_ETC_MACHINE_INFO".to_owned(), f);
    }
    world
}

const NAME_PIECES: &[&str] = &[
    "foo", "bar", "a", "-", "-", "--", "\\x2d", "\\x2f", "\\x20", "\\xzz", "\\", ".", "_", ":", "dev", "sda1", "@", "x.y",
    "cgroup.", "cpu.", "tasks", "_0123456789abcdef", "_0123456789abcdeg", "\\x00", "\\x2e",
];
const TYPES: &[&str] =
    &["service", "service", "service", "socket", "target", "mount", "automount", "swap", "timer", "path", "slice", "scope", "device"];

fn gen_unit_name(rng: &mut Rng) -> Vec<u8> {
    let part = |rng: &mut Rng, max: usize| {
        let mut s = String::new();
        for _ in 0..1 + rng.below(max) {
            s.push_str(rng.pick(NAME_PIECES));
        }
        s.replace('@', "")
    };
    let mut s = part(rng, 4);
    match rng.below(40) {
        0 => s = "-".to_owned(),
        1 => s.push_str(&"x".repeat(230)),
        2 => s.push_str(&"y".repeat(100 + rng.below(160))),
        3 => s.clear(),
        4 => s.push(' '),
        _ => {}
    }
    match rng.below(3) {
        0 => {}
        1 => {
            s.push('@');
            s.push_str(&part(rng, 3));
            if rng.below(6) == 0 {
                s.push_str("@more");
            }
        }
        _ => {
            s.push('@');
            s.push_str(rng.pick(&["a", "a-b", "a-b\\x2dc", "-", "dev-sda1", "\\x2e\\x2e", "a--b", "-a", "a-", ".hidden"]));
        }
    }
    s.push('.');
    s.push_str(if rng.below(30) == 0 {
        "bogus"
    } else if s.contains('@') && rng.below(10) != 0 {
        // Only these types have instances.
        rng.pick(&["service", "socket", "target", "timer", "path"])
    } else {
        rng.pick(TYPES)
    });
    s.into_bytes()
}

const KNOWN: &[u8] = b"nNpPiIjJfyYcrRCdDELSthsaAbBHlqmMovwWgGuUTV";
/// What `unit_name_printf()` and `install_name_printf()` know.
const KNOWN_NAME: &[u8] = b"nNpijaAbBHlqmMovwWgGuU";
/// What `system_and_tmp_specifier_table` knows.
const KNOWN_GENERIC: &[u8] = b"aAbBHlqmMovwWTV";
const KNOWN_WITHOUT_CGROUP: &[u8] = b"nNpPiIjJfyYCdDELSthsaAbBHlqmMovwWgGuUTV";
const ALNUM: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
const TEXT_PIECES: &[&[u8]] = &[b"%%", b"%", b"% ", b"%-", b"%\xc3\xa9", b"text", b" ", b"/", b"-", b"a%", b"100%", b"%%%"];

fn gen_text(rng: &mut Rng, specifiers: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for _ in 0..rng.below(8) {
        match rng.below(40) {
            0..=27 => {
                out.push(b'%');
                out.push(specifiers[rng.below(specifiers.len())]);
            }
            28 => {
                // Any letter or digit: mostly unknown specifiers.
                out.push(b'%');
                out.push(ALNUM[rng.below(ALNUM.len())]);
            }
            _ => out.extend_from_slice(rng.pick(TEXT_PIECES)),
        }
    }
    if rng.below(25) == 0 {
        out.extend(std::iter::repeat_n(b'z', rng.below(400)));
    }
    out
}

/// A text for one of the small tables: mostly its own specifiers, sometimes
/// any, which it then refuses.
fn gen_text_mostly(rng: &mut Rng, specifiers: &[u8]) -> Vec<u8> {
    let any = rng.below(8) == 0;
    gen_text(rng, if any { KNOWN } else { specifiers })
}

/// A limit: mostly upstream's own, sometimes a small one, and sometimes one
/// right around the length the expansion has in the system manager, where
/// off-by-one mistakes would show.
fn gen_max(rng: &mut Rng, world: &World, unit: Option<&[u8]>, text: &[u8]) -> Option<usize> {
    match rng.below(10) {
        0 | 1 => Some(rng.below(60)),
        2 | 3 => {
            let getenv = |n: &str| world.getenv(n);
            let len = unit
                .and_then(|u| facts::unit(Scope::System, &UnitInput::named(u), &getenv).ok())
                .and_then(|f| specifier::printf(text, LONG_LINE_MAX, Table::UnitFull, Scope::System, &f).ok())
                .map_or(text.len(), |v| v.len());
            Some((len + rng.below(3)).saturating_sub(1))
        }
        _ => None,
    }
}

fn gen_case(
    rng: &mut Rng,
    scratch: &Scratch,
    world: &World,
    plain_world: bool,
    roots: &[Vec<u8>],
    fragments: &[Vec<u8>],
) -> Case {
    let root = |rng: &mut Rng| match rng.below(4) {
        0 => None,
        1 => Some(rng.pick(&[&b"/"[..], b"", b"//", b"/nonexistent/root"]).to_vec()),
        _ => Some(roots[rng.below(roots.len())].clone()),
    };
    match rng.below(20) {
        0..=11 => {
            let name = gen_unit_name(rng);
            let fragment = match rng.below(4) {
                0 => Some(fragments[rng.below(fragments.len())].clone()),
                _ => None,
            };
            let (printf, text) = if rng.below(6) == 0 {
                (Printf::Name, gen_text_mostly(rng, KNOWN_NAME))
            } else {
                let text = gen_text(rng, KNOWN);
                (Printf::Full(gen_max(rng, world, Some(&name), &text)), text)
            };
            // The manager always has the root slice and the root mount,
            // and a second unit of a name cannot be made.
            let unit = if name == b"-.slice" || name == b"-.mount" {
                (name, true, None, None)
            } else {
                (name, false, fragment, None)
            };
            Case { unit: Some(unit), printf, text }
        }
        12 => {
            // A unit loaded from the unit path, in its default slice.
            let (name, file, slice): (&[u8], &str, &[u8]) = match rng.below(3) {
                0 => (b"loaded.service", "units/loaded.service", b"system.slice"),
                1 => (b"tmpl@inst.service", "units/tmpl@.service", b"system-tmpl.slice"),
                _ => (b"a-b@c-d.service", "units/a-b@.service", b"system-a\\x2db.slice"),
            };
            // Whether a loaded unit gets its slice depends on more than
            // its name once the environment is unusual (a user manager
            // whose directories are not normalized paths does not load
            // app.slice), so the control group specifiers are only
            // compared in the plain world.
            let text = gen_text(rng, if plain_world { KNOWN } else { KNOWN_WITHOUT_CGROUP });
            Case {
                unit: Some((name.to_vec(), true, Some(scratch.path(file)), Some(slice.to_vec()))),
                printf: Printf::Full(None),
                text,
            }
        }
        13..=16 => {
            let mut name = gen_unit_name(rng);
            if rng.below(3) == 0 {
                // A template.
                if let (Some(at), Some(dot)) = (name.iter().position(|&c| c == b'@'), name.iter().rposition(|&c| c == b'.'))
                {
                    if at < dot {
                        name.drain(at + 1..dot);
                    }
                }
            }
            let default_instance = match rng.below(9) {
                0..=2 => None,
                // Filled into a template, the name is as long as a unit
                // name may be, or one byte longer.
                8 => Some("i".repeat((254 + rng.below(3)).saturating_sub(name.len())).into_bytes()),
                3 => Some(Vec::new()),
                4 => Some(b"bad instance".to_vec()),
                5 => Some("i".repeat(1 + rng.below(250)).into_bytes()),
                _ => Some(rng.pick(&[&b"inst"[..], b"a-b", b"a@b", b"\\x2d"]).to_vec()),
            };
            Case {
                unit: None,
                printf: Printf::Install {
                    scope: *rng.pick(&[&Scope::System, &Scope::User, &Scope::Global]),
                    name,
                    default_instance,
                    root: root(rng),
                },
                text: gen_text_mostly(rng, KNOWN_NAME),
            }
        }
        _ => {
            let text = gen_text_mostly(rng, KNOWN_GENERIC);
            let max = match rng.below(4) {
                0 => Some(rng.below(40)),
                _ => None,
            };
            Case { unit: None, printf: Printf::Generic { max, root: root(rng) }, text }
        }
    }
}

fn oracle() -> Option<std::ffi::OsString> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against unit_full_printf()");
        return None;
    }
    let bin = std::env::var_os("SD_ORACLE_UNIT");
    if bin.is_none() {
        eprintln!("SD_ORACLE_UNIT not set, not comparing against unit_full_printf()");
    }
    bin
}

#[test]
fn matches_upstream_on_generated_strings() {
    let Some(bin) = oracle() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(20000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    eprintln!("oracle: {}", bin.to_string_lossy());

    let scratch = Scratch::new("generated");
    let mut rng = Rng(seed | 1);

    // Unit files for the loaded units, and things a fragment path may be.
    let unit_file = b"[Unit]\nDescription=%n\n[Service]\nExecStart=/bin/true\n";
    scratch.write("units/loaded.service", unit_file);
    scratch.write("units/tmpl@.service", unit_file);
    scratch.write("units/a-b@.service", unit_file);
    let fragments = vec![
        scratch.path("units/loaded.service"),
        scratch.write("elsewhere/dir/real.service", unit_file),
        scratch.symlink("dir/real.service", "elsewhere/link.service"),
        scratch.symlink("../elsewhere/link.service", "links/twice.service"),
        scratch.symlink("nowhere", "links/dangling.service"),
        scratch.path("missing.service"),
        scratch.mkdir("elsewhere/dir"),
        b"/".to_vec(),
        b"/proc".to_vec(),
        b"/proc/self/../version".to_vec(),
    ];
    let roots: Vec<Vec<u8>> = (0..24).map(|n| gen_root(&mut rng, &scratch, n)).collect();

    const WORLDS: usize = 40;
    let per_world = cases.div_ceil(2 * WORLDS);
    let worlds: Vec<(World, Vec<Case>)> = (0..WORLDS)
        .map(|n| {
            let world = if n == 0 { scratch.base_world() } else { gen_world(&mut rng, &scratch, n) };
            let cases = (0..per_world).map(|_| gen_case(&mut rng, &scratch, &world, n == 0, &roots, &fragments)).collect();
            (world, cases)
        })
        .collect();

    let results = common::parallel(&worlds, |(world, cases)| {
        let mut failures = Vec::new();
        let (n, errors) = compare(&bin, world, cases, &mut failures);
        Some(encode(n, &errors, &failures))
    });
    let (total, failures) = summarize(&results);
    report("cases", total, &failures, "upstream specifier_printf()");
}

/// A user manager cannot start without `$XDG_RUNTIME_DIR`; we refuse too.
#[test]
fn user_manager_needs_a_runtime_directory() {
    let Some(bin) = oracle() else {
        return;
    };
    let scratch = Scratch::new("no-runtime");
    let mut world = scratch.base_world();
    world.env.remove("XDG_RUNTIME_DIR");
    let status = Command::new(&bin)
        .arg("--user")
        .env_clear()
        .envs(world.env.iter().map(|(k, v)| (k, OsStr::from_bytes(v))))
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert!(!status.success());
    let getenv = |n: &str| world.getenv(n);
    assert_eq!(
        facts::unit(Scope::User, &UnitInput::named(b"foo.service"), &getenv).err(),
        Some(FactsError::Prefix(6))
    );
    assert!(facts::unit(Scope::System, &UnitInput::named(b"foo.service"), &getenv).is_ok());
}

/// The value of `"key": "..."` in a line of `provenance.jsonl`. The corpus
/// tool writes plain JSON objects, one per line, with string values.
fn json_field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let start = line.find(&format!("\"{key}\": \""))? + key.len() + 5;
    let rest = &line[start..];
    let mut end = 0;
    let b = rest.as_bytes();
    while end < b.len() && b[end] != b'"' {
        end += if b[end] == b'\\' { 2 } else { 1 };
    }
    rest.get(..end)
}

/// The unit a file of the corpus configures: the unit file's own name, or
/// the unit of the `.d` directory a drop-in is in. A template becomes an
/// instance of it.
fn corpus_unit(path: &str) -> Option<String> {
    let p = Path::new(path);
    let file = p.file_name()?.to_str()?;
    let mut name = if file.ends_with(".conf") {
        p.parent()?.file_name()?.to_str()?.strip_suffix(".d")?.to_owned()
    } else {
        file.to_owned()
    };
    if let Some(at) = name.find("@.") {
        name.insert_str(at + 1, "some-inst\\x2dance");
    }
    sd_unit_file::name::is_valid(&name, sd_unit_file::name::NameFlags::PLAIN | sd_unit_file::name::NameFlags::INSTANCE)
        .then_some(name)
}

#[test]
fn matches_upstream_on_corpus_values() {
    let Some(bin) = oracle() else {
        return;
    };
    let Some(corpus) = corpus_dir() else {
        eprintln!("SD_CORPUS not set and no corpus/ in the repository, not expanding the values of a corpus");
        return;
    };
    let provenance = std::fs::read_to_string(corpus.join("provenance.jsonl")).unwrap();

    // Every distinct (unit, value with a %) of the corpus.
    let mut seen_files = BTreeSet::new();
    let mut work: BTreeSet<(String, Vec<u8>)> = BTreeSet::new();
    let (mut files, mut values) = (0usize, 0usize);
    for line in provenance.lines() {
        if json_field(line, "type") != Some("file") {
            continue;
        }
        let (Some(path), Some(sha)) = (json_field(line, "path"), json_field(line, "sha256")) else {
            continue;
        };
        let Some(unit) = corpus_unit(path) else {
            continue;
        };
        if !seen_files.insert((unit.clone(), sha.to_owned())) {
            continue;
        }
        let Ok(contents) = std::fs::read(corpus.join("blobs").join(sha)) else {
            continue;
        };
        files += 1;
        for e in lex(&contents, Sections::Any).entries {
            if e.value.contains('%') {
                values += 1;
                work.insert((unit.clone(), e.value.into_bytes()));
            }
        }
    }
    eprintln!("corpus: {files} unit files and drop-ins, {values} values with a %, {} distinct", work.len());

    let scratch = Scratch::new("corpus");
    let world = scratch.base_world();
    let cases: Vec<Case> = work
        .into_iter()
        .filter(|(_, text)| !text.contains(&0))
        .map(|(unit, text)| Case {
            unit: Some((unit.into_bytes(), false, None, None)),
            printf: Printf::Full(None),
            text,
        })
        .collect();
    let chunks: Vec<&[Case]> = cases.chunks(cases.len().div_ceil(16).max(1)).collect();
    let results = common::parallel(&chunks, |chunk| {
        let mut failures = Vec::new();
        let (n, errors) = compare(&bin, &world, chunk, &mut failures);
        Some(encode(n, &errors, &failures))
    });
    let (total, failures) = summarize(&results);
    report("cases", total, &failures, "upstream unit_full_printf()");
}
