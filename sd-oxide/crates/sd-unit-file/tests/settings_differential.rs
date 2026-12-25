// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for typed settings: unit files go through a systemd
//! v263 manager and through `settings::load()`, and what each makes of them
//! must agree.
//!
//! The manager is the unit oracle (`tools/oracle/unit-oracle.c`), a real
//! v263 `Manager` in test mode. It is asked in four ways:
//!
//! - `systemctl show`: the oracle's `serve` command opens the manager's
//!   private bus socket, and v263's own `systemctl --user show` asks it for
//!   every property. The lines of the properties `Unit::show()` covers
//!   must be the same, `LoadState` included.
//! - `deps`: the dependencies and mount requirements that come from the
//!   unit's files, which `systemctl show` cannot tell from the default ones.
//! - `conditions`: `Condition…=` and `Assert…=`, which `systemctl show`
//!   does not print.
//! - `systemd-analyze verify`, v263's own: the (file, line) pairs it
//!   complains about must be the ones we have a diagnostic for, for the
//!   lines that assign a covered setting or that the lexer rejects. Its
//!   warnings about entries of `.wants`, `.requires` and `.upholds`
//!   directories (`process_deps()`) must be ours, word for word up to the
//!   error text.
//!
//! Each manager is asked once as the system and once as the user manager.
//!
//! Environment:
//! - `SD_ORACLE_UNIT`, `SD_ORACLE_SYSTEMCTL`, `SD_ORACLE_ANALYZE`: the
//!   oracle binary (`tools/oracle/build-unit-oracle.sh`) and v263's
//!   `systemctl` and `systemd-analyze`. The tests are skipped unless all
//!   three are set.
//! - `SD_CORPUS`: a unit file corpus, by default `sd-oxide/corpus` of
//!   this repository (the directory holding
//!   `provenance.jsonl` and `blobs/`). Skipped when unset.
//! - `SD_ORACLE_CASES`: generated units (default 3000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
//! - `SD_SETTINGS_ONLY`: load only the corpus units with this in their name.
//! - `SD_SETTINGS_FAILURES`: a file to write every difference to (the test
//!   itself prints the first 40). `SD_SETTINGS_KEEP=1` keeps the scratch
//!   directories.
//!
//! The generated units are services for the most part, with targets,
//! slices (some below another one) and devices among them. They assign a
//! setting again now and then, often with
//! nothing, and take lines from `COMBINATIONS`, settings that act on each
//! other. A setting that the table marks as left out of the build
//! (`SELinuxContext=`, `AppArmorProfile=`) is not generated when the
//! oracle's `--version` says that it was built with the feature; the test
//! prints which.
//!
//! `planted_bugs_are_noticed` runs the comparison with our result changed
//! in one way at a time (see `mutate()`), and fails unless every such bug
//! shows up as a difference.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{corpus_dir, report, Rng};
use sd_unit_file::lexer::{lex, Sections};
use sd_unit_file::lookup::{LookupPaths, UnitFiles};
use sd_unit_file::resolve::Scope;
use sd_unit_file::settings::{self, covers, Unit};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write as _};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};

fn hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".to_owned();
    }
    b.iter().fold(String::new(), |mut s, c| {
        let _ = write!(s, "{c:02x}");
        s
    })
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn lossy(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

struct Tools {
    oracle: OsString,
    systemctl: OsString,
    analyze: OsString,
}

fn tools() -> Option<Tools> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing typed settings");
        return None;
    }
    let get = |name: &str| {
        let v = std::env::var_os(name);
        if v.is_none() {
            eprintln!("{name} not set, not comparing typed settings");
        }
        v
    };
    Some(Tools { oracle: get("SD_ORACLE_UNIT")?, systemctl: get("SD_ORACLE_SYSTEMCTL")?, analyze: get("SD_ORACLE_ANALYZE")? })
}

type Env = BTreeMap<String, Vec<u8>>;

/// A scratch directory. Its path has to be short: the manager's socket is
/// below it, and a socket address holds 108 bytes.
struct Scratch {
    dir: PathBuf,
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if std::env::var_os("SD_SETTINGS_KEEP").is_some() {
            return;
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Scratch {
    fn new(tag: &str) -> Scratch {
        let dir = std::env::temp_dir().join(format!("sdox-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        assert!(dir.as_os_str().len() < 60, "temporary directory {dir:?} is too long for a socket below it");
        Scratch { dir }
    }
}

/// One directory of unit files and the environment the managers run in.
struct World {
    units: PathBuf,
    env: Env,
}

impl World {
    fn new(dir: &Path) -> World {
        let units = dir.join("units");
        let runtime = dir.join("rt");
        std::fs::create_dir_all(&units).unwrap();
        std::fs::create_dir_all(runtime.join("systemd")).unwrap();
        let mut env = Env::new();
        env.insert("SYSTEMD_UNIT_PATH".to_owned(), units.clone().into_os_string().into_vec());
        env.insert("XDG_RUNTIME_DIR".to_owned(), runtime.into_os_string().into_vec());
        if let Some(home) = std::env::var_os("HOME") {
            env.insert("HOME".to_owned(), home.into_vec());
        }
        World { units, env }
    }

    fn write(&self, rel: &str, contents: &[u8]) {
        let p = self.units.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, contents).unwrap();
    }

    fn symlink(&self, rel: &str, target: &str) {
        let p = self.units.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(target, p).unwrap();
    }

    fn files(&self, scope: Scope) -> UnitFiles {
        let input = LookupPaths::input_with(scope, None, |name| self.env.get(name).cloned()).unwrap();
        UnitFiles::load(&LookupPaths::new(&input).unwrap())
    }

    fn command(&self, bin: &OsStr) -> Command {
        let mut cmd = Command::new(bin);
        cmd.env_clear();
        for (k, v) in &self.env {
            cmd.env(k, OsStr::from_bytes(v));
        }
        cmd
    }
}

/// A running oracle.
struct Session {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    runtime: Vec<u8>,
}

impl Session {
    fn start(tools: &Tools, world: &World, scope: Scope) -> Session {
        let mut child = world
            .command(&tools.oracle)
            .arg(if scope == Scope::System { "--system" } else { "--user" })
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", tools.oracle.to_string_lossy()));
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        // A socket directory of its own, so that managers of one world
        // can run side by side.
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let runtime = world.units.parent().unwrap().join(format!("s{n}"));
        std::fs::create_dir_all(runtime.join("systemd")).unwrap();
        let mut s = Session { child, stdin, stdout, runtime: runtime.into_os_string().into_vec() };
        // unit_patch_contexts() asks whether the manager knows these two.
        s.load(b"tmp.mount");
        s.load(b"var.mount");
        s
    }

    fn line(&mut self) -> String {
        let mut l = String::new();
        assert!(self.stdout.read_line(&mut l).unwrap() > 0, "oracle ended early");
        l.truncate(l.trim_end_matches('\n').len());
        l
    }

    /// `load NAME`: `None`, or the `errno` the manager refuses the name with.
    fn load(&mut self, name: &[u8]) -> Option<u32> {
        writeln!(self.stdin, "load {}", hex(name)).unwrap();
        match self.line().split_once(' ') {
            Some(("ok", _)) => None,
            Some(("err", e)) => Some(e.parse().unwrap()),
            other => panic!("oracle answered {other:?}"),
        }
    }

    /// A command that answers with lines up to a ".".
    fn block(&mut self, cmd: &str) -> Vec<String> {
        writeln!(self.stdin, "{cmd}").unwrap();
        let mut lines = Vec::new();
        loop {
            let l = self.line();
            if l == "." || l == "nounit" {
                return lines;
            }
            lines.push(l);
        }
    }

    /// `systemctl show` for `names`: the lines of each unit.
    fn show(&mut self, tools: &Tools, names: &[Vec<u8>]) -> Vec<Vec<(String, Vec<u8>)>> {
        writeln!(self.stdin, "serve {}", hex(&self.runtime)).unwrap();
        assert_eq!(self.line(), "ok -", "the oracle cannot listen on its private socket");
        let out = Command::new(&tools.systemctl)
            .env_clear()
            .env("XDG_RUNTIME_DIR", OsStr::from_bytes(&self.runtime))
            .args(["--user", "show", "--no-pager", "--"])
            .args(names.iter().map(|n| OsStr::from_bytes(n)))
            .output()
            .unwrap_or_else(|e| panic!("cannot run {}: {e}", tools.systemctl.to_string_lossy()));
        if !out.status.success() {
            // One property that cannot be read fails the whole call: ask
            // unit by unit, and mark the one it fails for.
            if names.len() > 1 {
                return names.iter().flat_map(|n| self.show(tools, std::slice::from_ref(n))).collect();
            }
            return vec![vec![(UNSHOWABLE.to_owned(), out.stderr)]];
        }
        let mut units = vec![Vec::new()];
        for l in out.stdout.split(|&c| c == b'\n') {
            if l.is_empty() {
                units.push(Vec::new());
                continue;
            }
            // "Name=value"; anything else is the rest of a value with a
            // newline in it.
            let name = l.iter().take_while(|c| c.is_ascii_alphanumeric()).count();
            let unit: &mut Vec<(String, Vec<u8>)> = units.last_mut().unwrap();
            if name > 0 && l[0].is_ascii_uppercase() && l.get(name) == Some(&b'=') {
                unit.push((lossy(&l[..name]), l[name + 1..].to_vec()));
            } else if let Some((_, value)) = unit.last_mut() {
                value.push(b'\n');
                value.extend_from_slice(l);
            }
        }
        while units.last().is_some_and(Vec::is_empty) {
            units.pop();
        }
        assert_eq!(units.len(), names.len(), "systemctl show printed another number of units than asked for");
        units
    }

    fn finish(mut self) {
        drop(self.stdin);
        assert!(self.child.wait().unwrap().success(), "oracle failed");
        let _ = std::fs::remove_dir_all(OsStr::from_bytes(&self.runtime));
    }
}

/// What `systemd-analyze verify` logs.
#[derive(Default)]
struct Complaints {
    /// The (file, line) pairs it logs about.
    lines: BTreeSet<(PathBuf, u32)>,
    /// Its warnings about entries of `.wants`, `.requires` and `.upholds`
    /// directories, as "UNIT: MESSAGE", without the error text after
    /// "ignoring".
    dependency_dirs: BTreeSet<String>,
}

const DEPENDENCY_DIR_WARNINGS: &[&str] =
    &[" dependency dropin ", " dropin ", ": readlink(\"", ": Failed to extract file name for dropin target "];

fn analyze(tools: &Tools, world: &World, scope: Scope, names: &[Vec<u8>]) -> Complaints {
    let mut found = Complaints::default();
    for batch in names.chunks(40) {
        let mut cmd = world.command(&tools.analyze);
        cmd.args(["verify", "--man=no"]);
        if scope != Scope::System {
            cmd.arg("--user");
        }
        // It takes its arguments for files and looks for units next to
        // them, here in a directory without any.
        cmd.current_dir(world.units.parent().unwrap());
        cmd.arg("--").args(batch.iter().map(|n| OsStr::from_bytes(n)));
        let out = cmd.output().unwrap_or_else(|e| panic!("cannot run {}: {e}", tools.analyze.to_string_lossy()));
        // It exits with 1 when a unit is not right, which is the point.
        assert!(
            out.status.code().is_some(),
            "systemd-analyze verify died ({:?}) on {:?} in {}\n{}",
            out.status,
            batch.iter().map(|n| lossy(n)).collect::<Vec<_>>(),
            world.units.display(),
            lossy(&out.stderr).lines().rev().take(5).collect::<Vec<_>>().join("\n")
        );
        assert!(
            !lossy(&out.stderr).contains("Couldn't process aliases"),
            "systemd-analyze verify did not look at {:?}",
            batch.iter().map(|n| lossy(n)).collect::<Vec<_>>()
        );
        for l in out.stderr.split(|&c| c == b'\n') {
            // "/path/to/file:LINE: message"
            if l.first() != Some(&b'/') {
                let text = lossy(l);
                // "Cannot add dependency job" is another matter.
                if DEPENDENCY_DIR_WARNINGS.iter().any(|m| text.contains(m))
                    || (text.contains(": Cannot add ") && text.contains(" dependency on "))
                {
                    let text = match text.find(", ignoring: ") {
                        Some(at) => text[..at + ", ignoring".len()].to_owned(),
                        None => text,
                    };
                    found.dependency_dirs.insert(text);
                }
                continue;
            }
            let Some(colon) = l.iter().position(|&c| c == b':') else {
                continue;
            };
            let rest = &l[colon + 1..];
            let digits = rest.iter().take_while(|c| c.is_ascii_digit()).count();
            if digits == 0 || !rest[digits..].starts_with(b": ") {
                continue;
            }
            let line = std::str::from_utf8(&rest[..digits]).unwrap().parse().unwrap();
            found.lines.insert((PathBuf::from(OsString::from_vec(l[..colon].to_vec())), line));
        }
    }
    found
}

/// Whether upstream adds a dependency like this one without a unit file
/// asking for it by name.
fn implied(kind: &str, name: &str, triggers: &[&str]) -> bool {
    // A timer, path or socket unit and the unit it starts.
    if matches!(kind, "Triggers" | "Before" | "References") && triggers.contains(&name) {
        return true;
    }
    match kind {
        "RequiresMountsFor" | "WantsMountsFor" => true,
        "After" | "Requires" | "Wants" | "References" => {
            name.ends_with(".slice")
                || name.ends_with(".mount")
                || name.starts_with("systemd-journald")
                || matches!(
                    name,
                    "systemd-journald.socket"
                        | "systemd-tmpfiles-setup.service"
                        | "systemd-remount-fs.service"
                        | "systemd-udevd.service"
                        | "systemd-ptybrokerd.socket"
                        | "dbus.socket"
                        | "systemd-oomd.service"
                        | "modprobe@loop.service"
                        | "modprobe@dm_mod.service"
                        | "modprobe@dm_verity.service"
                )
        }
        _ => false,
    }
}

/// Settings that are not covered but change a property that is: the key,
/// and the properties that are then left out of the comparison for the
/// unit.
const INTERFERENCE: &[(&str, &[&str])] = &[
    // exec_context_has_vpicked_extensions() decides what is refreshed by
    // default.
    ("ExtensionImages", &["RefreshOnReload"]),
];

/// The properties not to compare for `unit`, by `INTERFERENCE`.
fn interference(unit: &Unit) -> Vec<&'static str> {
    let mut out = Vec::new();
    for file in unit.fragment.iter().chain(&unit.dropins) {
        let Ok(data) = std::fs::read(file) else {
            continue;
        };
        for e in lex(&data, Sections::Any).entries {
            for (key, props) in INTERFERENCE {
                if e.key == *key {
                    out.extend(props.iter().copied());
                }
            }
        }
    }
    out
}

/// What the comparison found.
#[derive(Default)]
struct Tally {
    units: usize,
    properties: usize,
    dependencies: usize,
    conditions: usize,
    diagnostics: usize,
    dependency_dirs: usize,
    /// Our warnings about dependency directories, by kind.
    dependency_dir_kinds: BTreeMap<String, usize>,
    /// Units that systemd-analyze verify cannot be asked about.
    unverified: usize,
    /// How upstream left the units: `loaded`, `bad-setting`, ...
    states: BTreeMap<String, usize>,
    /// Assignments of covered settings in the compared units, per key.
    keys: BTreeMap<String, usize>,
    failures: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.units += other.units;
        self.properties += other.properties;
        self.dependencies += other.dependencies;
        self.conditions += other.conditions;
        self.diagnostics += other.diagnostics;
        self.dependency_dirs += other.dependency_dirs;
        for (k, n) in other.dependency_dir_kinds {
            *self.dependency_dir_kinds.entry(k).or_default() += n;
        }
        self.unverified += other.unverified;
        for (k, v) in other.states {
            *self.states.entry(k).or_default() += v;
        }
        for (k, v) in other.keys {
            *self.keys.entry(k).or_default() += v;
        }
        self.failures.extend(other.failures);
    }
}

/// Our result with a bug planted, to see that the comparison notices.
fn mutate(unit: &mut Unit, what: &str) {
    match what {
        // A time span off by a microsecond.
        "usec" => {
            for v in unit.values.values_mut() {
                if let settings::Value::Usec(u) = v {
                    if *u != u64::MAX && *u != 0 {
                        *u += 1;
                    }
                }
            }
        }
        // Booleans read the wrong way round. All of them: a few units set
        // any given one, and in some runs none that is compared does.
        "bool" => {
            for v in unit.values.values_mut() {
                if let settings::Value::Bool(b) = v {
                    *b = !*b;
                }
            }
        }
        // The last dependency forgotten.
        "dep" => {
            unit.dependencies.pop();
        }
        // The "-" prefix of commands not seen.
        "exec" => {
            for c in unit.commands.values_mut().flatten() {
                c.ignore_failure = false;
            }
        }
        // Negation of conditions lost.
        "condition" => {
            for c in &mut unit.conditions {
                c.negate = false;
            }
        }
        // A byte of the accumulated standard input dropped.
        "stdin" => {
            unit.stdin_data.pop();
        }
        // A warning less.
        "diagnostic" => {
            unit.diagnostics.pop();
        }
        // A warning about a dependency directory less.
        "dependency-dir" => {
            unit.dependency_warnings.pop();
        }
        // The unit files the manager carries not known.
        "builtin" => {
            if unit.fragment.is_none() && settings::builtin_unit_lookup(&unit.name).is_some() {
                unit.load_state = settings::LoadState::NotFound;
            }
        }
        // A unit that is refused taken for a good one.
        "state" => unit.load_state = settings::LoadState::Loaded,
        // The last word of Environment= dropped.
        "environment" => {
            if let Some(settings::Value::Strv(l)) = unit.values.get_mut("Environment") {
                l.pop();
            }
        }
        other => panic!("{other} is not a mutation"),
    }
}

/// Compares what both sides make of `names` in `world`.
/// Stands in for the properties of a unit `systemctl show` fails for.
const UNSHOWABLE: &str = "(systemctl show failed)";

/// Properties that upstream renders from a hash `Set`, whose iteration order
/// is seeded per manager process and so is not deterministic:
/// `IPAddressAllow`/`IPAddressDeny` (`property_get_ip_address_access()` over a
/// `Set` of prefixes) and `RestrictNetworkInterfaces`
/// (`bus_message_append_string_set()`, which does not sort). Their value
/// carries no order, so the comparison sorts the whitespace-separated tokens
/// on both sides. `RestrictNetworkInterfaces` keeps its optional leading `~`
/// (the deny-list marker) apart so sorting does not move it between interfaces.
const UNORDERED_SET_PROPERTIES: &[&str] = &["IPAddressAllow", "IPAddressDeny", "RestrictNetworkInterfaces"];

fn normalize_unordered(prop: &str, value: String) -> String {
    if !UNORDERED_SET_PROPERTIES.contains(&prop) {
        return value;
    }
    let (marker, body) = match value.strip_prefix('~') {
        Some(rest) => ("~", rest),
        None => ("", value.as_str()),
    };
    let mut tokens: Vec<&str> = body.split_whitespace().collect();
    tokens.sort_unstable();
    format!("{marker}{}", tokens.join(" "))
}

fn compare(tools: &Tools, world: &World, scope: Scope, names: &[Vec<u8>], mutation: Option<&str>) -> Tally {
    let mut tally = Tally::default();
    let scope_name = if scope == Scope::System { "system" } else { "user" };
    let files = world.files(scope);
    let getenv = |name: &str| world.env.get(name).cloned();

    let mut session = Session::start(tools, world, scope);
    let mut theirs = Vec::new();
    for name in names {
        let refused = session.load(name);
        let (deps, conditions) = match refused {
            Some(_) => (Vec::new(), Vec::new()),
            None => (session.block("deps"), session.block("conditions")),
        };
        theirs.push((refused, deps, conditions));
    }
    let loadable: Vec<Vec<u8>> = names.iter().zip(&theirs).filter(|(_, t)| t.0.is_none()).map(|(n, _)| n.clone()).collect();
    let mut shown = Vec::new();
    for batch in loadable.chunks(50) {
        shown.extend(session.show(tools, batch));
    }
    session.finish();
    let mut shown = shown.into_iter();
    // "a:b" tells systemd-analyze verify to look at file a under the name
    // b, so a unit with a colon in its name cannot be named to it.
    let verifiable: Vec<Vec<u8>> = loadable.iter().filter(|n| !n.contains(&b':')).cloned().collect();
    let complaints = analyze(tools, world, scope, &verifiable);

    for (name, (refused, deps, conditions)) in names.iter().zip(theirs) {
        tally.units += 1;
        let mut fail = |what: &str, theirs: &dyn std::fmt::Debug, ours: &dyn std::fmt::Debug| {
            tally.failures.push(format!(
                "{scope_name} manager, {} in {}: {what}\n    upstream: {theirs:?}\n    ours:     {ours:?}",
                lossy(name),
                world.units.display()
            ));
        };
        let ours = settings::load(&files, scope, name, &getenv);
        let mut ours = match (ours, refused) {
            (Err(_), Some(_)) => {
                *tally.states.entry("refused name".to_owned()).or_default() += 1;
                continue;
            }
            (Ok(u), None) => u,
            (ours, refused) => {
                fail("loading", &refused, &ours.map(|u| u.load_state));
                continue;
            }
        };
        if let Some(what) = mutation {
            mutate(&mut ours, what);
        }

        // Two services may not have the same BusName=: the second one
        // fails to load, whatever its files say. Which one is second is
        // the manager's affair, so ask a manager that has only this unit.
        let state_of = |lines: &[(String, Vec<u8>)]| lines.iter().find(|(n, _)| n == "LoadState").map_or_else(String::new, |(_, v)| lossy(v));
        if names.len() > 1 && ours.values.contains_key("BusName") && ours.load_state.as_str() != "error" {
            let theirs_state = shown.as_slice().first().map(|l| state_of(l));
            if theirs_state.as_deref() == Some("error") {
                shown.next();
                tally.units -= 1;
                tally.add(compare(tools, world, scope, std::slice::from_ref(name), mutation));
                continue;
            }
        }

        // Properties.
        let theirs: Vec<(String, Vec<u8>)> = shown.next().unwrap();
        if let Some((_, error)) = theirs.iter().find(|(n, _)| n == UNSHOWABLE) {
            // Reading {State,Cache,Logs}DirectoryQuotaUsage opens the
            // directory, which is not there before the unit ran
            // (docs/upstream-issues.md, entry 16), with accounting or
            // with a quota.
            let accounted = ["State", "Cache", "Logs"].iter().any(|d| {
                let has = |k: String| ours.show().iter().any(|(n, v)| *n == k && !v.is_empty() && v != b"no");
                has(format!("{d}Directory"))
                    && (has(format!("{d}DirectoryAccounting"))
                        || ours.show().iter().any(|(n, v)| *n == format!("{d}DirectoryQuota") && v != b"[not set]"))
            });
            // CPUAffinity=numa with a node the host does not have: ours
            // says that it fails, and with which error.
            let predicted = ours.show_error().map(|e| {
                let text = std::io::Error::from_raw_os_error(e).to_string();
                text.split(" (os error").next().unwrap_or_default().to_owned()
            });
            if predicted.as_ref().is_some_and(|text| lossy(error).contains(text.as_str())) {
                *tally.states.entry("not shown by systemctl, as expected".to_owned()).or_default() += 1;
            } else if accounted && lossy(error).contains("No such file or directory") {
                *tally.states.entry("not shown by systemctl, not compared".to_owned()).or_default() += 1;
            } else {
                fail("systemctl show", &lossy(error), &"a unit that can be shown");
            }
            continue;
        }
        if let Some(e) = ours.show_error() {
            fail("systemctl show", &"a unit that can be shown", &format!("fails with errno {e}"));
            continue;
        }
        let state = state_of(&theirs);
        *tally.states.entry(state).or_default() += 1;
        // -.mount and init.scope, which the manager makes itself, are not
        // what their files say. The slices it makes are, but for what
        // slice_load() gives them first.
        if theirs.iter().any(|(n, v)| n == "Perpetual" && v == b"yes") && !name.ends_with(b".slice") {
            *tally.states.entry("perpetual, not compared".to_owned()).or_default() += 1;
            continue;
        }
        let ty = name.rsplit(|&c| c == b'.').next().unwrap_or_default();
        let interfering = interference(&ours);
        let our_lines = ours.show();
        for prop in Unit::shown_properties(name) {
            // Whether a unit of these types loads is decided by their own
            // sections, which are not covered. Nor is what they are
            // called without a Description=.
            if !matches!(ty, b"service" | b"target" | b"scope" | b"slice" | b"device")
                && (prop == "LoadState" || (prop == "Description" && !ours.values.contains_key("Description")))
            {
                continue;
            }
            if interfering.contains(&prop.as_str()) {
                continue;
            }
            let pick = |lines: &[(String, Vec<u8>)]| -> Vec<String> {
                lines
                    .iter()
                    .filter(|(n, _)| *n == prop)
                    .map(|(_, v)| normalize_unordered(&prop, lossy(v)))
                    .collect()
            };
            let (t, o) = (pick(&theirs), pick(&our_lines));
            // Without a setting, these are what the manager itself runs with.
            // That holds only as long as the unit's files did not set them.
            // TimerSlackNSec reads back the manager's own timer slack (via
            // prctl) when the file does not set it, so an unset one cannot be
            // compared, like Nice and the others here.
            if o.is_empty()
                && ((matches!(prop.as_str(), "Nice" | "OOMScoreAdjust" | "TasksMax" | "CoredumpFilter" | "TimerSlackNSec")
                    && !ours.values.contains_key(prop.as_str()))
                    || matches!(prop.as_str(), "IOSchedulingClass" | "IOSchedulingPriority")
                    || prop.starts_with("Limit"))
            {
                continue;
            }
            tally.properties += 1;
            if t != o {
                fail(&prop, &t, &o);
            }
        }

        // Dependencies and mount requirements from the unit's files.
        let mut t: Vec<(String, String)> =
            deps.iter().map(|l| l.split_once(' ').map(|(k, n)| (k.to_owned(), lossy(&unhex(n)))).unwrap()).collect();
        let mut o: Vec<(String, String)> = ours
            .dependencies
            .iter()
            .chain(&ours.mounts_for)
            .map(|(k, n)| ((*k).to_owned(), lossy(n)))
            .collect();
        t.sort();
        o.sort();
        tally.dependencies += o.len();
        // Everything we read must be there. Upstream files more under the
        // same origin: the unit's slice, the mount units of the paths it
        // needs, and what its execution settings imply
        // (unit_add_exec_dependencies()). Which of those there are depends
        // on what else the manager has loaded.
        let missing: Vec<&(String, String)> = o.iter().filter(|x| !t.contains(x)).collect();
        let triggers: Vec<&str> = t.iter().filter(|x| x.0 == "Triggers").map(|x| x.1.as_str()).collect();
        let extra: Vec<&(String, String)> = t.iter().filter(|x| !o.contains(x) && !implied(&x.0, &x.1, &triggers)).collect();
        if !missing.is_empty() || !extra.is_empty() {
            fail("dependencies (only on one side)", &extra, &missing);
        }

        // Conditions and asserts.
        let ours_conditions: Vec<String> = [("Condition", &ours.conditions), ("Assert", &ours.asserts)]
            .iter()
            .flat_map(|(prefix, list)| {
                list.iter().map(move |c| {
                    format!("{prefix} Condition{} {} {} {}", c.kind, u8::from(c.trigger), u8::from(c.negate), hex(&c.parameter))
                })
            })
            .collect();
        tally.conditions += conditions.len();
        if conditions != ours_conditions {
            let readable = |l: &[String]| -> Vec<String> {
                l.iter()
                    .map(|l| match l.rsplit_once(' ') {
                        Some((head, p)) => format!("{head} {}", lossy(&unhex(p))),
                        None => l.clone(),
                    })
                    .collect()
            };
            fail("conditions", &readable(&conditions), &readable(&ours_conditions));
        }

        // Diagnostics, for the files of this unit.
        if name.contains(&b':') {
            tally.unverified += 1;
            continue;
        }
        let mut unit_files: Vec<PathBuf> = ours.fragment.iter().cloned().collect();
        unit_files.extend(ours.dropins.iter().cloned());
        let mut t: BTreeSet<(PathBuf, u32)> = BTreeSet::new();
        for file in &unit_files {
            let Ok(data) = std::fs::read(file) else {
                continue;
            };
            // Which setting a line assigns.
            let lexed = lex(&data, Sections::Any);
            let mut covered: BTreeMap<u32, bool> = BTreeMap::new();
            for e in &lexed.entries {
                let c = covers(&e.section, &e.key);
                if c == Some(true) {
                    *tally.keys.entry(format!("[{}] {}", e.section, e.key)).or_default() += 1;
                }
                covered.insert(e.line, c != Some(false));
            }
            for (f, line) in complaints.lines.iter().filter(|(f, _)| f == file) {
                if covered.get(line).copied().unwrap_or(true) {
                    t.insert((f.clone(), *line));
                }
            }
        }
        let o: BTreeSet<(PathBuf, u32)> = ours.diagnostics.iter().map(|d| (d.file.clone(), d.line)).collect();
        tally.diagnostics += t.len();
        if t != o {
            let messages: Vec<String> = ours
                .diagnostics
                .iter()
                .filter(|d| !t.contains(&(d.file.clone(), d.line)))
                .map(|d| format!("{}:{}: {}", d.file.display(), d.line, d.message))
                .collect();
            fail(
                "diagnostics (only on one side)",
                &t.difference(&o).collect::<Vec<_>>(),
                &(o.difference(&t).collect::<Vec<_>>(), messages),
            );
        }

        // Warnings about the unit's dependency directories.
        let prefix = format!("{}: ", lossy(name));
        let t: BTreeSet<String> = complaints.dependency_dirs.iter().filter(|l| l.starts_with(&prefix)).cloned().collect();
        let o: BTreeSet<String> = ours.dependency_warnings.iter().map(|w| format!("{prefix}{}", w.message())).collect();
        tally.dependency_dirs += t.len();
        for w in &ours.dependency_warnings {
            let kind = format!("{:?}", w.problem);
            *tally.dependency_dir_kinds.entry(kind.split('(').next().unwrap_or_default().to_owned()).or_default() += 1;
        }
        if t != o {
            fail(
                "dependency directory warnings (only on one side)",
                &t.difference(&o).collect::<Vec<_>>(),
                &o.difference(&t).collect::<Vec<_>>(),
            );
        }
    }
    tally
}

// ---------------------------------------------------------------------------
// Generated unit files.
// ---------------------------------------------------------------------------

const BOOLS: &[&str] = &["yes", "no", "true", "false", "1", "0", "on", "off", "y", "n", "t", "f", "YES", "", "maybe", "2", " yes"];
const SECS: &[&str] = &[
    "5", "5s", "1min 30s", "infinity", "0", "500ms", "1.5", "2h", "bogus", "-1", "1y", "18446744073709551615", "1us", "3 m",
    "1.5.5", "", "90", "0.000001", "1h 2min 3s 4ms 5us", "5 s", "12month", "1.", ".5", "1e3", "18446744073709551615us",
    "18446744073709551614us", "5sec", "5  min", "0x10", "+5",
];
const NUMBERS: &[&str] =
    &["0", "1", "5", "255", "256", "4294967295", "4294967296", "-1", "0x10", "010", "abc", "+5", " 7", "", "7 ", "1.5", "99999999999999999999",
      // Prefixes: mangle_base() takes "0b" and "0o" away at the start and
      // leaves white space and a sign after them to strtoul(), which knows
      // neither prefix.
      "0b11", "0B101", "0o17", "0O7", "0b", "0o", "0b2", "0o8", "+0b11", "-0b11", "+0B1", "+0o17", "0b0b1", "0B0b1", "0b0B1", "0o0b1", "0o0o7",
      "0b0x1", "0b -1", "0b -0", "0b +1", "0b 1", "0B -11", "0o -1", "0o +7", "0b-1", "0o-7",
      // Minus 2^64 - 1 is 1 in 64 bits, minus 2^64 is too large to be read.
      "0b -1111111111111111111111111111111111111111111111111111111111111111",
      "0b -11111111111111111111111111111111111111111111111111111111111111111", "0o -1777777777777777777777"];
const MODES: &[&str] = &["0644", "755", "7777", "8", "10000", "abc", "", "0", "0o755", "-1", "07777", "017777", "0b1", "0b11"];
const SIGNALS: &[&str] = &[
    "SIGTERM", "TERM", "15", "RTMIN+3", "SIGRTMAX-1", "0", "65", "64", "bogus", "sigterm", "SIGRTMIN", "RTMAX", "RTMIN+31",
    "RTMAX-31", "RTMIN-1", "SIGIOT", "POLL", "CLD", "", "9", "SIGSIG", "RTMIN+", "+15", " 15",
];
const TEXTS: &[&str] = &[
    "Some thing", "%n", "%i and %p", "100%%", "%z", "a\\x20b", "", "\"quoted\"", "tab\there", "\u{e9}t\u{e9}", "%N %I %j %J %f", "%t/x %S %C %L %E",
    "%h %u %U", "trailing %", "x\u{7}y", "a  b", "'single'", "%H %m %b %v", "%%n", "back\\slash",
];
const PATHS: &[&str] = &[
    "/abs/path", "relative", "/a/../b", "/a//b/", "%t/x", "-/x", "~", "", "/var/run/x.pid", "/", "/a/./b", "/run/%n.pid", "/x y", "-",
    "-~", "/%i", "x.pid", "/tmp/", "/var/", "%S/x", "/a/b/..", "-relative", "/home/user", "\"/quoted\"",
];
const NAMES: &[&str] = &[
    "a.service", "b.target", "foo@.service", "foo@x.service", "c.socket", "bad name", "%i.service", "%p@%i.service", "%n", "nosuffix",
    "x.device", "a.mount", "tmp.mount", "\"q.service\"", "d.service", "e@%i.target", "%N.target", "foo@%n.service", "sub-%p.slice", "/abs",
    "a.service.d", "x.bogus", "-.mount", "%j.timer", "%%.service",
];
const EXECS: &[&str] = &[
    "/bin/true", "/bin/echo a b", "-/bin/false", "@/bin/sh sh -c 'exit 0'", "+/bin/id", "!/bin/id", "!!/bin/id", ":/bin/echo $HOME",
    "|echo hi", "-@:+/bin/x arg", "relative arg", "/bin/a ; /bin/b", "/bin/a \\; b", "/bin/a;", ";", "", "/bin/echo \"quoted arg\" 'single'",
    "/bin/echo %n %i %%", "/bin/echo \"unterminated", "/bin/echo a\\x20b \\n", "/dir/ arg", "/bin/a ; ; /bin/b", "-", "@", "@/bin/x",
    "/bin/%i", "%z/bin", "/bin/echo ${VAR} $VAR $$", "  /bin/spaces  a  ", "/bin/a ;/bin/b", "/bin/a ; -/bin/b x ; +/bin/c", "|", "-|false",
    "/bin/echo \\", "/bin/../bin/x", "//bin//x", "/bin/echo \\x", "!!!/bin/x", "+-/bin/x", "-+!/bin/x", "/bin/echo ';' x", "/a/b/c.d %%s",
    "echo", ".", "..", "a/b", "/bin/echo caf\u{e9}", "/bin/echo \"a;b\" ;",
];
const ENVS: &[&str] = &[
    "A=b", "\"A=b c\"", "'X=1' Y=2", "bad", "=x", "A=%n", "1A=x", "\"unterminated", "A=1 A=2", "B=", "A_B=c\\x20d", "A=\\n", "a-b=c",
    "\"A=multi word\" \"B=%i\"", "", "Z=%z", "LONG=%t/%n", "C='q \"x\"'", "A=$B", "A=caf\u{e9}", "\"E=a\\nb\"", "A=b;c",
];
const USERS: &[&str] = &[
    "root", "nobody", "0", "65535", "bad name", "-1", "foo:bar", "%u", "", "daemon", "1000", "x/y", "4294967295", "user.name", "-x", ".", "..", "1x",
    "%i", " lead", "\u{e9}", "65534", "%U", "007",
];
const STDIO_IN: &[&str] = &[
    "null", "tty", "tty-force", "tty-fail", "tty-graceful", "socket", "data", "fd:name", "fd:", "file:/x", "file:rel", "bogus", "", "fd:%n", "fd:a:b",
    "broker", "file:/a/../b", "journal",
];
const STDIO_OUT: &[&str] = &[
    "inherit", "null", "tty", "kmsg", "kmsg+console", "journal", "journal+console", "socket", "fd:name", "file:/x", "append:/x", "truncate:/x",
    "syslog", "syslog+console", "bogus", "", "file:rel", "fd:", "append:%t/log", "fd:bad:name", "broker", "file:/a/..",
];
const CONDITIONS: &[&str] = &[
    "/some/path", "!/some/path", "|/some/path", "|!/some/path", "!|/x", "relative", "", "/a/../b", "%t/x", "| /x", "! /x", "vm", "!container",
    "x86-64", "|!arm", " |x", "/x y", "%z", "ac", ">=5.0", "debug", "/%i", "||x", "!!x",
];
const URLS: &[&str] = &[
    "man:foo(1)", "http://example.com/", "https://example.com/a?b", "bogus", "file:/x", "info:x", "man:", "ftp://x", "\"man:a b\"",
    "man:foo(1) http://x/ bad", "", "%n", "man:%p(8)", "http://caf\u{e9}/", "'https://x/y z'",
];

/// The syslog facilities by name.
const FACILITIES: &[&str] = &[
    "kern", "user", "mail", "daemon", "auth", "syslog", "lpr", "news", "uucp", "cron", "authpriv", "ftp", "local0", "local1", "local2",
    "local3", "local4", "local5", "local6", "local7",
];

fn pick<'a>(rng: &mut Rng, pool: &[&'a str]) -> &'a str {
    pool[rng.below(pool.len())]
}

/// Several of `pool`, separated by blanks.
fn several(rng: &mut Rng, pool: &[&str]) -> String {
    (0..1 + rng.below(3)).map(|_| pick(rng, pool)).collect::<Vec<_>>().join(if rng.below(8) == 0 { "  " } else { " " })
}

/// A value for a setting that `parser` reads.
fn gen_value(rng: &mut Rng, parser: &str, key: &str) -> String {
    if rng.below(25) == 0 {
        return String::new();
    }
    if rng.below(40) == 0 {
        // Something of another kind altogether.
        let pools: &[&[&str]] = &[BOOLS, SECS, NUMBERS, TEXTS, PATHS, NAMES, EXECS];
        let pool = pools[rng.below(pools.len())];
        return pick(rng, pool).to_owned();
    }
    let words = |w: &[&str]| -> Vec<String> { w.iter().map(|s| (*s).to_owned()).collect() };
    let enumeration = |rng: &mut Rng, w: &[&str]| -> String {
        match rng.below(8) {
            0 => pick(rng, BOOLS).to_owned(),
            1 => pick(rng, &["bogus", "ALWAYS", " no", "none", "default", "full", "strict", "main"]).to_owned(),
            _ => pick(rng, w).to_owned(),
        }
    };
    match parser {
        "config_parse_bool" | "config_parse_tristate" | "config_parse_job_mode_isolate" => pick(rng, BOOLS).to_owned(),
        "config_parse_sec"
        | "config_parse_sec_fix_0"
        | "config_parse_service_timeout"
        | "config_parse_service_timeout_abort"
        | "config_parse_job_timeout_sec"
        | "config_parse_job_running_timeout_sec" => pick(rng, SECS).to_owned(),
        "config_parse_concurrency_max" if rng.below(3) == 0 => pick(rng, &["infinity", "", "Infinity", " infinity", "-1", "4294967296"]).to_owned(),
        "config_parse_unsigned" | "config_parse_exit_status" | "config_parse_exec_io_priority" | "config_parse_tty_size" | "config_parse_concurrency_max" => {
            pick(rng, NUMBERS).to_owned()
        }
        "config_parse_exec_nice" | "config_parse_exec_oom_score_adjust" => {
            pick(rng, &["0", "-20", "19", "20", "-21", "5", "-1000", "1000", "1001", "x", "", "+3", "99999999999", " 4", "0x5",
                        "0b11", "-0b11", "+0b1", "0b -11", "0b0b1", "0o -7", "-0o7", "0B +1"]).to_owned()
        }
        "config_parse_mode" => pick(rng, MODES).to_owned(),
        "config_parse_log_level" => pick(
            rng,
            &["emerg", "alert", "crit", "err", "warning", "notice", "info", "debug", "0", "7", "8", "3", "+4", " 5", "05", "0x6", "error", "WARNING",
              "-1", "x", "4294967296", "1.5"],
        )
        .to_owned(),
        "config_parse_log_facility" => match rng.below(3) {
            0 => pick(rng, &["0", "12", "15", "23", "24", "127", "128", "-1", "local8", "DAEMON", "0x10", "x"]).to_owned(),
            _ => pick(rng, FACILITIES).to_owned(),
        },
        "config_parse_cg_cpu_weight" | "config_parse_cg_weight" => {
            pick(rng, &["1", "100", "10000", "10001", "0", "idle", "IDLE", "-1", "50%", "0x64", "+7", " 9", "x", "1.5", "18446744073709551616", "010"]).to_owned()
        }
        "config_parse_cpu_quota" => pick(
            rng,
            &["50%", "150%", "0%", "0.01%", "100%", "1000%", "5\u{2030}", "5.5\u{2030}", "77\u{2031}", "12.34%", "12.345%", "50", "x", "-5%", "+5%",
              "21474836%", "21474837%", "99999999999%", "05%", "%", "1%%", " 5%", "0\u{2031}", "1\u{2031}"],
        )
        .to_owned(),
        "config_parse_sec_def_infinity" | "config_parse_managed_oom_mem_pressure_duration_sec" => {
            if rng.below(3) == 0 {
                pick(rng, &["1s", "999ms", "1000ms", "0", "infinity", "1us", "1h", "999999us", "1000001us"]).to_owned()
            } else {
                pick(rng, SECS).to_owned()
            }
        }
        // Units that ask for "kill" fail to load on some hosts: a few do.
        "config_parse_managed_oom_mode" => pick(rng, &["auto", "auto", "auto", "kill", "Kill", "no", "none", "0", "kill x", "x"]).to_owned(),
        "config_parse_managed_oom_rules" => {
            if rng.below(2) == 0 {
                return pick(rng, &["a/b", "*", ".", "\"open", "x\\y", "''"]).to_owned();
            }
            several(rng, &["a", "b.c", "a/b", "\"q q\"", "x\\y", "*", "caf\u{e9}", "..", "a", "'b.c'", "d\\", "%n", "\"open"])
        }
        "config_parse_managed_oom_mem_pressure_limit" => pick(
            rng,
            &["50%", "55.5%", "0%", "100%", "101%", "0.01%", "5\u{2030}", "77\u{2031}", "10000\u{2031}", "10001\u{2031}", "50", "x", "12.345%", "1G", "+5%"],
        )
        .to_owned(),
        "config_parse_exec_cpu_sched_policy" => pick(
            rng,
            &["other", "batch", "idle", "fifo", "rr", "ext", "0", "1", "2", "3", "4", "5", "6", "7", "8", "99", "2147483647", "2147483648",
              "-1", "RR", "deadline", "x", "0x2", " 1"],
        )
        .to_owned(),
        "config_parse_exec_cpu_sched_prio" => {
            pick(rng, &["0", "1", "50", "99", "100", "-1", "x", "+5", "0x10", " 7", "1.5", "99999999999", "010"]).to_owned()
        }
        "config_parse_exec_secure_bits" => {
            let n = 1 + rng.below(3);
            (0..n)
                .map(|_| {
                    pick(
                        rng,
                        &["keep-caps", "keep-caps-locked", "no-setuid-fixup", "no-setuid-fixup-locked", "noroot", "noroot-locked",
                          "no-cap-ambient-raise", "no-cap-ambient-raise-locked", "exec-restrict-file", "exec-restrict-file-locked",
                          "exec-deny-interactive", "exec-deny-interactive-locked", "bogus", "\"noroot\"", "'keep-caps'", "\"open", "KEEP-CAPS",
                          "5", "no\\root"],
                    )
                })
                .collect::<Vec<_>>()
                .join(" ")
        }
        "config_parse_exec_mount_propagation_flag" => {
            pick(rng, &["shared", "slave", "private", "SHARED", "yes", "no", "rshared", "x", "shared slave", "0"]).to_owned()
        }
        "config_parse_exec_coredump_filter" => {
            let n = 1 + rng.below(3);
            (0..n)
                .map(|_| {
                    pick(
                        rng,
                        &["default", "all", "private-anonymous", "shared-anonymous", "private-file-backed", "shared-file-backed", "elf-headers",
                          "private-huge", "shared-huge", "private-dax", "shared-dax", "0x100", "0", "33", "ff", "0xffffffffffffffff",
                          "0x10000000000000000", "100000000", "bogus", "-1", "ALL", "\"all\"", "+1", "0X2"],
                    )
                })
                .collect::<Vec<_>>()
                .join(" ")
        }
        "config_parse_exec_quota" => pick(
            rng,
            &["off", "OFF", "10%", "55.5%", "0%", "100%", "101%", "0.4%", "0.5%", "99.5%", "5\u{2030}", "77\u{2031}", "1G", "1K", "0", "4096", "1.5M",
              "x", "infinity", "-1", "16E", "17E", "18446744073709551615", "18446744073709551614", "1k", "no", "12.345%", "+5%", " 5%"],
        )
        .to_owned(),
        "config_parse_delegate_subgroup" => pick(
            rng,
            &["sub", "foo.bar", "_x", ".x", ".", "..", "a/b", "cgroup.procs", "cgroupx", "cpu.max", "cpux", "cpu", "memory.", "bpf-firewall.x",
              "tasks", "notify_on_release", "release_agent", "task", "%n", "a b", "\u{e9}", "x\\y", "io.stat", "pids"],
        )
        .to_owned(),
        // DisableControllers=: space-separated controller names accumulated
        // into a mask, valid ones mixed with unknown names (skipped),
        // duplicates and a controller-like word that is not one.
        "config_parse_disable_controllers" => {
            let n = 1 + rng.below(3);
            (0..n)
                .map(|_| {
                    pick(
                        rng,
                        &["cpu", "io", "memory", "pids", "cpuset", "cpuacct", "blkio", "devices", "bpf-firewall", "bpf-devices",
                          "bpf-foreign", "bpf-socket-bind", "bpf-restrict-network-interfaces", "bpf-bind-network-interface",
                          "cpu memory", "cpu cpu", "bogus", "CPU", "net_cls", "", "cpu.max", "\"cpu\""],
                    )
                })
                .collect::<Vec<_>>()
                .join(" ")
        }
        // RestrictAddressFamilies=: a list of address-family names, allow or
        // (with a leading `~`) deny, "none" and an empty reset, names with and
        // without the AF_ prefix and in mixed case, aliases that fold onto a
        // canonical name, duplicates, unknown families (skipped with a
        // warning) and comma separators.
        "config_parse_address_families" => match rng.below(10) {
            0 => pick(rng, &["none", "", "~", "AF_INET", "~AF_INET", "none ", "NONE"]).to_owned(),
            _ => {
                let n = 1 + rng.below(4);
                (0..n)
                    .map(|_| {
                        pick(
                            rng,
                            &["AF_INET", "AF_INET6", "AF_UNIX", "AF_NETLINK", "AF_PACKET", "inet", "unix", "AF_local",
                              "local", "AF_FILE", "AF_ROUTE", "netlink", "decnet", "bluetooth", "AF_VSOCK", "AF_BOGUS",
                              "bogus", "", "AF_INET,AF_UNIX", "~AF_INET", "AF_", "AF_INET6", "AF_UNIX"],
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(if rng.below(2) == 0 { " " } else { "," })
            }
        },
        // Slice=: a slice name (specifier-expanded, must load as a slice),
        // non-slice names and ill-formed ones that are refused and leave the
        // default, the root slice, and nested slices.
        "config_parse_unit_slice" => pick(
            rng,
            &["foo.slice", "a.slice", "-.slice", "my-sub.slice", "parent-child.slice", "notaslice.service", "x.target", "a--b.slice",
              "-b.slice", "b-.slice", "a.b.slice", "%n", "sys-%i.slice", "bad name.slice", "nosuffix", "", "foo.slice ", "deep-a-b.slice"],
        )
        .to_owned(),
        "config_parse_memory_limit" | "config_parse_tasks_max" => pick(
            rng,
            &["1G", "512M", "infinity", "0", "50%", "5.5%", "12.34%", "100%", "101%", "5\u{2030}", "5.5\u{2030}", "77\u{2031}", "1.5G", "4096", "1K 5", "x",
              "18446744073709551615", "16E", "1.5%%", "05%", "+5%", "-1", "100", "3T", ".5G", "1k", "1.000001M", "0.5%", "8388608B", "1.2.3%", " 5", "%"],
        )
        .to_owned(),
        "config_parse_rlimit" => pick(
            rng,
            &["1024", "1024:4096", "4096:1024", "infinity", "infinity:infinity", "5:infinity", "infinity:5", "1G", "1M:2M", "10s", "1min:1h", "5:", ":5",
              "1:2:3", "", "+5", "-5", "+20", "-21", "40", "41", "x", "0", "18446744073709551615", "18446744073709551614", "1.5K", "500ms", "1us",
              "2500ms", "5 6", "0x10", "1h:infinity"],
        )
        .to_owned(),
        "config_parse_protect_hostname" => pick(
            rng,
            &["yes", "no", "private", "private:host", "yes:host", "no:host", "private:", "private:bad_host", "private:%H", "private:-x", "bogus",
              "true", "0", "private:a.b", "private:a..b", "private:%z", ":host", "private:x-"],
        )
        .to_owned(),
        "config_parse_namespace_path_strv" => several(
            rng,
            &["/a", "-/b", "+/c", "-+/d", "+-/e", "rel", "/a/../b", "%t/x", "\"/q q\"", "/x//y/", "-", "+", "%z", "/", "/e.v", "/f.v/", "/g.v/h___i",
              "/g.v/h", "/j/k___.raw", "/.v", "/l.v/m.v", "/n.vx", "/___"],
        ),
        "config_parse_exec_directories" => several(
            rng,
            &["foo", "foo/bar", "foo:link", "foo:link:ro", "foo::ro", "foo:link:rw", "/abs", "private", "private/x", "a/../b", "%p", "foo:/abs", "bar baz",
              "\"q q\"", "foo:private", "a\\:b", ":x", "%z", "foo/bar/baz", "z", "a-b", "a/b", "./x", "x:y:z:w"],
        ),
        // BindPaths=/BindReadOnlyPaths=: "source[:dest[:options]]", with the
        // "-" ignore prefix, rbind/norbind, a missing or relative path, a
        // bad option, too many fields, specifiers, and an empty field.
        "config_parse_bind_paths" => several(
            rng,
            &["/src:/dst", "/src:/dst:norbind", "/src:/dst:rbind", "/only", "-/opt:/mnt", "-/opt", "/a/../b:/c//d/", "%t/x:/run/y",
              "/e:/f:", "/g:/h:bogus", "/i:/j:k:l", "/m::rbind", "rel:/n", "/o:rel", "-%t/p", "/q:/r:norbind", "/s", "\"/q q\":/t"],
        ),
        // TemporaryFileSystem=: "path[:options]", with options kept as given,
        // a missing or relative path, specifiers, and a trailing colon.
        "config_parse_temporary_filesystems" => several(
            rng,
            &["/run", "/run:size=10%", "/tmp:mode=0700,size=16M", "%t/x:ro", "/a/../b", "rel", "/c:", "/d:nr,size=1M", "/e:x:y", "%z/p"],
        ),
        // RootHash=: inline hex (long enough, too short, invalid), or an
        // absolute path (stored verbatim), with whitespace and specifiers.
        "config_parse_exec_root_hash" => pick(
            rng,
            &[
                "0123456789abcdef0123456789abcdef", "00112233445566778899aabbccddeeff00112233",
                "00112233445566778899aabbccddee", "abcdef", "zz112233445566778899aabbccddeeff",
                "/abs/path.roothash", "/run/%n.roothash", "relative", "", "0x1234",
                "  00112233445566778899aabbccddeeff  ", "ABCDEF0123456789ABCDEF0123456789",
            ],
        )
        .to_owned(),
        // RootHashSignature=: "base64:…", an absolute path, or neither.
        "config_parse_exec_root_hash_sig" => pick(
            rng,
            &["base64:SGVsbG8gd29ybGQh", "base64:QUJDRA==", "base64:", "base64:!!!", "/abs/sig.p7s", "/run/%n.p7s",
              "notbase64", "", "relative"],
        )
        .to_owned(),
        // RootImageOptions=: a space-separated list of "partition:options"
        // (or bare options for root), with an unknown partition, a too-long
        // group (which drops the whole setting), and an empty reset.
        "config_parse_root_image_options" => pick(
            rng,
            &["ro", "root:ro", "root:ro usr:noexec,nodev", "home:x srv:y", "boguspart:ro", "root:ro:extra", "a:b:c:d",
              "", "root:", ":opts", "usr:nodev home:ro var:%t", "tmp:ro root:rw"],
        )
        .to_owned(),
        // MountImages=: "[-]source:dest[:partition:options…]" tuples, with a
        // missing destination, /dev (allowed) and /proc (refused) sources,
        // an unknown partition, and an empty reset.
        "config_parse_mount_images" => pick(
            rng,
            &["/a.img:/dest", "/a.img:/dest:root:ro", "/a.img:/dest:root:ro:usr:noexec", "-/b.img:/dest2",
              "/a.img", "/dev/x:/dest", "/proc/x:/dest", "/a.img:/dest:badpart:ro", "", "/a.img:/d /b.img:/e:root:ro",
              "relative:/dest", "/a.img:relative", "/c.img:/dest:onlyopts", "%t/x.img:/mnt"],
        )
        .to_owned(),
        // ExtensionImages=: like MountImages= but with no destination and no
        // /dev exception.
        "config_parse_extension_images" => pick(
            rng,
            &["/e.img", "/e.img:root:ro", "-/e2.img", "/dev/x", "/proc/x", "/e.img:badpart:ro", "",
              "/e.img /f.img:root:nosuid", "relative", "/g.img:onlyopts", "%t/e.img"],
        )
        .to_owned(),
        // RootImagePolicy=/MountImagePolicy=/ExtensionImagePolicy=: a policy
        // string. Mostly valid round-trips, with the symbolic forms, an
        // unknown designator/flag (skipped), and now and then an input that
        // fails the whole unit (a duplicate rule or a missing '=').
        "config_parse_image_policy" => {
            if rng.below(12) == 0 {
                pick(rng, &["root=verity:root=signed", "root", "root=verity:usr", "a=b:a=c"]).to_owned()
            } else {
                pick(
                    rng,
                    &["-", "*", "~", "root=verity+signed", "root=verity+signed:usr=verity", "root=open", "root=ignore",
                      "swap=encrypted", "home=encrypted:=unused+absent", "=verity", "root=read-only-on+growfs-off+verity",
                      "usr-verity=verity", "root=verity:usr=signed", "rootx=verity", "root=bogusflag+verity", "",
                      "root=encrypted+squashfs:usr=verity+signed", "tmp=absent:var=unprotected", "=open", "root=unused+absent"],
                )
                .to_owned()
            }
        }
        // IPAddressAllow=/IPAddressDeny=: a whitespace-separated list of IPv4
        // and IPv6 prefixes (with and without a /len), the named shortcuts
        // (any/localhost/link-local/multicast), addresses that mask to the
        // same subnet (deduplicated), an out-of-range prefix length, a bad
        // address (skipped with a warning), and an empty reset.
        "config_parse_in_addr_prefixes" => {
            if rng.below(8) == 0 {
                return pick(rng, &["any", "", "localhost", "any localhost", "bogus", "1.2.3.4/33", "::/129"]).to_owned();
            }
            let n = 1 + rng.below(4);
            (0..n)
                .map(|_| {
                    pick(
                        rng,
                        &["10.0.0.0/8", "192.168.1.0/24", "192.168.1.5/24", "172.16.0.0/12", "1.2.3.4", "0.0.0.0/0",
                          "::1", "::1/128", "fe80::/64", "2001:db8::/32", "2001:db8:abcd::1/48", "::/0", "ff00::/8",
                          "any", "localhost", "link-local", "multicast", "10.0.0.0/8", "bogus", "1.2.3.4/33", "300.0.0.1",
                          "::ffff:1.2.3.4/120"],
                    )
                })
                .collect::<Vec<_>>()
                .join(" ")
        }
        // SocketBindAllow=/SocketBindDeny=: one "[family:][proto:]ports" item.
        // A bare port, a range, "any", ipv4/ipv6 and tcp/udp prefixes, port 0,
        // out-of-range and reversed ranges, repeated families/protocols
        // (refused), and an empty reset.
        "config_parse_cgroup_socket_bind" => pick(
            rng,
            &["1234", "80", "0", "1-1024", "any", "ipv4", "ipv6", "tcp", "udp", "ipv4:tcp:22", "ipv6:udp:53",
              "tcp:80-90", "ipv4:any", "ipv6:tcp:any", "udp:1-65535", "65535", "65536", "100000", "90-80",
              "ipv4:ipv6:tcp:80", "tcp:udp:80", "", "ipv4:", ":80", "tcp:0"],
        )
        .to_owned(),
        // RestrictNetworkInterfaces=: a whitespace/comma-separated list of
        // interface names, allow or (with a leading `~`) deny, the same name
        // added then removed by the other list type, invalid names (skipped),
        // the empty reset, and an alternative-length (long) name.
        "config_parse_restrict_network_interfaces" => {
            if rng.below(8) == 0 {
                return pick(rng, &["", "~", "eth0", "~eth0", "lo,eth0", "all", "default"]).to_owned();
            }
            let n = 1 + rng.below(3);
            let l = (0..n)
                .map(|_| pick(rng, &["eth0", "eth1", "lo", "wlan0", "en0", "eth0", "bad name", "foo:bar", "1", "0", "a", "veryveryveryverylongname"]))
                .collect::<Vec<_>>()
                .join(if rng.below(2) == 0 { " " } else { "," });
            if rng.below(3) == 0 {
                format!("~{l}")
            } else {
                l
            }
        }
        // BindNetworkInterface=: a single interface name (with specifiers),
        // invalid names (ignored), and an empty reset.
        "config_parse_bind_network_interface" => {
            pick(rng, &["eth0", "eth1", "lo", "%n", "wlan0", "bad name", "foo:bar", "", "1", "all", "iface-%i"]).to_owned()
        }
        // DeviceAllow=: one "path [rwm]" entry. A device node, a block-/char-
        // subsystem pattern, a glob, the inaccessible prefix; the empty-perms
        // default (all), each rwm combination and order (normalized on show),
        // an invalid rights char and an embedded space (both refused), a
        // non-device and a relative path (refused), and specifiers.
        "config_parse_device_allow" => pick(
            rng,
            &["/dev/null rw", "/dev/null", "/dev/sda rwm", "/dev/tty w", "/dev/zero m", "/dev/full mr", "/dev/sd* rwm",
              "char-* rwm", "char-pts rw", "block-* r", "block-8:0 w", "char-1 wmr", "/run/systemd/inaccessible/chr r",
              "/etc/passwd rw", "rel rwm", "/dev/null xyz", "/dev/null rw m", "/dev/null rwmrwm", "%t/dev r", "/dev/../etc r",
              "/dev/null mrw", "/dev/kmsg rwm"],
        )
        .to_owned(),
        // IODeviceWeight=: "path weight", weight 1..=10000. A device path, the
        // range edges, out-of-range and non-numeric weights, a missing weight,
        // a relative path (refused), and specifiers.
        "config_parse_io_device_weight" => pick(
            rng,
            &["/dev/sda 100", "/dev/sda 1", "/dev/sda 10000", "/dev/sda 10001", "/dev/sda 0", "/dev/sda", "/dev/sda abc",
              "/dev/null 500", "rel 50", "%t/d 100", "/dev/sda 9999", "/dev/sda -1"],
        )
        .to_owned(),
        // IODeviceLatencyTargetSec=: "path <time>", parse_sec. A device path,
        // several time spans, infinity, zero, a bad time, a missing time, a
        // relative path (refused), and specifiers.
        "config_parse_io_device_latency" => pick(
            rng,
            &["/dev/sda 10ms", "/dev/sda 1s", "/dev/sda 100us", "/dev/sda 1.5s", "/dev/sda 0", "/dev/sda infinity",
              "/dev/sda bogus", "/dev/sda", "/dev/null 2min", "rel 1s", "%t/d 5ms", "/dev/sda 500ms"],
        )
        .to_owned(),
        // IOReadBandwidthMax=/IOWriteBandwidthMax=/IOReadIOPSMax=/IOWriteIOPSMax=:
        // "path <value>", size (base 1000) or infinity, positive. A device
        // path with suffixed and plain values, infinity, zero (refused), a
        // bad value, a missing value, a relative path (refused), and
        // specifiers. The same path recurs so one entry gathers several kinds.
        "config_parse_io_limit" => pick(
            rng,
            &["/dev/sda 1M", "/dev/sda 10M", "/dev/sda 5G", "/dev/sda 1000", "/dev/sda infinity", "/dev/sda 0", "/dev/sda",
              "/dev/sda bogus", "/dev/sda 1K", "/dev/null 2M", "rel 1M", "%t/d 1M", "/dev/sda 500"],
        )
        .to_owned(),
        // BPFProgram=: "attach:path". Each attach type, an unknown one, an
        // absolute and a relative path (refused), a missing colon or empty
        // path (refused), specifiers, and the empty reset.
        "config_parse_bpf_foreign_program" => pick(
            rng,
            &["egress:/sys/fs/bpf/a", "ingress:/sys/fs/bpf/b", "device:/sys/fs/bpf/c", "bind4:/run/x", "connect6:/run/y",
              "sock_ops:/sys/fs/bpf/d", "getsockopt:/sys/fs/bpf/e", "egress:%t/prog", "bogus:/sys/fs/bpf/f",
              "egress:relative", "egress:", "noColon", ":", "egress:/a:b", "", "setsockopt:/sys/fs/bpf/g"],
        )
        .to_owned(),
        // IPIngressFilterPath=/IPEgressFilterPath=: one absolute path (with
        // specifiers), a relative path (refused), the same path twice
        // (deduplicated), and the empty reset.
        "config_parse_ip_filter_bpf_progs" => pick(
            rng,
            &["/sys/fs/bpf/in", "/sys/fs/bpf/out", "/run/%n.bpf", "relative", "/a/../b", "", "/sys/fs/bpf/in",
              "/sys/fs/bpf/dup", "%t/f"],
        )
        .to_owned(),
        // IOUringFilter=: a list of io_uring operation names, optionally a
        // deny list (leading ~), with unknown names skipped, the empty reset,
        // and comma/space separators.
        "config_parse_io_uring_filter" => match rng.below(10) {
            0 => pick(rng, &["", "~", "nop", "~nop", "nope_op"]).to_owned(),
            _ => {
                let n = 1 + rng.below(4);
                let body = (0..n)
                    .map(|_| {
                        pick(
                            rng,
                            &["nop", "openat", "read", "write", "close", "accept", "connect", "statx", "nope_op", "openat2",
                              "socket", "epoll_ctl", "", "read,write", "futex_wait", "NOP", "uring_cmd128"],
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(if rng.below(2) == 0 { " " } else { "," });
                if rng.below(3) == 0 {
                    format!("~{body}")
                } else {
                    body
                }
            }
        },
        "config_parse_capability_set" => {
            let l = several(
                rng,
                &["CAP_SYS_ADMIN", "cap_net_admin", "CAP_CHOWN", "Cap_Mknod", "CAP_SYS_RAWIO", "CAP_SYSLOG", "CAP_SYS_TIME", "CAP_BOGUS", "0", "40", "41", "62",
                  "63", "-1", "\"CAP_KILL\"", "CAP_WAKE_ALARM", "CAP_SYS_MODULE", "CAP_CHECKPOINT_RESTORE", "0x5", "\"unbalanced", "trailing\\"],
            );
            if rng.below(4) == 0 { format!("~{l}") } else { l }
        }
        "config_parse_namespace_flags" => {
            if rng.below(4) == 0 {
                pick(rng, &["yes", "no", "true", "0", "~", "", "bogus", "~bogus", "user", "~user"]).to_owned()
            } else {
                let l = several(rng, &["cgroup", "ipc", "net", "mnt", "pid", "user", "uts", "time", "bogus", "NET"]);
                if rng.below(3) == 0 { format!("~{l}") } else { l }
            }
        }
        "config_parse_set_status" => several(
            rng,
            &["0", "1", "2", "255", "256", "-1", "SIGHUP", "HUP", "SIGKILL", "TERM", "CHDIR", "EXCEPTION", "NOTRUNNING", "bogus", "RTMIN+3", "SIGRTMAX", "65",
              "0x10", "010", "+7", "APPARMOR", "DATAERR", "CONFIG", "sighup", "\"q", "42", "SIGUSR1"],
        ),
        "config_parse_signal" => pick(rng, SIGNALS).to_owned(),
        "config_parse_unit_description" | "config_parse_unit_string_printf" | "config_parse_reboot_parameter" | "config_parse_warn_compat" => {
            pick(rng, TEXTS).to_owned()
        }
        "config_parse_documentation" => several(rng, URLS),
        "config_parse_unit_deps" | "config_parse_obsolete_unit_deps" | "config_parse_service_sockets" => several(rng, NAMES),
        "config_parse_unit_mounts_for" => several(rng, PATHS),
        // One path; path_simplify_and_warn() wants it absolute.
        "config_parse_path_spec" => pick(rng, PATHS).to_owned(),
        // A timer value: a calendar spec for OnCalendar=, else a time span.
        // The calendar set stays clear of weekday conflicts and time zones,
        // and mixes valid specs with a few the parser rejects.
        "config_parse_timer" if key == "OnCalendar" => pick(
            rng,
            &[
                "daily", "weekly", "monthly", "hourly", "minutely", "quarterly", "semiannually", "yearly",
                "*-*-* 04:00:00", "Mon..Fri 09:00", "*:0/15", "02:00", "*-*-01", "Sat *-*-1..7", "Mon,Wed 12-*-* 2,1:23",
                "*-*-* 00:00:00 UTC", "1..5", "bogus", "*-*-32", "25:00", "",
            ],
        )
        .to_owned(),
        "config_parse_timer" => pick(rng, SECS).to_owned(),
        // One Listen*= port. The value depends on the key: an address family
        // for Netlink, a file-system path for the FIFO/Special/MessageQueue/
        // USBFunction keys, and a socket address (AF_UNIX path or abstract,
        // AF_VSOCK, a bare port, an IP host:port, or garbage) for the three
        // socket keys. IPv6 forms are dropped where the host has no IPv6.
        "config_parse_socket_listen" if key == "ListenNetlink" => pick(
            rng,
            &["route 1361", "audit 1", "kobject-uevent 1", "kobject-uevent", "generic 0", "xfrm 2", "42 7", "bogus 1", "route", ""],
        )
        .to_owned(),
        "config_parse_socket_listen" if matches!(key, "ListenFIFO" | "ListenSpecial" | "ListenMessageQueue" | "ListenUSBFunction") => {
            pick(rng, &["/run/x", "/run/sub/y", "/var/run/z", "/dev/rfkill", "rel/ative", "/proc/foo", "/sys/kernel/x", ""]).to_owned()
        }
        "config_parse_socket_listen" => pick(
            rng,
            &[
                "/run/foo.sock", "/var/run/bar.sock", "@abstract", "@/org/kernel/x", "80", "3306", "1.2.3.4:1234",
                "0.0.0.0:53", "127.0.0.1:80", "[::1]:53", "[::]:111", "vsock:2:1234", "vsock::1234", "relative",
                "1.2.3.999:80", "foo#bar", "99999", "@%I", "",
            ],
        )
        .to_owned(),
        // Symlinks=: a list of absolute paths, with relative ones that warn
        // and stop the line, and an empty reset.
        "config_parse_unit_path_strv_printf" => {
            pick(rng, &["/run/link", "/a /b", "/sym1 /sym2 /sym3", "rel1 rel2", "/ok rel", "/x", ""]).to_owned()
        }
        // FileDescriptorName=: a valid fd name, some the validator drops (a
        // colon, a bad specifier) and the empty reset.
        "config_parse_fdname" => pick(rng, &["name", "my-fd", "sock_1", "with space", "conn:bad", "%n", "%z", ""]).to_owned(),
        // Service=: a service name, with a few config_parse_socket_service
        // warns about (a non-service suffix, a template, an invalid name).
        "config_parse_socket_service" => {
            pick(rng, &["custom.service", "x.service", "%n", "foo.timer", "bad name.service", "notservice", "foo@.service"]).to_owned()
        }
        // SocketProtocol=: the four names parse_socket_protocol() keeps (any
        // case, and by number), with protocols it rejects, a number with no
        // protocol, and garbage.
        "config_parse_socket_protocol" => pick(
            rng,
            &["sctp", "udplite", "mptcp", "mptcp-auto", "SCTP", "MPTCP", "tcp", "udp", "132", "136", "262", "6", "0x84", "999", "bogus", ""],
        )
        .to_owned(),
        // BindIPv6Only=: a boolean, the three enum words, and values that warn.
        "config_parse_socket_bind" => {
            pick(rng, &["yes", "no", "both", "ipv6-only", "default", "true", "0", "bogus", "", "IPV6-ONLY"]).to_owned()
        }
        // BindToDevice=: an interface name, the "*" reset, an empty reset and
        // names ifname_valid() rejects (a space, too long, numeric, bad char).
        "config_parse_socket_bindtodevice" => pick(
            rng,
            &["eth0", "lo", "wlan0", "br0", "*", "", "eth 0", "0", "-5", "my%dev", "net:0", ".", "..", "all", "default",
              "0x5", "toolonginterfacename", "%n"],
        )
        .to_owned(),
        // IPTOS=: the four names, numbers in and out of range, the empty
        // default, and garbage.
        "config_parse_ip_tos" => {
            pick(rng, &["low-delay", "throughput", "reliability", "low-cost", "0", "5", "16", "255", "256", "-1", "0x10", "bogus", ""]).to_owned()
        }
        // Timestamping=: the enum words, their aliases, booleans and garbage.
        "config_parse_socket_timestamping" => {
            pick(rng, &["off", "us", "ns", "nsec", "usec", "\u{b5}s", "\u{3bc}s", "yes", "no", "on", "1", "0", "bogus", ""]).to_owned()
        }
        // DeferTrigger=: the table words and a boolean, with garbage.
        "config_parse_socket_defer_trigger" => {
            pick(rng, &["no", "yes", "patient", "true", "false", "1", "0", "bogus", ""]).to_owned()
        }
        // XAttr*=: a user. name=value pair, both halves specifier-expanded,
        // with a missing "=", a name not under user., an empty reset and a
        // value that itself holds "=".
        "config_parse_xattr" => pick(
            rng,
            &["user.foo=bar", "user.a=b", "user.x=", "user.%p=v", "user.a=%n", "bad=x", "user.no", "nodot", "=val",
              "user.multi=a=b", "%z=x", ""],
        )
        .to_owned(),
        // Priority=/IPTTL=/Mark= (config_parse_int): signed numbers including
        // the int boundaries, hex and octal, with garbage.
        "config_parse_int" => pick(
            rng,
            &["0", "-1", "1", "6", "64", "255", "2147483647", "-2147483648", "2147483648", "-2147483649", "0x10", "010",
              "+5", " 7", "1.5", "bogus", ""],
        )
        .to_owned(),
        // MessageQueueMaxMessages= (config_parse_long): signed 64-bit numbers
        // including the boundaries, hex and garbage.
        "config_parse_long" => pick(
            rng,
            &["0", "10", "-5", "9223372036854775807", "-9223372036854775808", "9223372036854775808", "0x64", "bogus", ""],
        )
        .to_owned(),
        // ReceiveBuffer=/SendBuffer=/PipeSize= (config_parse_iec_size): a byte
        // count with IEC suffixes, zero, and values parse_size() rejects.
        "config_parse_iec_size" => {
            pick(rng, &["0", "1024", "1K", "2M", "4096", "1G", "64k", "16E", "17E", "-1", "bogus", ""]).to_owned()
        }
        // MessageQueueMessageSize= (config_parse_iec_size_long): the same,
        // capped at LONG_MAX, so a very large value is rejected.
        "config_parse_iec_size_long" => {
            pick(rng, &["0", "1024", "1K", "2M", "-3", "8E", "9E", "bogus", "", "8192"]).to_owned()
        }
        // TCPCongestion= (config_parse_string): a string kept as written, the
        // empty reset, and a value with a space.
        "config_parse_string" => pick(rng, &["bbr", "cubic", "reno", "dctcp", "has space", "", "verylongname"]).to_owned(),
        // Tags= of [Unit]: words that are valid object tags (bare or an
        // assignment), with a few the validator rejects.
        "config_parse_tags" => several(
            rng,
            &["prod", "role=db", "tier=1", "a.b", "env=prod", "team-x", "bad-", "=v", ".hidden", "ok%n"],
        ),
        // SmackProcessLabel=: a free string, sometimes with the "-" ignore
        // prefix; the specifiers all resolve.
        "config_parse_exec_smack_process_label" => {
            pick(rng, &["foo.bar", "-foo.bar", "label_1", "-ignored", "svc_%p", "%n", "system_r"]).to_owned()
        }
        // LogExtraFields=: whole assignments of space-separated FIELD=value
        // words, valid journal fields mixed with ones that are dropped (no
        // "=", lowercase, leading "_" or digit).
        "config_parse_log_extra_fields" => pick(
            rng,
            &["FOO=bar", "A1=x", "MY_FIELD=value", "FOO=bar BAZ=qux", "P=1 Q=2 R=3", "NOEQ", "lower=x", "_PRIV=y", "9X=z", "OK=1 bad=2"],
        )
        .to_owned(),
        // LUOSession=: fd-name-safe words, sometimes a duplicate or an
        // invalid one that is dropped.
        "config_parse_luo_sessions" => pick(
            rng,
            &["alpha", "alpha beta", "zeta alpha mid", "dup dup", "bad*name", "a:b", "one two three"],
        )
        .to_owned(),
        // OpenFile=: an absolute path, optionally with an fd name and flags,
        // with a few that open_file_parse() rejects.
        "config_parse_open_file" => pick(
            rng,
            &[
                "/etc/hosts", "/etc/hosts:myname", "/run/x:sk:append", "/a/b:name:read-only,graceful", "/c/d::truncate",
                "rel/path", "/a:b:truncate,append", "/a:b:c:d", "/a:b:bogusflag", "/p:q:read-only",
            ],
        )
        .to_owned(),
        // TimerSlackNSec=: a nanosecond span (config_parse_nsec), with
        // garbage and infinity among them.
        "config_parse_nsec" => pick(rng, &["0", "1", "5", "100ms", "1s", "50us", "2min", "1000000", "garbage", "infinity"]).to_owned(),
        // The unit a .path triggers: mostly a concrete name, with a few that
        // name no valid type, or the unit itself (via %n).
        "config_parse_trigger_unit" => pick(
            rng,
            &["a.service", "b.target", "other.service", "x.service", "c.socket", "d.timer", "e.path", "%n", "%p.service", "bad name", "nosuffix", "foo.bogus"],
        )
        .to_owned(),
        "config_parse_unit_condition_path" | "config_parse_unit_condition_string" => pick(rng, CONDITIONS).to_owned(),
        "config_parse_unit_path_printf" | "config_parse_pid_file" | "config_parse_working_directory" | "config_parse_unit_env_file" => {
            pick(rng, PATHS).to_owned()
        }
        "config_parse_exec" => pick(rng, EXECS).to_owned(),
        // Swap.What= / Mount.What= (config_parse_mount_node): a device node,
        // a file, a /sys path, a LABEL=/UUID=/PARTUUID=/PARTLABEL= spec (with
        // quotes and bytes encode_devnode_name() must escape), a path to
        // simplify, a specifier, and the odd non-path.
        "config_parse_mount_node" => pick(
            rng,
            &[
                "/dev/sda1", "/dev/sdb2", "/dev/disk/by-id/wwn-0x5", "/dev/mapper/vg-lv", "/swapfile", "/var/swap",
                "/sys/block/sda", "/sys/devices/x", "/dev/", "/dev", "/dev//sdx1", "/dev/./sda", "/dev/../sda", "relative/path",
                "", "LABEL=myswap", "UUID=1234-5678-90ab", "PARTUUID=abcd-ef01", "PARTLABEL=my-label", "LABEL=has space",
                "UUID=\"quoted\"", "LABEL='single'", "LABEL=caf\u{e9}", "LABEL=a/b", "LABEL=a\\b", "LABEL=x\"y", "UUID=", "LABEL=",
                "/dev/sd\\x2dx", "%t/swap", "/dev/%%", "/run/swap", "/dev/zram0", "LABEL=", "PARTLABEL=p/q",
            ],
        )
        .to_owned(),
        // Swap.Priority= (config_parse_swap_priority): -1..=32767.
        "config_parse_swap_priority" => pick(
            rng,
            &["0", "1", "10", "-1", "-2", "-100", "32767", "32768", "100", "x", "", "+5", "0x10", " 3", "1.5", "99999999999", "-0", "010"],
        )
        .to_owned(),
        "config_parse_environ" => several(rng, ENVS),
        "config_parse_unit_cpu_set" | "config_parse_exec_cpu_affinity" | "config_parse_numa_mask" => {
            // The words that are not a set, and a node this host has.
            match (parser, rng.below(6)) {
                ("config_parse_exec_cpu_affinity", 0) => return "numa".to_owned(),
                ("config_parse_numa_mask", 0) => return "all".to_owned(),
                ("config_parse_numa_mask", 1 | 2) => return "0".to_owned(),
                _ => {}
            }
            let n = 1 + rng.below(4);
            let words: Vec<&str> = (0..n)
                .map(|_| {
                    pick(
                        rng,
                        &["0", "1", "0-3", "2-1", "5,7", "8191", "8192", "0-8192", "8190-8191", "63", "64", "127-128", "x", "-", "2-", "-2", "1-2-3",
                          "0x10", "010", "+3", "\"5\"", "'6 7'", "\"open", "%i", "%z", "1.5", "4294967295", "4294967296", "\\\\9", "3\\",
                          "numa", "all", "0,,1", ",", "1-1", "a-b", "65-70", "1000-1100", "9-9", "0-0", "3", "4-6", "", "-0", "1--2", "0b11",
                          "0o17", "7 -8", "caf\u{e9}"],
                    )
                })
                .collect();
            words.join(if rng.below(4) == 0 { "," } else { " " })
        }
        "config_parse_pass_environ" | "config_parse_unset_environ" => several(
            rng,
            &["A", "B", "A=b", "B=", "\"C D\"", "'E'", "1A", "a-b", "A", "%p", "%n", "%i_x", "%z", "\"open", "A\\x41", "A\\x41=1", "=x", "X=%t",
              "_", "A=caf\u{e9}", "N\u{e9}", "A_B", "B=c d", "\"B=c d\"", "Z\\", "\\A"],
        ),
        "config_parse_colon_separated_paths" => {
            let n = 1 + rng.below(4);
            (0..n)
                .map(|_| {
                    pick(
                        rng,
                        &["/a", "/usr/bin", "/b/../c", "rel", "", "/d/", "/e//f", "/%p", "%t/bin", "%z", "/g\\:h", "/i j", "\"/q\"", "/", "/a",
                          "/k/.", "%%", "/caf\u{e9}", "/l\\", "/m n ", "~", "-/x"],
                    )
                })
                .collect::<Vec<_>>()
                .join(":")
        }
        "config_parse_log_namespace" => pick(
            rng,
            &["foo", "a", "%p", "%i", "%n", "a/b", "a*", "a?", "a@b:c", "a b", "\"a\"", "a\\b", ".", "..", "a.b", "-x", "_y", "@", "caf\u{e9}",
              "x123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789",
              "y12345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901",
              "z123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012",
              "%z", "a,b", "a'b", "a[b"],
        )
        .to_owned(),
        "config_parse_personality" => pick(
            rng,
            &["x86-64", "x86", "arm64", "arm", "ppc64-le", "s390x", "riscv64", "X86-64", "x86_64", "native", "i386", "x86 ", "0", "yes", "\"x86\"",
              "x86-64 x86", "%a"],
        )
        .to_owned(),
        "config_parse_service_refresh_on_reload" => pick(
            rng,
            &["yes", "no", "true", "0", "extensions", "credentials", "extensions credentials", "credentials extensions", "~extensions",
              "~credentials", "~extensions credentials", "~", "~yes", "bogus", "extensions bogus", "\"extensions\"", "credentials\\", "~ credentials",
              "EXTENSIONS", "on", "credentials  extensions", "~~credentials", "extensions,credentials"],
        )
        .to_owned(),
        "config_parse_user_group_compat" => pick(rng, USERS).to_owned(),
        "config_parse_user_group_strv_compat" => several(rng, USERS),
        "config_parse_bus_name" => {
            pick(rng, &["org.example.Name", "a.b", "nodot", ":1.5", "org.%p.X", "a..b", "1a.b", "org.example.a-b", "", "a.b.", "%z.x", "org.x._y"]).to_owned()
        }
        "config_parse_exec_input" => pick(rng, STDIO_IN).to_owned(),
        // SetCredential=/SetCredentialEncrypted=: "id:value". For the plain
        // key the value is C-unescaped (NUL accepted); for the encrypted key
        // it is Base64. Mixes valid ids and payloads with invalid ids
        // (slash, dot, empty), a missing colon, and bad escapes/Base64.
        "config_parse_set_credential" if key == "SetCredentialEncrypted" => pick(
            rng,
            &["foo:aGVsbG8=", "my.cred:YWJj", "n%p:YWI=", "e:AAAA", "f:YQ==", "a/b:aGVsbG8=", ".:YWI=", ":YWJj", "noeq", "bad:!!!", "x:YQ=", ""],
        )
        .to_owned(),
        "config_parse_set_credential" => pick(
            rng,
            &["foo:bar", "my.cred:se\\x20cret", "n%p:%%done", "nul:a\\000b", "t:line\\n", "a/b:x", ".:y", ":val", "noeq", "bad:tr\\q", "e:end\\", ""],
        )
        .to_owned(),
        // StandardInputText=: C-unescaped then specifier-expanded, with a
        // trailing newline. Mixes plain text, escapes and specifiers with a
        // bad escape that is dropped.
        "config_parse_exec_input_text" => {
            pick(rng, &["hello", "a\\tb", "%p-%n", "line\\none", "with\\x41", "bad\\q", "quote\\\"", "%%pct", "space it", ""]).to_owned()
        }
        // StandardInputData=: Base64, appended. Mixes valid tokens (various
        // padding) with invalid Base64 that is dropped.
        "config_parse_exec_input_data" => {
            pick(rng, &["aGVsbG8=", "YWJj", "YWI=", "YQ==", "AAAA", "QQpCQwo=", "!!!", "YQ=", "====", ""]).to_owned()
        }
        "config_parse_exec_output" => pick(rng, STDIO_OUT).to_owned(),
        "config_parse_emergency_action" => enumeration(
            rng,
            &["none", "reboot", "reboot-force", "reboot-immediate", "poweroff", "poweroff-force", "poweroff-immediate", "exit", "exit-force",
              "soft-reboot", "soft-reboot-force", "kexec", "kexec-force", "halt", "halt-force", "halt-immediate"],
        ),
        "config_parse_kill_mode" => enumeration(rng, &["control-group", "process", "mixed", "none"]),
        "config_parse_exec_io_class" => enumeration(rng, &["none", "realtime", "best-effort", "idle", "0", "1", "2", "3", "4", "8"]),
        "NULL" if key == "DefaultInstance" => pick(rng, TEXTS).to_owned(),
        "NULL" => several(rng, NAMES),
        _ => {
            let all: Vec<String> = match parser {
                "config_parse_service_type" => words(&["simple", "forking", "oneshot", "dbus", "notify", "notify-reload", "idle", "exec"]),
                "config_parse_service_exit_type" => words(&["main", "cgroup"]),
                "config_parse_service_restart" => {
                    words(&["no", "on-success", "on-failure", "on-abnormal", "on-watchdog", "on-abort", "always"])
                }
                "config_parse_service_restart_mode" => words(&["normal", "direct", "debug"]),
                "config_parse_service_timeout_failure_mode" => words(&["terminate", "abort", "kill"]),
                "config_parse_notify_access" => words(&["none", "main", "exec", "all"]),
                "config_parse_collect_mode" => words(&["inactive", "inactive-or-failed"]),
                "config_parse_job_mode" => words(&[
                    "fail", "lenient", "replace", "replace-irreversibly", "isolate", "flush", "ignore-dependencies", "ignore-requirements",
                    "triggering", "restart-dependencies",
                ]),
                "config_parse_protect_system" => words(&["no", "yes", "full", "strict"]),
                "config_parse_protect_home" => words(&["no", "yes", "read-only", "tmpfs"]),
                "config_parse_private_tmp" => words(&["no", "connected", "disconnected", "yes"]),
                "config_parse_private_users" => words(&["no", "self", "identity", "full", "managed"]),
                "config_parse_protect_control_groups" => words(&["no", "yes", "private", "strict"]),
                "config_parse_protect_proc" => words(&["default", "noaccess", "invisible", "ptraceable"]),
                "config_parse_proc_subset" => words(&["all", "pid"]),
                "config_parse_exec_keyring_mode" => words(&["inherit", "private", "shared"]),
                "config_parse_exec_preserve_mode" => words(&["no", "yes", "restart", "on-success"]),
                "config_parse_exec_utmp_mode" => words(&["init", "login", "user"]),
                "config_parse_oom_policy" => words(&["continue", "stop", "kill"]),
                "config_parse_device_policy" => words(&["auto", "closed", "strict"]),
                "config_parse_pressure_watch" => words(&["no", "yes", "auto", "skip"]),
                "config_parse_managed_oom_preference" => words(&["none", "avoid", "omit"]),
                "config_parse_exec_memory_thp" => words(&["inherit", "disable", "madvise", "system"]),
                "config_parse_cpuset_partition" => words(&["member", "root", "isolated"]),
                "config_parse_numa_policy" => {
                    words(&["default", "preferred", "bind", "interleave", "local", "preferred-many", "weighted-interleave", "0", "2"])
                }
                _ => words(&["yes", "no"]),
            };
            let all: Vec<&str> = all.iter().map(String::as_str).collect();
            enumeration(rng, &all)
        }
    }
}

/// What a build of systemd has to have (`systemctl --version`) to read a
/// setting that it can leave out.
fn feature_of(key: &str) -> &'static str {
    match key {
        "SELinuxContext" | "SELinuxContextFromNet" => "+SELINUX",
        "AppArmorProfile" => "+APPARMOR",
        "SmackProcessLabel" | "SmackLabel" | "SmackLabelIPIn" | "SmackLabelIPOut" => "+SMACK",
        "PAMName" => "+PAM",
        _ => "+SECCOMP",
    }
}

/// Whether to leave `item` out of the generated units. The table of
/// settings is that of a build without SELinux and AppArmor, whose settings
/// it marks `DISABLED_CONFIGURATION`: they are warned about and ignored.
/// An oracle that has the feature reads the setting for real, and only then
/// the two cannot be compared.
fn oracle_reads_disabled(item: &sd_unit_file::settings_table::Item) -> bool {
    static VERSION: OnceLock<String> = OnceLock::new();
    static REPORTED: Mutex<BTreeSet<&'static str>> = Mutex::new(BTreeSet::new());
    if item.ltype != "DISABLED_CONFIGURATION" {
        return false;
    }
    let version = VERSION.get_or_init(|| {
        let analyze = tools().expect("units are generated for an oracle").analyze;
        let out = Command::new(&analyze).arg("--version").output().unwrap();
        assert!(out.status.success(), "{} --version failed", analyze.to_string_lossy());
        lossy(&out.stdout)
    });
    let feature = feature_of(item.key);
    let skipped = version.split_whitespace().any(|w| w == feature);
    if skipped && REPORTED.lock().unwrap().insert(item.key) {
        eprintln!("not generated: {}=, which the table has as left out and the oracle ({feature}) reads", item.key);
    }
    skipped
}

/// The covered settings of a section.
fn covered_items(section: &str) -> Vec<&'static sd_unit_file::settings_table::Item> {
    sd_unit_file::settings_table::ITEMS
        .iter()
        .filter(|i| i.section == section && covers(i.section, i.key) == Some(true))
        .filter(|i| !oracle_reads_disabled(i))
        .collect()
}

/// Settings that act on each other, which chance seldom puts into one
/// unit: (section, lines).
const COMBINATIONS: &[(&str, &str)] = &[
    ("Service", "ExtensionDirectories=/e.v\n"),
    ("Service", "ExtensionDirectories=/e.v\nRefreshOnReload=credentials\nRefreshOnReload=\n"),
    ("Service", "ExtensionDirectories=/g.v/h___i\nExecStart=\n"),
    ("Service", "ExtensionDirectories=/g.v/h___i /x\nRefreshOnReload=~credentials\n"),
    ("Service", "RefreshOnReload=yes\nRefreshOnReload=\nRefreshOnReload=~extensions\n"),
    ("Service", "RefreshOnReload=credentials\nRefreshOnReload=~credentials\nRefreshOnReload=extensions\n"),
    ("Service", "RefreshOnReload=credentials\nRefreshOnReload=extensions\n"),
    ("Service", "RefreshOnReload=no\nRefreshOnReload=credentials\nRefreshOnReload=~extensions\n"),
    ("Service", "LogNamespace=ns\nBindLogSockets=no\nPrivateMounts=no\n"),
    ("Service", "LogNamespace=ns\nLogNamespace=\n"),
    ("Service", "PassEnvironment=A B\nPassEnvironment=B C A\nUnsetEnvironment=A A=1\nUnsetEnvironment=A=1 A\n"),
    ("Service", "ExecSearchPath=/a:/b\nExecSearchPath=/b:rel:/c\nExecSearchPath=/a\n"),
    ("Service", "Personality=x86\nPersonality=bogus\n"),
    ("Service", "Personality=x86-64\nPersonality=\n"),
    ("Service", "CPUAffinity=0-1\nCPUAffinity=70\nCPUAffinity=numa\nNUMAMask=0\n"),
    ("Service", "CPUAffinity=numa\nCPUAffinity=bogus\nNUMAMask=all\n"),
    ("Service", "CPUAffinity=numa\nCPUAffinity=\"open\nNUMAMask=0\n"),
    ("Service", "CPUAffinity=numa\nCPUAffinity=%z\nNUMAMask=0\nNUMAPolicy=bind\n"),
    ("Service", "CPUAffinity=numa\nCPUAffinity=\n"),
    ("Service", "CPUAffinity=3\nCPUAffinity=numa\n"),
    ("Service", "CPUAffinity=3\nCPUAffinity=numa\nCPUAffinity=5\n"),
    ("Service", "CPUAffinity=numa\nNUMAMask=0 5\n"),
    ("Service", "CPUAffinity=numa\nNUMAMask=5\nCPUAffinity=1\n"),
    ("Service", "NUMAMask=0\nNUMAPolicy=\n"),
    ("Service", "NUMAMask=0\nNUMAMask=\n"),
    ("Service", "NUMAMask=all\nNUMAMask=5\n"),
    ("Service", "NUMAMask=5\nNUMAMask=all\n"),
    ("Service", "AllowedCPUs=1\nAllowedCPUs=\nAllowedCPUs=3 100\nStartupAllowedCPUs=1 3-4 9\nStartupAllowedMemoryNodes=0 70\nAllowedMemoryNodes=2,3,,4\n"),
    ("Service", "StartupAllowedCPUs=70\nStartupAllowedCPUs=\nStartupAllowedCPUs=1\nStartupAllowedMemoryNodes=70\nStartupAllowedMemoryNodes=1\n"),
    ("Service", "StartupAllowedCPUs=1\nStartupAllowedCPUs=bogus\nStartupAllowedMemoryNodes=bogus\nAllowedCPUs=2-1 8192\n"),
    ("Service", "CPUSchedulingPriority=50\nCPUSchedulingPolicy=\n"),
    ("Service", "CPUSchedulingPriority=50\nCPUSchedulingPolicy=batch\n"),
    ("Service", "CPUSchedulingPolicy=fifo\nCPUSchedulingPriority=0\n"),
    ("Service", "CPUSchedulingPriority=99\nCPUSchedulingPolicy=rr\nCPUSchedulingPolicy=4\n"),
    ("Service", "CoredumpFilter=0x100000000\nCoredumpFilter=all\n"),
    ("Service", "CoredumpFilter=0x100000000 all\n"),
    ("Service", "CoredumpFilter=all 0x100000000\n"),
    ("Service", "CPUQuota=50%\nCPUQuota=\n"),
    ("Service", "SecureBits=noroot\nSecureBits=keep-caps\n"),
    ("Service", "SecureBits=noroot\nSecureBits=\n"),
    ("Service", "SecureBits=noroot keep-caps \"open\nSyslogLevel=err\n"),
    // Without the directory itself: with it, and a quota, systemctl show fails.
    ("Service", "StateDirectoryQuota=5%\nStateDirectoryQuota=18446744073709551615\nLogsDirectoryQuota=16777216T\n"),
    ("Service", "CacheDirectoryQuota=18446744073709551615\nLogsDirectoryQuota=18446744073709551614\n"),
    ("Service", "MountFlags=slave\nWorkingDirectory=/proc/x\n"),
    ("Service", "MountFlags=private\nWorkingDirectory=/sys\n"),
    ("Service", "MountFlags=shared\nWorkingDirectory=/dev/x\n"),
    ("Service", "RootDirectory=/run/x\nWorkingDirectory=/dev/x\n"),
    ("Service", "WorkingDirectory=/dev/x\nMountAPIVFS=yes\n"),
    ("Service", "WorkingDirectory=/dev/x\nMountAPIVFS=yes\nBindLogSockets=no\n"),
    ("Service", "WorkingDirectory=/dev/x\nBindLogSockets=yes\n"),
    ("Service", "WorkingDirectory=/dev/x\nBindLogSockets=no\nLogsDirectory=foo:link:ro\n"),
    ("Service", "WorkingDirectory=/dev/x\nBindLogSockets=no\nStateDirectory=a::ro\nStateDirectory=\n"),
    ("Service", "WorkingDirectory=/dev/x\nBindLogSockets=no\nCacheDirectory=a\nCacheDirectory=a::ro b\n"),
    ("Service", "RootDirectory=/run/x\nWorkingDirectory=/proc\nMountAPIVFS=no\nPrivateDevices=yes\nBindLogSockets=no\n"),
    ("Service", "RootDirectory=/run/x\nWorkingDirectory=/proc\nMountAPIVFS=no\nBindLogSockets=\n"),
    ("Service", "RootDirectory=/run/x\nWorkingDirectory=/proc\nMountAPIVFS=no\n"),
    ("Service", "RootDirectory=/run/x\nWorkingDirectory=/sys/x\nMountAPIVFS=no\nMountAPIVFS=\n"),
    ("Service", "RootDirectory=/run/x\nWorkingDirectory=/proc\nMountAPIVFS=no\nStateDirectory=x\n"),
    ("Service", "LogsDirectoryMode=0700\nLogsDirectory=\n"),
    ("Service", "StateDirectory=\nStateDirectoryMode=0700\n"),
    ("Service", "CacheDirectory=x\nCacheDirectoryMode=0700\nCacheDirectory=\n"),
    ("Service", "SyslogFacility=local3\nSyslogLevel=err\nSyslogFacility=mail\n"),
    ("Service", "LogLevelMax=debug\nLogLevelMax=emerg\n"),
    ("Service", "ManagedOOMMemoryPressure=kill\nManagedOOMMemoryPressure=bogus\nManagedOOMSwap=auto\n"),
    ("Service", "ManagedOOMMemoryPressure=kill\nManagedOOMMemoryPressure=\nOOMRules=a\nOOMRules=\n"),
    ("Service", "OOMRules=a b\nOOMRules=b c a/b c\nOOMRules=d \"open\n"),
    ("Slice", "ManagedOOMSwap=kill\nManagedOOMSwap=auto\nManagedOOMMemoryPressure=Kill\n"),
    ("Slice", "ManagedOOMSwap=kill\nMemoryMax=1G\n"),
    ("Slice", "ConcurrencySoftMax=3\nConcurrencySoftMax=infinity\nConcurrencyHardMax=4294967295\nActivatingConcurrencyMax=0\n"),
    ("Slice", "ConcurrencySoftMax=3\nConcurrencySoftMax=x\nConcurrencyHardMax=7\nConcurrencyHardMax=\n"),
    ("Slice", "Delegate=yes\nDelegateSubgroup=x\nDelegate=cpu bogus\n"),
    ("Slice", "MemoryMax=1G\nMemoryMax=\nTasksMax=10\nCPUWeight=50\nAllowedCPUs=0-1\nStartupAllowedCPUs=2\n"),
    ("Slice", "TasksMax=infinity\nMemoryHigh=50%\nIOWeight=10\nCPUQuota=20%\nManagedOOMPreference=avoid\n"),
    ("Slice", "TasksMax=5\nTasksMax=\nDevicePolicy=closed\nMemoryAccounting=no\nIPAccounting=yes\n"),
    ("Unit", "OnSuccess=a.service b.service\nOnSuccessJobMode=isolate\n"),
    ("Unit", "OnSuccess=a.service a.service\nOnSuccessJobMode=isolate\n"),
    ("Unit", "OnFailure=a.service\nOnFailure=b.service\nOnFailureJobMode=isolate\n"),
    ("Unit", "OnFailure=a.service b.service\nOnFailureJobMode=isolate\nOnFailure=\n"),
    ("Unit", "OnFailure=a.service b.service\nOnSuccessJobMode=isolate\n"),
];

/// Assignments for one section. Now and then a setting is assigned again,
/// since many of them add to, reset or depend on what they held before.
fn gen_section(rng: &mut Rng, section: &str, n: usize, out: &mut String) {
    let items = covered_items(section);
    writeln!(out, "[{section}]").unwrap();
    let mut used: Vec<&'static sd_unit_file::settings_table::Item> = Vec::new();
    if rng.below(12) == 0 {
        let fitting: Vec<&str> = COMBINATIONS.iter().filter(|(sec, _)| *sec == section).map(|(_, lines)| *lines).collect();
        if !fitting.is_empty() {
            out.push_str(fitting[rng.below(fitting.len())]);
        }
    }
    for _ in 0..n {
        match rng.below(40) {
            0 => out.push_str("Bogus=1\n"),
            1 => out.push_str("X-Private=1\n"),
            2 => out.push_str("not an assignment\n"),
            3 => out.push_str("# comment\n\n"),
            _ => {
                let again = !used.is_empty() && rng.below(5) == 0;
                let item = if again { used[rng.below(used.len())] } else { items[rng.below(items.len())] };
                used.push(item);
                // Assigned again, it is often to reset it.
                let value = if again && rng.below(3) == 0 { String::new() } else { gen_value(rng, item.parser, item.key) };
                // Now and then over two lines.
                match value.find(' ') {
                    Some(at) if rng.below(12) == 0 => {
                        writeln!(out, "{}={}\\\n{}", item.key, &value[..at], &value[at..]).unwrap();
                    }
                    _ => writeln!(out, "{}={value}", item.key).unwrap(),
                }
            }
        }
    }
}

fn gen_file(rng: &mut Rng, name: &str, dropin: bool) -> String {
    let mut out = String::new();
    let sections: &[&str] = if name.ends_with(".service") {
        &["Unit", "Service", "Install"]
    } else if name.ends_with(".slice") {
        &["Unit", "Slice", "Install"]
    } else if name.ends_with(".path") {
        &["Unit", "Path", "Install"]
    } else if name.ends_with(".timer") {
        &["Unit", "Timer", "Install"]
    } else if name.ends_with(".socket") {
        &["Unit", "Socket", "Install"]
    } else if name.ends_with(".swap") {
        &["Unit", "Swap", "Install"]
    } else if name.ends_with(".mount") {
        &["Unit", "Mount", "Install"]
    } else if name.ends_with(".automount") {
        &["Unit", "Automount", "Install"]
    } else {
        &["Unit", "Install"]
    };
    for section in sections {
        let n = match *section {
            "Unit" => rng.below(6),
            "Service" | "Slice" => rng.below(if dropin { 5 } else { 10 }),
            "Path" => rng.below(if dropin { 4 } else { 7 }),
            "Timer" => rng.below(if dropin { 5 } else { 9 }),
            "Socket" => rng.below(if dropin { 5 } else { 9 }),
            "Swap" => rng.below(if dropin { 4 } else { 6 }),
            "Mount" => rng.below(if dropin { 5 } else { 8 }),
            "Automount" => rng.below(if dropin { 3 } else { 5 }),
            _ => rng.below(3),
        };
        if n == 0 && rng.below(2) == 0 {
            continue;
        }
        // Most services should be ones upstream accepts.
        if *section == "Service" && !dropin && rng.below(5) != 0 {
            writeln!(out, "[Service]\nExecStart={}", pick(rng, &["/bin/true", "/bin/echo %n", "-/bin/sh -c 'exit 1'"])).unwrap();
            let mut body = String::new();
            gen_section(rng, section, n, &mut body);
            out.push_str(body.strip_prefix("[Service]\n").unwrap());
        } else {
            gen_section(rng, section, n, &mut out);
        }
    }
    out
}

/// What a file may say about a slice that is always there: enough to undo
/// or to add to what the manager starts it with.
const SPECIAL_SLICES: &[&str] = &[
    "[Unit]\nDescription=Mine\nDocumentation=man:mine(1)\n",
    "[Unit]\nDescription=\n",
    "[Unit]\nDocumentation=\n",
    "[Unit]\nDescription=\nDocumentation=\nDocumentation=man:mine(1)\nDefaultDependencies=yes\n",
    "[Unit]\nDefaultDependencies=yes\n[Slice]\nManagedOOMSwap=kill\n",
    "[Slice]\nManagedOOMMemoryPressure=kill\nMemoryAccounting=no\n",
    "[Slice]\nMemoryMax=1G\nbogus\n",
];

/// Fills `world` with unit files and returns the units to load.
/// One entry of a `.wants`, `.requires` or `.upholds` directory of the unit
/// `name` with the unit file `file`: mostly what `systemctl enable` makes,
/// and everything else `process_deps()` tells apart.
fn gen_dependency_entry(rng: &mut Rng, world: &World, file: &str, name: &str) {
    let suffix = pick(rng, &["wants", "wants", "requires", "upholds"]);
    let owner = match rng.below(8) {
        // The template's directory, for all instances.
        0 | 1 => file.to_owned(),
        // "p-.service.wants" for "p-q.service", and the directory of the type.
        2 => match name.split_once('-') {
            Some((prefix, _)) if !name.contains('@') => format!("{prefix}-.service"),
            _ => name.to_owned(),
        },
        3 if rng.below(4) == 0 => name.rsplit_once('.').unwrap().1.to_owned(),
        _ => name.to_owned(),
    };
    let dir = format!("{owner}.{suffix}");
    let units = world.units.to_str().unwrap().to_owned();
    let entry = pick(
        rng,
        &["a.service", "a.service", "b.target", "foo@.service", "foo@x.service", "gone.service", "other.service", "bad name", "noext", ".hidden.service", "c.service~", "g0.service"],
    );
    let rel = format!("{dir}/{entry}");
    if std::fs::symlink_metadata(world.units.join(&rel)).is_ok() {
        return;
    }
    match rng.below(20) {
        // Masks.
        0 => world.symlink(&rel, "/dev/null"),
        1 => world.write(&rel, b""),
        // Not symlinks.
        2 => world.write(&rel, b"[Unit]\nDescription=not a link\n"),
        3 => std::fs::create_dir_all(world.units.join(&rel)).unwrap(),
        // Links that lead nowhere, to themselves, or to no file name.
        4 => world.symlink(&rel, "../gone.service"),
        5 => world.symlink(&rel, entry),
        6 => world.symlink(&rel, pick(rng, &["/", "..", ".", "../", "/..", "a/.."])),
        // Another name than the link's.
        7 | 8 => world.symlink(&rel, pick(rng, &["../a.service", "../b.target", "../foo@.service", "../foo@y.service", "/dev/zero"])),
        // What enabling a unit leaves, relative or absolute.
        9..=14 => world.symlink(&rel, &format!("../{}", entry.replace("@x.", "@."))),
        _ => world.symlink(&rel, &format!("{units}/{}", entry.replace("@x.", "@."))),
    }
}

fn gen_world(rng: &mut Rng, world: &World, units: usize) -> Vec<Vec<u8>> {
    let mut names = Vec::new();
    for n in 0..units {
        let (file, name) = match rng.below(13) {
            12 => (format!("d{n}.device"), format!("d{n}.device")),
            0 => (format!("g{n}.target"), format!("g{n}.target")),
            10 => (format!("s{n}.slice"), format!("s{n}.slice")),
            // Below a slice that is there, and below one that is not.
            11 if rng.below(6) == 0 => {
                // Not the names of slices.
                let name = pick(rng, &["N-.slice", "-N.slice", "N--c.slice", "N-c-.slice"]).replace('N', &format!("s{n}"));
                (name.clone(), name)
            }
            11 => {
                let parent = if n > 0 && rng.below(2) == 0 { format!("s{}", rng.below(n)) } else { "sys".to_owned() };
                (format!("{parent}-c{n}.slice"), format!("{parent}-c{n}.slice"))
            }
            1 | 2 => (format!("t{n}@.service"), format!("t{n}@in-st\\x2dance.service")),
            3 => (format!("p{n}-q.service"), format!("p{n}-q.service")),
            _ => (format!("g{n}.service"), format!("g{n}.service")),
        };
        match rng.below(30) {
            0 => world.write(&file, b""),
            1 => {} // No unit file.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(4).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // The units the generated dependencies name, so that some exist.
    world.write("a.service", b"[Service]\nExecStart=/bin/true\n");
    world.write("b.target", b"[Unit]\nDescription=b\n");
    world.write("foo@.service", b"[Unit]\nDescription=foo %i\n[Service]\nExecStart=/bin/echo %i\n");
    // A unit made of a drop-in only (only slices, devices and scopes load
    // without a unit file) that names instances with its own prefix through
    // `%n`: neither has a unit file, and upstream takes that for "the same
    // unit file" and drops the dependency without a warning. What can be
    // seen of that here is little: an instance of a slice cannot be loaded,
    // so no dependency comes of it either way, and `systemd-analyze verify`
    // gives the unit a fragment path and warns. Each line therefore has a
    // name both complain about. That the manager is silent about the others
    // was checked once with an oracle built to log (the debug message
    // "Dropping dependency ... that likely leads to infinite recursion").
    world.write("nf.slice.d/50-x.conf", b"[Unit]\nWants=nf@%n-y.slice nf@z.slice\nAfter=nf@pre-%N.slice nf@%i.slice\n");
    // Units the system manager carries a copy of (builtin_units): as they
    // are, with a drop-in and a dependency directory, and with a file or a
    // mask on disk, which comes first.
    world.write("sysinit.target.d/50-x.conf", gen_file(rng, "sysinit.target", true).as_bytes());
    world.symlink("sysinit.target.wants/a.service", "../a.service");
    match rng.below(4) {
        0 => world.write("halt.target", gen_file(rng, "halt.target", false).as_bytes()),
        1 => world.symlink("halt.target", "/dev/null"),
        _ => {}
    }
    for n in ["sysinit.target", "halt.target", "systemd-halt.service", "umount.target", "basic.target"] {
        names.push(n.as_bytes().to_vec());
    }
    names.push(b"nf.slice".to_vec());
    // The two slices the manager has whether or not there is a file, and
    // which a mask does nothing to: with nothing, a mask, a file of their
    // own, and drop-ins. To a user manager only the first one is special.
    for file in ["-.slice", "system.slice"] {
        match rng.below(4) {
            0 => {}
            1 => world.write(file, b""),
            2 => world.write(file, pick(rng, SPECIAL_SLICES).as_bytes()),
            _ => world.write(file, gen_file(rng, file, false).as_bytes()),
        }
        if rng.below(3) == 0 {
            world.write(&format!("{file}.d/50-x.conf"), pick(rng, SPECIAL_SLICES).as_bytes());
        }
        // Their dependency directories count under a mask too.
        for suffix in ["wants", "requires", "upholds"] {
            if rng.below(2) == 0 {
                world.symlink(&format!("{file}.{suffix}/{suffix}.service"), "../a.service");
            }
        }
        names.push(file.as_bytes().to_vec());
    }
    // Units that systemd-oomd may kill. Where the host's control group
    // controllers cannot be read, those with default dependencies fail to
    // load.
    world.write("kill.service", b"[Service]\nExecStart=/bin/true\nManagedOOMSwap=kill\n");
    world.write("kill-nodeps.service", b"[Unit]\nDefaultDependencies=no\n[Service]\nExecStart=/bin/true\nManagedOOMSwap=kill\n");
    world.write("kill-rules.slice", b"[Slice]\nOOMRules=a\n");
    names.push(b"kill.service".to_vec());
    names.push(b"kill-nodeps.service".to_vec());
    names.push(b"kill-rules.slice".to_vec());
    names.push(b"a.service".to_vec());
    names.push(b"foo@bar.service".to_vec());
    names.push(b"not-there.service".to_vec());
    names.push(b"not-there.target".to_vec());
    names.push(b"foo@.service".to_vec());
    names.push(b"bad name.service".to_vec());
    // Path units. Added last so the units above keep their files whatever
    // changes here. Each gets random [Path] assignments, sometimes a
    // drop-in and a dependency directory, plus a few crafted ones that pin
    // down the trigger and spec corners.
    for n in 0..6 {
        let (file, name) = match n {
            0 => (format!("pt{n}@.path"), format!("pt{n}@inst.path")),
            _ => (format!("pt{n}.path"), format!("pt{n}.path")),
        };
        match rng.below(12) {
            0 => world.write(&file, b""),
            1 => {} // No unit file: not-found.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(3).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // Crafted corners: the implicit trigger when nothing is set, an explicit
    // one, the self-trigger, a second Unit= that is ignored, an empty
    // assignment that clears the specs, and a relative path that is refused.
    world.write("pcraft1.path", b"[Path]\nPathExists=/run/a\nPathChanged=/run/b\n");
    world.write("pcraft2.path", b"[Path]\nUnit=a.service\nPathExists=/run/c\nMakeDirectory=yes\nDirectoryMode=0700\nTriggerLimitIntervalSec=5s\nTriggerLimitBurst=7\n");
    world.write("pcraft3.path", b"[Path]\nPathExists=/run/d\nUnit=pcraft3.path\n");
    world.write("pcraft4.path", b"[Path]\nPathModified=/run/e\nUnit=x.service\nUnit=y.service\n");
    world.write("pcraft5.path", b"[Path]\nPathExists=/run/f\nPathExists=\nDirectoryNotEmpty=/run/g\nPathExistsGlob=/run/h/*\n");
    world.write("pcraft6.path", b"[Path]\nPathExists=rel/ative\n");
    world.write("pcraft7.path", b"[Unit]\nDescription=p\n");
    for n in ["pcraft1.path", "pcraft2.path", "pcraft3.path", "pcraft4.path", "pcraft5.path", "pcraft6.path", "pcraft7.path"] {
        names.push(n.as_bytes().to_vec());
    }
    // Timer units, likewise last. Each gets random [Timer] assignments,
    // sometimes a drop-in and a dependency directory, plus crafted ones
    // that pin down the trigger, the On*Sec/OnCalendar corners and the
    // verify rule.
    for n in 0..6 {
        let (file, name) = match n {
            0 => (format!("tt{n}@.timer"), format!("tt{n}@inst.timer")),
            _ => (format!("tt{n}.timer"), format!("tt{n}.timer")),
        };
        match rng.below(12) {
            0 => world.write(&file, b""),
            1 => {} // No unit file: not-found.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(3).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // Crafted corners: the implicit trigger, an explicit one, the
    // self-trigger, a second Unit= that is ignored, an empty assignment
    // that clears the values, a monotonic and calendar mix, a timer kept
    // alive only by OnClockChange=, and one with no value at all (refused).
    world.write("tcraft1.timer", b"[Timer]\nOnActiveSec=1s\nOnBootSec=5min\nOnCalendar=daily\n");
    world.write("tcraft2.timer", b"[Timer]\nUnit=a.service\nOnUnitActiveSec=2h\nAccuracySec=30s\nRandomizedDelaySec=2s\nRandomizedOffsetSec=3s\nPersistent=yes\nWakeSystem=yes\nRemainAfterElapse=no\nOnClockChange=yes\nOnTimezoneChange=yes\nFixedRandomDelay=yes\nDeferReactivation=yes\n");
    world.write("tcraft3.timer", b"[Timer]\nOnActiveSec=1s\nUnit=tcraft3.timer\n");
    world.write("tcraft4.timer", b"[Timer]\nOnCalendar=weekly\nUnit=x.service\nUnit=y.service\n");
    world.write("tcraft5.timer", b"[Timer]\nOnActiveSec=1s\nOnActiveSec=\nOnCalendar=*-*-* 04:00:00\nOnUnitInactiveSec=3d\n");
    world.write("tcraft6.timer", b"[Timer]\nOnClockChange=yes\n");
    world.write("tcraft7.timer", b"[Unit]\nDescription=t\n");
    for n in ["tcraft1.timer", "tcraft2.timer", "tcraft3.timer", "tcraft4.timer", "tcraft5.timer", "tcraft6.timer", "tcraft7.timer"] {
        names.push(n.as_bytes().to_vec());
    }
    // The single [Service]/[Unit] keys of U1.13 (#231). Crafted corners that
    // chance does not reliably bring up: the empty reset, dedup and sort, the
    // "-" ignore prefix, the fd-name default and flag combinations of
    // OpenFile=, dropped fields, and TimerSlackNSec=infinity (which reads the
    // manager's own slack back).
    world.write(
        "scraft1.service",
        b"[Unit]\nTags=prod role=db tier=1\nTags=role=web extra\n[Service]\nExecStart=/bin/true\n\
          SmackProcessLabel=-foo.bar\nTimerSlackNSec=100ms\nLUOSession=zeta alpha alpha beta\n\
          LogExtraFields=FOO=bar BAZ=qux\nLogExtraFields=NOEQ lower=x _P=y 9=z OK=1\n\
          OpenFile=/etc/hosts:hosts:read-only\nOpenFile=/run/sock:sk:append,graceful\nOpenFile=/plain/path\n",
    );
    world.write(
        "scraft2.service",
        b"[Unit]\nTags=\n[Service]\nExecStart=/bin/true\nTags=ignored\nSmackProcessLabel=plain\n\
          SmackProcessLabel=\nTimerSlackNSec=5\nTimerSlackNSec=infinity\nLUOSession=one\nLUOSession=\n\
          OpenFile=/a:a:truncate,append\nOpenFile=/b:b:c:d\nOpenFile=rel\nOpenFile=/good\n",
    );
    world.write(
        "scraft3.service",
        b"[Service]\nExecStart=/bin/true\nTimerSlackNSec=garbage\nLogExtraFields=\nLogExtraFields=A=1\n\
          OpenFile=/x::read-only\nSmackProcessLabel=-%n\nLUOSession=bad*name ok a:b\nTags=ok%n plain\n",
    );
    for n in ["scraft1.service", "scraft2.service", "scraft3.service"] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] BindPaths=/BindReadOnlyPaths=/TemporaryFileSystem= keys
    // of U1.6 (#224). Crafted corners that chance does not reliably bring
    // up: norbind vs the rbind default, the "-" ignore prefix, the default
    // destination, the shared-list filtering by read_only, the shared empty
    // reset that clears both keys at once, a dropped bad option and a
    // dropped fourth field, the trailing-colon empty options, options that
    // keep their own colons, and a relative path that is refused.
    world.write(
        "bcraft1.service",
        b"[Service]\nExecStart=/bin/true\nBindPaths=/src:/dst:norbind\nBindReadOnlyPaths=/ro1 /ro2:/dest2\n\
          BindPaths=-/opt /rec:/rec2:rbind\n",
    );
    world.write(
        "bcraft2.service",
        b"[Service]\nExecStart=/bin/true\nBindReadOnlyPaths=/a\nBindPaths=/b\nBindPaths=\n\
          BindPaths=/c:/d:bogus\nBindReadOnlyPaths=/e:/f:/g:/h\nBindReadOnlyPaths=/i:/j\n",
    );
    world.write(
        "bcraft3.service",
        b"[Service]\nExecStart=/bin/true\nTemporaryFileSystem=/run:size=10% /tmp\n\
          TemporaryFileSystem=/var:mode=0700,size=16M\nTemporaryFileSystem=/a:\nTemporaryFileSystem=rel\n\
          TemporaryFileSystem=/b:x:y\n",
    );
    world.write(
        "bcraft4.service",
        b"[Service]\nExecStart=/bin/true\nTemporaryFileSystem=/early\nTemporaryFileSystem=\n\
          TemporaryFileSystem=%t/run:size=1M\nBindPaths=%t/s:%t/d\nBindReadOnlyPaths=-%t/e\n",
    );
    for n in ["bcraft1.service", "bcraft2.service", "bcraft3.service", "bcraft4.service"] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] inline credentials and standard input of U1.12 (#230).
    // Crafted corners that chance does not reliably bring up: StandardInputText=
    // and StandardInputData= accumulating in order (and the StandardInput=data
    // default they trigger), an explicit StandardInput= that keeps the override
    // from firing, the empty reset of the accumulated data, SetCredential=
    // deduplicating an id (last wins) and making Type= default to exec, an
    // invalid id and the empty reset that drop it, SetCredentialEncrypted=
    // Base64, a NUL escape accepted in the plain value with a specifier id, and
    // credentials alone (no ExecStart=) that are refused but still exec.
    world.write(
        "ccraft1.service",
        b"[Service]\nExecStart=/bin/true\nStandardInputText=first\nStandardInputData=YWJj\nStandardInputText=third\n",
    );
    world.write("ccraft2.service", b"[Service]\nExecStart=/bin/true\nStandardInput=tty\nStandardInputText=x\n");
    world.write(
        "ccraft3.service",
        b"[Service]\nExecStart=/bin/true\nStandardInputText=early\nStandardInputData=\nStandardInputText=late\n\
          StandardInputText=bad\\q\n",
    );
    world.write(
        "ccraft4.service",
        b"[Service]\nExecStart=/bin/true\nSetCredential=foo:bar\nSetCredential=foo:baz\n\
          SetCredentialEncrypted=enc:aGVsbG8=\nSetCredential=a/b:bad\n",
    );
    world.write("ccraft5.service", b"[Service]\nExecStart=/bin/true\nSetCredential=foo:bar\nSetCredential=\n");
    world.write("ccraft6.service", b"[Service]\nExecStart=/bin/true\nSetCredential=c_%p:has\\000nul\n");
    world.write("ccraft7.service", b"[Service]\nSetCredential=only:data\n");
    for n in ["ccraft1.service", "ccraft2.service", "ccraft3.service", "ccraft4.service", "ccraft5.service", "ccraft6.service", "ccraft7.service"] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] and [Slice] Slice=/DisableControllers= keys of U1.10
    // (#228). Crafted corners that chance does not reliably bring up:
    // an explicit slice that loads, a non-slice and an ill-formed value
    // that are refused and leave the default, the last-valid-wins of
    // repeated Slice=, the root slice, a slice unit whose Slice= is always
    // refused while its parent comes from its name, nested-slice parents,
    // DisableControllers= accumulating across lines, the empty reset, the
    // dedup and control-group order of the rendered mask, unknown names
    // skipped, and an all-unknown value ignored without a reset.
    world.write(
        "slcraft1.service",
        b"[Service]\nExecStart=/bin/true\nSlice=workload.slice\nDisableControllers=cpu memory\nDisableControllers=pids\n",
    );
    world.write(
        "slcraft2.service",
        b"[Service]\nExecStart=/bin/true\nDisableControllers=pids memory cpu io\nDisableControllers=cpu bogus\n",
    );
    world.write(
        "slcraft3.service",
        b"[Service]\nExecStart=/bin/true\nSlice=notaslice.service\nDisableControllers=cpu memory\nDisableControllers=\n",
    );
    world.write(
        "slcraft4.service",
        b"[Service]\nExecStart=/bin/true\nSlice=first.slice\nSlice=bad name.slice\nSlice=second.slice\nDisableControllers=net_cls only-bogus\n",
    );
    world.write("slcraft5.service", b"[Service]\nExecStart=/bin/true\nSlice=-.slice\n");
    world.write("slcraft6.service", b"[Service]\nExecStart=/bin/true\nSlice=a--b.slice\nDisableControllers=bpf-firewall devices cpuset\n");
    world.write(
        "slcraft7.slice",
        b"[Slice]\nSlice=ignored.slice\nDisableControllers=io pids\nDisableControllers=io\n",
    );
    world.write("slcraft8-child.slice", b"[Slice]\nDisableControllers=memory\n");
    world.write("top-mid-leaf.slice", b"[Slice]\n");
    for n in [
        "slcraft1.service", "slcraft2.service", "slcraft3.service", "slcraft4.service", "slcraft5.service",
        "slcraft6.service", "slcraft7.slice", "slcraft8-child.slice", "top-mid-leaf.slice",
    ] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] and [Slice] device and I/O device keys of U1.9 (#227).
    // Crafted corners that chance does not reliably bring up: DeviceAllow=
    // with the empty-perms all-rights default, rwm order normalized on show,
    // block-/char- subsystem patterns and a glob, a non-device path and an
    // embedded space in the rights (both refused), the newest-first order,
    // the empty reset; IODeviceWeight= in append order with an out-of-range
    // weight refused and the empty reset; IODeviceLatencyTargetSec= with a
    // span and infinity and the empty reset; the four IO limits sharing one
    // entry per path (last value wins), base-1000 sizes, an infinity that is
    // not shown, the per-key empty reset, and the same keys in a [Slice].
    world.write(
        "dcraft1.service",
        b"[Service]\nExecStart=/bin/true\n\
          DeviceAllow=/dev/null\nDeviceAllow=/dev/sda mrw\nDeviceAllow=char-* rwm\n\
          DeviceAllow=block-8:0 w\nDeviceAllow=/dev/sd* r\nDeviceAllow=/etc/passwd rw\nDeviceAllow=/dev/null rw m\n\
          IODeviceWeight=/dev/sda 100\nIODeviceWeight=/dev/sdb 1\nIODeviceWeight=/dev/sdc 10001\n\
          IODeviceLatencyTargetSec=/dev/sda 10ms\nIODeviceLatencyTargetSec=/dev/sdb infinity\n",
    );
    world.write(
        "dcraft2.service",
        b"[Service]\nExecStart=/bin/true\n\
          DeviceAllow=/dev/a r\nDeviceAllow=\nDeviceAllow=/dev/b w\n\
          IODeviceWeight=/dev/a 50\nIODeviceWeight=\n\
          IODeviceLatencyTargetSec=/dev/a 1s\nIODeviceLatencyTargetSec=\n\
          IOReadBandwidthMax=/dev/a 1M\nIOReadBandwidthMax=\n",
    );
    world.write(
        "dcraft3.service",
        b"[Service]\nExecStart=/bin/true\n\
          IOReadBandwidthMax=/dev/sda 1M\nIOWriteBandwidthMax=/dev/sda 2M\n\
          IOReadIOPSMax=/dev/sda 1000\nIOWriteIOPSMax=/dev/sda 2000\n\
          IOReadBandwidthMax=/dev/sdb 5M\nIOWriteBandwidthMax=/dev/sdb infinity\n\
          IOReadBandwidthMax=/dev/sda 10M\n",
    );
    world.write(
        "dcraft4.slice",
        b"[Slice]\n\
          DeviceAllow=/dev/null rwm\nDeviceAllow=char-* r\nDeviceAllow=/dev/sda wm\n\
          IODeviceWeight=/dev/sda 200\nIODeviceLatencyTargetSec=/dev/sda 5ms\n\
          IOReadBandwidthMax=/dev/sda 4M\nIOWriteIOPSMax=/dev/sda 500\nIOReadBandwidthMax=/dev/sda infinity\n",
    );
    world.write(
        "dcraft5.slice",
        b"[Slice]\n\
          DeviceAllow=/dev/x r\nDeviceAllow=\nDeviceAllow=/dev/y rw\n\
          IOWriteBandwidthMax=/dev/x 3M\nIOWriteBandwidthMax=\n",
    );
    for n in ["dcraft1.service", "dcraft2.service", "dcraft3.service", "dcraft4.slice", "dcraft5.slice"] {
        names.push(n.as_bytes().to_vec());
    }
    // Socket units of U2.6 (#237), last so the units above keep their files.
    // Each gets random [Socket] assignments, sometimes a drop-in and a
    // dependency directory, plus crafted ones that pin down each Listen*
    // family, the empty reset, the Symlinks= node count, the var/run patch,
    // the FileDescriptorName default and the Service= corners.
    for n in 0..6 {
        let (file, name) = match n {
            0 => (format!("so{n}@.socket"), format!("so{n}@inst.socket")),
            _ => (format!("so{n}.socket"), format!("so{n}.socket")),
        };
        match rng.below(12) {
            0 => world.write(&file, b""),
            1 => {} // No unit file: not-found.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(3).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // Crafted corners: every family at once; the bare port, abstract,
    // explicit Service= and FileDescriptorName=; the empty assignment that
    // clears the whole list; one file-system node with a symlink (loads);
    // two nodes with a symlink and a symlink with no node (both refused);
    // an IPv6 address dropped without a warning, a SOCK_SEQPACKET IP address
    // refused, an AF_VSOCK address, a below-API-VFS USBFunction dropped and a
    // message queue; the /var/run patch, a relative symlink and an invalid
    // fd name; and a socket with no [Socket] at all (refused).
    world.write(
        "sockcraft1.socket",
        b"[Socket]\nListenStream=/run/a\nListenDatagram=1.2.3.4:99\nListenFIFO=/run/fifo\nListenSpecial=/dev/rfkill\nListenNetlink=audit 1\n",
    );
    world.write("sockcraft2.socket", b"[Socket]\nListenStream=80\nListenStream=@abs\nFileDescriptorName=myfd\nService=other.service\n");
    world.write("sockcraft3.socket", b"[Socket]\nListenStream=/run/a\nListenStream=/run/b\nListenFIFO=\nListenStream=/run/c\n");
    world.write("sockcraft4.socket", b"[Socket]\nListenStream=/run/x\nSymlinks=/link\n");
    world.write("sockcraft5.socket", b"[Socket]\nListenDatagram=/run/x\nListenStream=/run/y\nSymlinks=/link\n");
    world.write("sockcraft6.socket", b"[Socket]\nSymlinks=/link\n");
    world.write(
        "sockcraft7.socket",
        b"[Socket]\nListenStream=[::1]:53\nListenSequentialPacket=1.2.3.4:5\nListenStream=vsock:2:9\nListenUSBFunction=/sys/x\nListenMessageQueue=/mq\n",
    );
    world.write(
        "sockcraft8.socket",
        b"[Socket]\nListenStream=/var/run/foo\nListenFIFO=/var/run/bar\nSymlinks=rel /ok\nFileDescriptorName=has:colon\n",
    );
    world.write("sockcraft9.socket", b"[Unit]\nDescription=s\n");
    for n in [
        "sockcraft1.socket", "sockcraft2.socket", "sockcraft3.socket", "sockcraft4.socket", "sockcraft5.socket",
        "sockcraft6.socket", "sockcraft7.socket", "sockcraft8.socket", "sockcraft9.socket",
    ] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] and [Slice] cgroup network keys of U1.8 (#226), last so
    // the units above keep their files. Crafted corners that chance does not
    // reliably bring up: IPAddressAllow=/Deny= with the named shortcuts, a
    // masked and deduplicated prefix, an IPv6 prefix, a bad address skipped,
    // and the empty reset; SocketBindAllow=/Deny= with each form and the
    // newest-first order, a refused item, and the empty clear; a
    // RestrictNetworkInterfaces= allow list, a deny list, the same name added
    // then removed, and an allow list emptied to the bare `RestrictNetworkInterfaces=`;
    // BindNetworkInterface= with a specifier, a bad name, and a reset; the
    // same keys in a [Slice]. NFTSet= is set too, to confirm it stays out of
    // the comparison (not rendered by `systemctl show`).
    world.write(
        "ncraft1.service",
        b"[Service]\nExecStart=/bin/true\n\
          IPAddressAllow=localhost 10.0.0.0/8 192.168.1.5/24 192.168.1.200/24\nIPAddressAllow=any\n\
          IPAddressDeny=link-local multicast 2001:db8::/32 bogus/99\nIPAddressDeny=::1\n\
          SocketBindAllow=1234\nSocketBindAllow=ipv4:tcp:22\nSocketBindAllow=ipv6:udp:1-1024\nSocketBindAllow=90-80\n\
          SocketBindDeny=any\nSocketBindDeny=udp\n\
          RestrictNetworkInterfaces=eth0 eth1\nRestrictNetworkInterfaces=~lo\nRestrictNetworkInterfaces=eth1\n\
          BindNetworkInterface=eth9\nNFTSet=cgroup:inet:filter:myset\n",
    );
    world.write(
        "ncraft2.service",
        b"[Service]\nExecStart=/bin/true\n\
          IPAddressAllow=10.0.0.0/8\nIPAddressAllow=\n\
          SocketBindAllow=80\nSocketBindAllow=\n\
          RestrictNetworkInterfaces=eth0\nRestrictNetworkInterfaces=\n\
          BindNetworkInterface=bad name\nBindNetworkInterface=eth0\nBindNetworkInterface=\n",
    );
    world.write(
        "ncraft3.slice",
        b"[Slice]\n\
          IPAddressAllow=any localhost\nIPAddressDeny=0.0.0.0/0 ::/0\n\
          SocketBindAllow=ipv6:tcp:443\nSocketBindDeny=53\n\
          RestrictNetworkInterfaces=~eth0 eth1\n\
          BindNetworkInterface=%n\nNFTSet=cgroup:inet:filter:sl\n",
    );
    for n in ["ncraft1.service", "ncraft2.service", "ncraft3.slice"] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] disk-image keys of U1.7 (#225). Crafted corners:
    // inline-hex and path forms of RootHash=/RootHashSignature=, the
    // multi-partition and bare-options forms of RootImageOptions=, the
    // permissive (-), per-partition-options and /dev forms of MountImages=,
    // the destination-less ExtensionImages=, the empty resets, the
    // too-short/invalid-hex and refused-path cases that are ignored, and the
    // image-policy DSL: symbolic forms, the open/ignore shortcuts, a
    // verity designator, an unknown designator/flag skipped, and a
    // duplicate rule that fails the unit.
    world.write(
        "imcraft1.service",
        b"[Service]\nExecStart=/bin/true\n\
          RootHash=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\
          RootHashSignature=base64:SGVsbG8gd29ybGQh\n\
          RootImageOptions=root:ro usr:noexec,nodev\n\
          RootImagePolicy=root=verity+signed:usr=verity\n",
    );
    world.write(
        "imcraft2.service",
        b"[Service]\nExecStart=/bin/true\n\
          RootHash=/run/%n.roothash\n\
          RootHashSignature=/run/%n.roothash.p7s\n\
          MountImages=/images/a.raw:/dest1 -/images/b.raw:/dest2:root:ro:usr:noexec\n\
          ExtensionImages=/images/e1.raw -/images/e2.raw:root:nosuid\n\
          MountImagePolicy=swap=encrypted\nExtensionImagePolicy=root=signed\n",
    );
    world.write(
        "imcraft3.service",
        b"[Service]\nExecStart=/bin/true\n\
          RootHash=0011223344556677889900112233445566778899001122334455667788990011\nRootHash=\n\
          RootImageOptions=root:ro\nRootImageOptions=\n\
          MountImages=/images/a.raw:/dest\nMountImages=\n\
          ExtensionImages=/images/e.raw\nExtensionImages=\n\
          RootImagePolicy=root=verity\nRootImagePolicy=\n",
    );
    world.write(
        "imcraft4.service",
        b"[Service]\nExecStart=/bin/true\n\
          RootHash=00112233445566778899aabbccddee\nRootHash=zzqq\n\
          RootHashSignature=notbase64\n\
          RootImageOptions=boguspart:ro\nRootImageOptions=root:a:b:c\n\
          MountImages=/images/a.raw\nMountImages=/proc/x:/dest\nMountImages=/images/c.raw:/dest:badpart:ro\n\
          ExtensionImages=/proc/x\nExtensionImages=/images/e.raw:badpart:ro\n",
    );
    // A duplicate rule fails the whole unit (LoadState=error), leaving every
    // image-policy property at its default.
    world.write("imcraft5.service", b"[Service]\nExecStart=/bin/true\nRootImagePolicy=root=verity:root=signed\n");
    world.write(
        "imcraft6.service",
        b"[Service]\nExecStart=/bin/true\n\
          RootImagePolicy=*\nMountImagePolicy=-\nExtensionImagePolicy=~\n\
          RootHash=/dev/disk/by-partlabel/hash\n",
    );
    world.write(
        "imcraft7.service",
        b"[Service]\nExecStart=/bin/true\n\
          RootImagePolicy=root=open\nMountImagePolicy=root=ignore\n\
          ExtensionImagePolicy=usr-verity=verity:root=encrypted+squashfs\n\
          MountImages=/dev/loop0:/dest:root:rw\n\
          RootImageOptions=ro\n",
    );
    // MountImages= with a device policy: unit_patch_contexts() adds the
    // image devices (loop/mapper) to DeviceAllow, like RootImage= does.
    world.write(
        "imcraft8.service",
        b"[Service]\nExecStart=/bin/true\nMountImages=/images/a.raw:/dest\nDevicePolicy=closed\n",
    );
    world.write(
        "imcraft9.service",
        b"[Service]\nExecStart=/bin/true\nMountImages=/images/a.raw:/dest\nDeviceAllow=/dev/null rw\n",
    );
    for n in [
        "imcraft1.service", "imcraft2.service", "imcraft3.service", "imcraft4.service", "imcraft5.service",
        "imcraft6.service", "imcraft7.service", "imcraft8.service", "imcraft9.service",
    ] {
        names.push(n.as_bytes().to_vec());
    }
    // The [Service] and [Slice] BPF and io_uring keys of U1.11 (#229), last
    // so the units above keep their files. Crafted corners that chance does
    // not reliably bring up: BPFProgram= with several attach types, the
    // newest-first order, a relative path and an unknown attach type and a
    // missing colon (all refused), and the empty reset; IPIngressFilterPath=/
    // IPEgressFilterPath= with the per-key dedup, append order and the empty
    // reset; IOUringFilter= with an allow list, a deny list with the same op
    // added then removed, unknown ops skipped, and the empty reset; the same
    // BPF/filter keys in a [Slice]. The [Service]-only io_uring and
    // BPFDelegate* keys are set too: IOUringFilter in the service, and
    // BPFDelegate{Commands,Maps,Programs,Attachments}= to confirm they stay
    // out of the comparison (their `s`/`(bas)` substance is not observable
    // on a build without libbpf, so they are deferred, like NFTSet).
    world.write(
        "bpcraft1.service",
        b"[Service]\nExecStart=/bin/true\n\
          BPFProgram=egress:/sys/fs/bpf/a\nBPFProgram=ingress:/sys/fs/bpf/b\nBPFProgram=device:/sys/fs/bpf/c\n\
          BPFProgram=bogus:/sys/fs/bpf/d\nBPFProgram=egress:relative\nBPFProgram=noColon\n\
          IPIngressFilterPath=/sys/fs/bpf/in1\nIPIngressFilterPath=/sys/fs/bpf/in2\nIPIngressFilterPath=/sys/fs/bpf/in1\n\
          IPEgressFilterPath=/sys/fs/bpf/out\n\
          IOUringFilter=nop openat read\nIOUringFilter=~write\nIOUringFilter=nope_op close\n\
          BPFDelegateCommands=map_create\nBPFDelegateMaps=array\nBPFDelegatePrograms=kprobe\nBPFDelegateAttachments=cgroup_inet_ingress\n",
    );
    world.write(
        "bpcraft2.service",
        b"[Service]\nExecStart=/bin/true\n\
          BPFProgram=egress:/sys/fs/bpf/a\nBPFProgram=\n\
          IPIngressFilterPath=/sys/fs/bpf/in\nIPIngressFilterPath=\n\
          IPEgressFilterPath=/sys/fs/bpf/out\nIPEgressFilterPath=\n\
          IOUringFilter=~openat nop\nIOUringFilter=\n",
    );
    world.write(
        "bpcraft3.service",
        b"[Service]\nExecStart=/bin/true\n\
          IOUringFilter=~accept\nIOUringFilter=accept\n\
          IOUringFilter=statx,read\nBPFProgram=sock_ops:/a:b\n",
    );
    world.write(
        "bpcraft4.slice",
        b"[Slice]\n\
          BPFProgram=egress:/sys/fs/bpf/a\nBPFProgram=ingress:/sys/fs/bpf/b\n\
          IPIngressFilterPath=/sys/fs/bpf/in\nIPEgressFilterPath=/sys/fs/bpf/out\nIPEgressFilterPath=/sys/fs/bpf/out\n",
    );
    world.write(
        "bpcraft5.slice",
        b"[Slice]\n\
          BPFProgram=device:/run/p\nBPFProgram=\n\
          IPIngressFilterPath=relative\nIPIngressFilterPath=/ok\n",
    );
    for n in ["bpcraft1.service", "bpcraft2.service", "bpcraft3.service", "bpcraft4.slice", "bpcraft5.slice"] {
        names.push(n.as_bytes().to_vec());
    }
    // Swap units of U2.5 (#236), last so the units above keep their files.
    // Each gets random [Swap] assignments, sometimes a drop-in and a
    // dependency directory. The names are device-node paths, so a chance
    // What= that matches lets the unit load and a mismatch leaves it
    // bad-setting; either way the device dependencies derived from What= are
    // compared.
    for n in 0..6 {
        let file = format!("dev-swp{n}.swap");
        let name = file.clone();
        match rng.below(12) {
            0 => world.write(&file, b""),
            1 => {} // No unit file: not-found.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(3).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // Crafted corners: a device What= whose name matches (loads, with the
    // dev-….device and blockdev@… dependencies); a file What= (ordered after
    // systemd-remount-fs.service, no device dependency); no What= at all, so
    // it is derived from the unit name (loads, but no device dependency,
    // since swap_add_device_dependencies() reads the fragment's What=); a
    // LABEL= spec turned into a /dev/disk/by-label node whose name matches; a
    // /sys path (device dependency but no blockdev@…); a What= that does not
    // match the unit name (bad-setting, but the dependency is still derived);
    // the empty reset of What= and Priority=; the swap-priority range edges;
    // and a swap with no [Swap] section at all.
    world.write("dev-sdcraft1.swap", b"[Swap]\nWhat=/dev/sdcraft1\nPriority=10\nOptions=discard\nTimeoutSec=30\n");
    world.write("swapfilecraft.swap", b"[Unit]\nDescription=f\n[Swap]\nWhat=/swapfilecraft\nOptions=sw\n");
    world.write("dev-swderived.swap", b"[Swap]\nPriority=7\nTimeoutSec=1min\n");
    world.write("dev-disk-by\\x2dlabel-craft.swap", b"[Swap]\nWhat=LABEL=craft\nPriority=3\n");
    world.write("sys-devices-craft.swap", b"[Swap]\nWhat=/sys/devices/craft\n");
    world.write("mismatch-craft.swap", b"[Swap]\nWhat=/dev/othercraft\nPriority=2\n");
    world.write("dev-resetcraft.swap", b"[Swap]\nWhat=/dev/x\nWhat=\nPriority=5\nPriority=\n");
    world.write("dev-prcraft.swap", b"[Swap]\nWhat=/dev/prcraft\nPriority=-2\nPriority=40000\nPriority=32767\n");
    world.write("dev-emptycraft.swap", b"[Unit]\nDescription=e\n");
    for n in [
        "dev-sdcraft1.swap", "swapfilecraft.swap", "dev-swderived.swap", "dev-disk-by\\x2dlabel-craft.swap",
        "sys-devices-craft.swap", "mismatch-craft.swap", "dev-resetcraft.swap", "dev-prcraft.swap", "dev-emptycraft.swap",
    ] {
        names.push(n.as_bytes().to_vec());
    }
    // Mount units of U2.4 (#235), with random [Mount] assignments, sometimes a
    // drop-in and a dependency directory. The names map to /mnt/… mount
    // points (unit_name_to_path), so a chance Where= that matches lets the
    // unit load and a mismatch leaves it bad-setting; either way the shown
    // properties are the same, and a mount's device dependencies go in under
    // UNIT_DEPENDENCY_MOUNT_FILE, which the oracle's deps command does not
    // report (unlike a swap's, which are UNIT_DEPENDENCY_FILE).
    for n in 0..6 {
        let file = format!("mnt-m{n}.mount");
        let name = file.clone();
        match rng.below(12) {
            0 => world.write(&file, b""),
            1 => {} // No unit file: not-found.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(3).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // Automount units of U2.4 (#235).
    for n in 0..5 {
        let file = format!("mnt-a{n}.automount");
        let name = file.clone();
        match rng.below(12) {
            0 => world.write(&file, b""),
            1 => {} // No unit file: not-found.
            _ => world.write(&file, gen_file(rng, &file, false).as_bytes()),
        }
        for d in 0..rng.below(3).saturating_sub(rng.below(2)) {
            let dir = if rng.below(4) == 0 { format!("{file}.d") } else { format!("{name}.d") };
            world.write(&format!("{dir}/{}0-x.conf", 5 - d), gen_file(rng, &file, true).as_bytes());
        }
        for _ in 0..rng.below(3).saturating_sub(1) {
            gen_dependency_entry(rng, world, &file, &name);
        }
        names.push(name.into_bytes());
    }
    // Crafted mount corners: a Where= that matches the unit name, with What=
    // and the other [Mount] keys set (loads, every property shown); the same
    // with no Where= (derived from the name, so it matches too); a Where= that
    // does not match the name (bad-setting, properties still shown); a matching
    // Where= but no What= (bad-setting, "What= missing"); a Where= on an API
    // path (/proc) and the root (/) that mount_verify() would refuse but whose
    // shown properties are unchanged; a What= needing fstab/devnode encoding
    // and one needing path simplification; the empty resets of What=/Where=;
    // and a mount with no [Mount] section at all (Where= derived).
    world.write(
        "mnt-mcraft1.mount",
        b"[Mount]\nWhat=/dev/sdc1\nWhere=/mnt/mcraft1\nType=ext4\nOptions=rw,noatime\nSloppyOptions=yes\nLazyUnmount=yes\nForceUnmount=yes\nReadWriteOnly=yes\nDirectoryMode=0700\nTimeoutSec=30\n",
    );
    world.write("mnt-mderived.mount", b"[Mount]\nWhat=/dev/sdd1\nType=xfs\n");
    world.write("mnt-mmismatch.mount", b"[Mount]\nWhat=/dev/sde1\nWhere=/mnt/other\n");
    world.write("mnt-mnowhat.mount", b"[Mount]\nWhere=/mnt/mnowhat\nType=tmpfs\n");
    world.write("proc-craft.mount", b"[Mount]\nWhat=proc\nWhere=/proc\nType=proc\n");
    world.write("mnt-mlabelcraft.mount", b"[Mount]\nWhat=LABEL=rootfs\nWhere=/mnt/mlabelcraft\n");
    world.write("mnt-msimpcraft.mount", b"[Mount]\nWhat=/dev//./sdf1\nWhere=/mnt//./msimpcraft\n");
    world.write("mnt-mresetcraft.mount", b"[Mount]\nWhat=/dev/x\nWhat=\nWhere=/mnt/mresetcraft\n");
    world.write("mnt-memptycraft.mount", b"[Unit]\nDescription=em\n");
    // Crafted automount corners: a Where= that matches; no Where= (derived); a
    // Where= mismatch (bad-setting); the root Where= (bad-setting); a reserved
    // ExtraOptions= (bad-setting); a drop-in only; no [Automount] section.
    world.write("mnt-acraft1.automount", b"[Automount]\nWhere=/mnt/acraft1\nExtraOptions=foo\nDirectoryMode=0711\nTimeoutIdleSec=10\n");
    world.write("mnt-aderived.automount", b"[Automount]\nExtraOptions=bar\n");
    world.write("mnt-amismatch.automount", b"[Automount]\nWhere=/mnt/other\n");
    world.write("mnt-arootcraft.automount", b"[Automount]\nWhere=/\n");
    world.write("mnt-areserved.automount", b"[Automount]\nWhere=/mnt/areserved\nExtraOptions=direct\n");
    world.write("mnt-aemptycraft.automount", b"[Unit]\nDescription=ea\n");
    for n in [
        "mnt-mcraft1.mount", "mnt-mderived.mount", "mnt-mmismatch.mount", "mnt-mnowhat.mount", "proc-craft.mount",
        "mnt-mlabelcraft.mount", "mnt-msimpcraft.mount", "mnt-mresetcraft.mount", "mnt-memptycraft.mount",
        "mnt-acraft1.automount", "mnt-aderived.automount", "mnt-amismatch.automount", "mnt-arootcraft.automount",
        "mnt-areserved.automount", "mnt-aemptycraft.automount",
    ] {
        names.push(n.as_bytes().to_vec());
    }
    names
}

/// A service for each word that chance does not bring up often enough for
/// every one of them to be compared in a run.
fn word_services(world: &World) -> Vec<Vec<u8>> {
    FACILITIES
        .iter()
        .map(|word| {
            let name = format!("facility-{word}.service");
            world.write(&name, format!("[Service]\nExecStart=/bin/true\nSyslogFacility={word}\n").as_bytes());
            name.into_bytes()
        })
        .collect()
}

fn summary(what: &str, tally: &Tally) {
    if let Some(path) = std::env::var_os("SD_SETTINGS_FAILURES") {
        std::fs::write(path, tally.failures.join("\n")).unwrap();
    }
    eprintln!(
        "{what}: {} units, {} properties, {} dependencies, {} conditions, {} complaints of systemd-analyze verify, {} warnings about dependency directories ({} units with a colon in their name not verified)",
        tally.units, tally.properties, tally.dependencies, tally.conditions, tally.diagnostics, tally.dependency_dirs, tally.unverified
    );
    eprintln!("{what}: upstream load states: {:?}", tally.states);
    eprintln!("{what}: warnings about dependency directories by kind: {:?}", tally.dependency_dir_kinds);
    let mut keys: Vec<(&String, &usize)> = tally.keys.iter().collect();
    keys.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    eprintln!(
        "{what}: {} assignments of {} covered settings: {}",
        tally.keys.values().sum::<usize>(),
        keys.len(),
        keys.iter().map(|(k, n)| format!("{k} {n}")).collect::<Vec<_>>().join(", ")
    );
}

#[test]
fn matches_upstream_on_generated_units() {
    let Some(tools) = tools() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let scratch = Scratch::new("gen");
    const PER_WORLD: usize = 40;
    let worlds: Vec<usize> = (0..cases.div_ceil(2 * PER_WORLD).max(1)).collect();
    let total = std::sync::Mutex::new(Tally::default());
    common::parallel(&worlds, |&w| {
        let mut rng = Rng(seed ^ (w as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let world = World::new(&scratch.dir.join(format!("w{w}")));
        let mut names = gen_world(&mut rng, &world, PER_WORLD);
        if w == 0 {
            names.extend(word_services(&world));
        }
        let mut tally = compare(&tools, &world, Scope::System, &names, None);
        tally.add(compare(&tools, &world, Scope::User, &names, None));
        total.lock().unwrap().add(tally);
        None
    });
    let total = total.into_inner().unwrap();
    summary("generated", &total);
    // What is compared for a slice is what the port says it shows: the
    // list must not shrink unseen. 263 shows these of a slice.
    let of_slice = Unit::shown_properties(b"x.slice");
    for name in [
        "CPUWeight", "StartupCPUWeight", "IOWeight", "StartupIOWeight", "CPUQuotaPerSecUSec", "CPUQuotaPeriodUSec",
        "ManagedOOMMemoryPressureLimit", "ManagedOOMMemoryPressureDurationUSec", "ManagedOOMPreference", "MemoryPressureWatch",
        "ManagedOOMSwap", "ManagedOOMMemoryPressure", "OOMRules", "CPUPressureWatch", "IOPressureWatch", "AllowedCPUs", "DevicePolicy", "CoredumpReceive", "IOAccounting", "IPAccounting",
        "MemoryAccounting", "MemoryZSwapWriteback", "TasksAccounting", "Delegate", "MemoryMin", "MemoryLow", "StartupMemoryLow",
        "MemoryHigh", "StartupMemoryHigh", "MemoryMax", "StartupMemoryMax", "MemorySwapMax", "StartupMemorySwapMax",
        "MemoryZSwapMax", "StartupMemoryZSwapMax", "TasksMax", "ConcurrencySoftMax", "ConcurrencyHardMax", "ActivatingConcurrencyMax",
        "DeviceAllow", "IODeviceWeight", "IOReadBandwidthMax", "IOWriteBandwidthMax", "IOReadIOPSMax", "IOWriteIOPSMax",
        "IODeviceLatencyTargetUSec",
    ] {
        assert!(of_slice.iter().any(|n| n == name), "{name} of a slice is not compared");
    }
    assert!(total.states.get("loaded").copied().unwrap_or(0) > total.units / 4, "too few units that upstream loads");
    assert!(total.states.get("bad-setting").copied().unwrap_or(0) > 0, "no unit that upstream refuses");
    report("cases", total.units, &total.failures, "systemd 263");
}

const MUTATIONS: &[&str] =
    &["usec", "bool", "dep", "exec", "condition", "diagnostic", "dependency-dir", "builtin", "state", "environment", "stdin"];

#[test]
fn planted_bugs_are_noticed() {
    let Some(tools) = tools() else {
        return;
    };
    let scratch = Scratch::new("mut");
    let worlds: Vec<usize> = (0..16).collect();
    let noticed = std::sync::Mutex::new(BTreeMap::<&str, usize>::new());
    common::parallel(&worlds, |&w| {
        let mut rng = Rng(0x00C0_FFEE ^ (w as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let world = World::new(&scratch.dir.join(format!("w{w}")));
        let names = gen_world(&mut rng, &world, 40);
        for m in MUTATIONS {
            let tally = compare(&tools, &world, if w % 2 == 0 { Scope::System } else { Scope::User }, &names, Some(m));
            *noticed.lock().unwrap().entry(m).or_default() += tally.failures.len();
        }
        None
    });
    let noticed = noticed.into_inner().unwrap();
    eprintln!("planted bugs: differences per mutation: {noticed:?}");
    for m in MUTATIONS {
        assert!(noticed.get(m).copied().unwrap_or(0) > 0, "the comparison does not notice the planted bug {m:?}");
    }
}

// ---------------------------------------------------------------------------
// The corpus.
// ---------------------------------------------------------------------------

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

/// Where a file of the corpus goes in a world: whether it is for the user
/// manager, the directory of the unit path ("etc" before "lib"), and its
/// path below that directory (`foo.service`, `foo.service.d/10-x.conf`).
fn corpus_place(path: &str) -> Option<(bool, &'static str, String)> {
    let tier = if path.starts_with("/etc/") { "etc" } else { "lib" };
    for (marker, user) in [("/systemd/system/", false), ("/systemd/user/", true)] {
        if let Some(at) = path.find(marker) {
            return Some((user, tier, path[at + marker.len()..].to_owned()));
        }
    }
    // Unit files that packages keep elsewhere: by their name, and a
    // drop-in by its directory too.
    let p = Path::new(path);
    let file = p.file_name()?.to_str()?;
    let parent = p.parent()?.file_name()?.to_str()?;
    Some((false, tier, if parent.ends_with(".d") { format!("{parent}/{file}") } else { file.to_owned() }))
}

/// The unit to load for a file at `rel`: the unit file's own name, or the
/// unit of the `.d` directory of a drop-in or of the dependency directory
/// of a link. A template becomes an instance.
fn corpus_unit(rel: &str) -> Option<String> {
    let mut parts = rel.split('/');
    let (first, second, third) = (parts.next()?, parts.next(), parts.next());
    let mut name = match (second, third) {
        (None, _) => first.to_owned(),
        (Some(file), None) if file.ends_with(".conf") => first.strip_suffix(".d")?.to_owned(),
        (Some(_), None) => dependency_dir(rel)?.to_owned(),
        _ => return None,
    };
    if let Some(at) = name.find("@.") {
        name.insert_str(at + 1, "some-inst\\x2dance");
    }
    sd_unit_file::name::is_valid(&name, sd_unit_file::name::NameFlags::PLAIN | sd_unit_file::name::NameFlags::INSTANCE)
        .then_some(name)
}

/// The unit whose `.wants`, `.requires` or `.upholds` directory `rel` is
/// an entry of.
fn dependency_dir(rel: &str) -> Option<&str> {
    let (dir, entry) = rel.split_once('/')?;
    if entry.contains('/') {
        return None;
    }
    [".wants", ".requires", ".upholds"].iter().find_map(|s| dir.strip_suffix(s))
}

/// What marks a symlink among the blobs of a world, before its target.
const LINK: &str = "link:";

/// The files of one unit: directory, path below it, and the blob, the
/// target of a link after `LINK`, or nothing for a mask.
type UnitFilesOf = Vec<(String, String, Option<String>)>;

/// One world of the corpus: the files of one release of one distribution
/// for one kind of manager directory, laid out as "etc" and "lib".
#[derive(Default)]
struct CorpusWorld {
    /// (tier, path below it) to the blob, or `None` for a symlink to `/dev/null`.
    files: BTreeMap<(String, String), Option<String>>,
}

#[test]
fn matches_upstream_on_corpus_units() {
    let Some(tools) = tools() else {
        return;
    };
    let Some(corpus) = corpus_dir() else {
        eprintln!("SD_CORPUS not set and no corpus/ in the repository, not loading the units of a corpus");
        return;
    };
    let provenance = std::fs::read_to_string(corpus.join("provenance.jsonl")).unwrap();

    // Lay the corpus out as worlds. Two packages of one release may ship
    // the same path with different contents; the later one opens another
    // world.
    let mut worlds: BTreeMap<(String, String, bool, usize), CorpusWorld> = BTreeMap::new();
    let (mut rows, mut aliases, mut enablement) = (0usize, 0usize, 0usize);
    for line in provenance.lines() {
        let (Some(source), Some(release), Some(path), Some(kind)) =
            (json_field(line, "source"), json_field(line, "release"), json_field(line, "path"), json_field(line, "type"))
        else {
            continue;
        };
        let Some((user, tier, rel)) = corpus_place(path) else {
            continue;
        };
        let content = match kind {
            "file" => Some(json_field(line, "sha256").unwrap().to_owned()),
            // A mask.
            "symlink" if json_field(line, "target") == Some("/dev/null") && !rel.contains('/') => None,
            // Enablement that a package ships (foo.target.wants/): the
            // link as it is, wherever it leads in this layout.
            "symlink" if dependency_dir(&rel).is_some() => {
                enablement += 1;
                Some(format!("{LINK}{}", json_field(line, "target").unwrap()))
            }
            // The other symlinks are aliases, which is the state of an
            // installation rather than what a unit file says.
            _ => {
                aliases += 1;
                continue;
            }
        };
        rows += 1;
        for n in 0.. {
            let world = worlds.entry((source.to_owned(), release.to_owned(), user, n)).or_default();
            let key = (tier.to_owned(), rel.clone());
            match world.files.get(&key) {
                Some(existing) if *existing != content => continue,
                _ => {
                    world.files.insert(key, content);
                    break;
                }
            }
        }
    }

    // The units of each world, without those another world has already
    // with the same files.
    let scratch = Scratch::new("corpus");
    struct Job {
        world: World,
        names: Vec<Vec<u8>>,
    }
    let mut jobs: Vec<Job> = Vec::new();
    let mut seen: BTreeSet<(bool, String, UnitFilesOf)> = BTreeSet::new();
    let mut duplicates = 0usize;
    for (n, ((_, _, user, _), cw)) in worlds.iter().enumerate() {
        let dir = scratch.dir.join(format!("c{n}"));
        let mut world = World::new(&dir);
        let unit_path = format!("{0}/etc:{0}/lib", world.units.display());
        world.env.insert("SYSTEMD_UNIT_PATH".to_owned(), unit_path.into_bytes());
        let mut units: BTreeMap<String, UnitFilesOf> = BTreeMap::new();
        for ((tier, rel), content) in &cw.files {
            let target = world.units.join(tier).join(rel);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            match content {
                Some(link) if link.starts_with(LINK) => std::os::unix::fs::symlink(&link[LINK.len()..], &target).unwrap(),
                Some(sha) => {
                    std::fs::copy(corpus.join("blobs").join(sha), &target).unwrap();
                }
                None => std::os::unix::fs::symlink("/dev/null", &target).unwrap(),
            }
            if let Some(unit) = corpus_unit(rel) {
                units.entry(unit).or_default().push((tier.clone(), rel.clone(), content.clone()));
            }
        }
        let mut names = Vec::new();
        for (unit, files) in units {
            if seen.insert((*user, unit.clone(), files)) {
                names.push(unit.into_bytes());
            } else {
                duplicates += 1;
            }
        }
        if let Ok(only) = std::env::var("SD_SETTINGS_ONLY") {
            names.retain(|n| lossy(n).contains(&only));
        }
        // A manager for every few hundred units, so that they spread over the threads.
        for chunk in names.chunks(250) {
            jobs.push(Job { world: World { units: world.units.clone(), env: world.env.clone() }, names: chunk.to_vec() });
        }
    }
    let units: usize = jobs.iter().map(|j| j.names.len()).sum();
    eprintln!(
        "corpus: {rows} unit files, drop-ins, masks and {enablement} enablement symlinks in {} worlds ({aliases} alias symlinks left out); {units} distinct units, {duplicates} repeats left out",
        worlds.len()
    );

    // Longest first, for an even load.
    jobs.sort_by_key(|j| std::cmp::Reverse(j.names.len()));
    let work: Vec<(&Job, Scope)> = jobs.iter().flat_map(|j| [(j, Scope::System), (j, Scope::User)]).collect();
    let total = std::sync::Mutex::new((Tally::default(), Tally::default()));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()).min(16);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some((job, scope)) = work.get(i) else {
                    break;
                };
                let tally = compare(&tools, &job.world, *scope, &job.names, None);
                let mut total = total.lock().unwrap();
                if *scope == Scope::System {
                    total.0.add(tally);
                } else {
                    total.1.add(tally);
                }
            });
        }
    });
    let (system, user) = total.into_inner().unwrap();
    eprintln!("corpus, system manager: upstream load states: {:?}", system.states);
    eprintln!("corpus, user manager: upstream load states: {:?}", user.states);
    let mut all = system;
    all.add(user);
    summary("corpus", &all);
    if std::env::var_os("SD_SETTINGS_ONLY").is_none() {
        assert!(all.keys.len() > 100, "too few covered settings in the corpus");
        assert!(all.properties > 100 * all.units, "too few properties compared");
    }
    report("cases", all.units, &all.failures, "systemd 263");
}
