// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the file-based `systemctl` verbs under `--root=`:
//! `enable`, `disable`, `reenable`, `link`, `revert`, `mask`, `unmask`,
//! `add-wants`, `add-requires`, `is-enabled`, `set-default` and
//! `get-default`.
//!
//! Each case builds a random tree of unit files below a root directory twice,
//! as two identical copies, then runs a short sequence of random verb + flag
//! combinations: v263's `systemctl --root=COPY_A …` on one, our own
//! `systemctl --root=COPY_B …` binary on the other, both with a cleared
//! environment. After every operation the two must agree on
//!   * standard output (the `is-enabled` state words, `get-default`'s name),
//!   * the lines that report a change or a failure on standard error,
//!   * the exit status, and
//!   * the whole on-disk tree afterwards — every file, directory and symlink,
//!     and each symlink's target.
//!
//! Only the change/notice lines on stderr are compared, as in
//! `sd-unit-file`'s `install_differential`: the warnings systemctl and the
//! unit-file parser log about the *contents* of the files (unknown keys,
//! specifier problems, name mangling) are content-dependent noise, counted
//! but not compared. The multi-line "no installation config" notice is
//! collapsed to one token first. Paths are compared with the root directory
//! replaced by `ROOT`, so the two copies' different locations do not matter.
//!
//! The install layer itself (`install::enable` and the rest, and the change
//! lines they produce) is compared against v263 by `install_differential`;
//! this test covers the systemctl glue on top: name mangling, options →
//! `install::Flags`, which stream each line goes to, the exit-status mapping
//! (notably `is-enabled`'s 0/1/4), and the set-default / get-default notes.
//!
//! Environment:
//! - `SD_ORACLE_SYSTEMCTL`: `systemctl` of v263. Skipped when unset (or with
//!   `SD_ORACLE_SKIP=1`).
//! - `SD_ORACLE_CASES`: generated cases (default 2500).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_SYSTEMCTL_KEEP=1`: keep the trees.
//!
//! `planted_bugs_are_noticed` perturbs our side in known ways and fails
//! unless each shows up as a difference.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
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
    fn chance(&mut self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }
}

fn parallel<T: Sync>(work: &[T], check: impl Fn(&T) -> Vec<String> + Sync) -> Vec<String> {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()).min(16);
    let chunk = work.len().div_ceil(threads).max(1);
    std::thread::scope(|s| {
        let handles: Vec<_> = work
            .chunks(chunk)
            .map(|part| {
                let check = &check;
                s.spawn(move || part.iter().flat_map(check).collect::<Vec<_>>())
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

// ---------- oracle / our binary ----------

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
        let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(2500);
        let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
        let out = Command::new(&bin).arg("--version").env_clear().output();
        let version = out
            .ok()
            .and_then(|o| String::from_utf8_lossy(&o.stdout).lines().next().map(str::to_owned))
            .unwrap_or_default();
        eprintln!("oracle: {bin}: {version}");
        Some(Oracle { bin, version, cases, seed })
    }
}

/// Our own `systemctl`, built by cargo for this crate.
fn ours_bin() -> &'static str {
    env!("CARGO_BIN_EXE_systemctl")
}

fn run(bin: &str, root: &Path, op: &Op) -> (Vec<u8>, Vec<u8>, i32) {
    let mut cmd = Command::new(bin);
    cmd.env_clear();
    cmd.arg("--root").arg(root);
    if op.global {
        cmd.arg("--global");
    }
    if op.runtime {
        cmd.arg("--runtime");
    }
    if op.force {
        cmd.arg("--force");
    }
    if op.quiet {
        cmd.arg("--quiet");
    }
    if op.no_reload {
        cmd.arg("--no-reload");
    }
    cmd.arg(op.verb).arg("--");
    for a in &op.args {
        cmd.arg(a);
    }
    let out = cmd.output().unwrap_or_else(|e| panic!("cannot run {bin}: {e}"));
    (out.stdout, out.stderr, out.status.code().unwrap_or(-1))
}

// ---------- unit-file world ----------

/// The pool the file names, `[Install]` targets and aliases are drawn from,
/// so symlinks and files meet.
const NAMES: &[&str] = &[
    "a.service",
    "b.service",
    "c.socket",
    "d.target",
    "svc.service",
    "al.service",
    "tmpl@.service",
    "tmpl@one.service",
    "multi-user.target",
    "graphical.target",
    "default.target",
];

const WANTED_TARGETS: &[&str] = &["multi-user.target", "graphical.target", "ghost.target", "d.target"];
const ALIASES: &[&str] = &["al.service", "alias2.service", "b.service"];
const ALSO: &[&str] = &["b.service", "c.socket", "svc.service"];

fn scope_dirs(global: bool) -> [&'static str; 3] {
    if global {
        ["etc/systemd/user", "run/systemd/user", "usr/lib/systemd/user"]
    } else {
        ["etc/systemd/system", "run/systemd/system", "usr/lib/systemd/system"]
    }
}

fn vendor_dir(global: bool) -> &'static str {
    if global {
        "usr/lib/systemd/user"
    } else {
        "usr/lib/systemd/system"
    }
}

fn config_dir(global: bool) -> &'static str {
    if global {
        "etc/systemd/user"
    } else {
        "etc/systemd/system"
    }
}

fn gen_install(rng: &mut Rng, name: &str) -> String {
    let mut s = String::new();
    s.push_str("[Unit]\nDescription=x\n");
    if !name.ends_with(".target") && !name.ends_with(".socket") {
        s.push_str("[Service]\nExecStart=/bin/true\n");
    }
    match rng.below(10) {
        0 | 1 => {} // no [Install]: static
        2 => s.push_str("[Install]\n"),
        _ => {
            s.push_str("[Install]\n");
            for _ in 0..1 + rng.below(3) {
                match rng.below(8) {
                    0..=3 => {
                        let key = rng.pick(&["WantedBy", "WantedBy", "RequiredBy", "UpheldBy"]);
                        let _ = writeln!(s, "{key}={}", rng.pick(WANTED_TARGETS));
                    }
                    4 | 5 => {
                        let _ = writeln!(s, "Alias={}", rng.pick(ALIASES));
                    }
                    6 => {
                        let _ = writeln!(s, "Also={}", rng.pick(ALSO));
                    }
                    _ => {
                        if name.contains('@') {
                            let _ = writeln!(s, "DefaultInstance={}", rng.pick(&["one", "two", ""]));
                        } else {
                            let _ = writeln!(s, "WantedBy=multi-user.target");
                        }
                    }
                }
            }
        }
    }
    s
}

/// A plan of files/symlinks to materialize into both copies identically.
enum Entry {
    File { path: String, contents: String },
    Symlink { path: String, target: String },
}

fn gen_world(rng: &mut Rng, global: bool) -> Vec<Entry> {
    let mut out = Vec::new();
    let vendor = vendor_dir(global);
    let config = config_dir(global);
    let dirs = scope_dirs(global);

    // A pool of real unit files, mostly in the vendor directory.
    for _ in 0..4 + rng.below(8) {
        let name = *rng.pick(NAMES);
        if name == "default.target" {
            continue;
        }
        let dir = if rng.chance(3) { *rng.pick(&dirs) } else { vendor };
        out.push(Entry::File { path: format!("{dir}/{name}"), contents: gen_install(rng, name) });
    }

    // A unit file outside the search path, for `link`.
    if rng.chance(2) {
        let name = *rng.pick(&["ext.service", "svc.service", "lnk.target"]);
        out.push(Entry::File { path: format!("opt/{name}"), contents: gen_install(rng, name) });
    }

    // Some masks in the config directory.
    for _ in 0..rng.below(2) {
        let name = *rng.pick(NAMES);
        out.push(Entry::Symlink { path: format!("{config}/{name}"), target: "/dev/null".to_owned() });
    }

    // An alias symlink in the config directory.
    if rng.chance(3) {
        let real = *rng.pick(&["a.service", "svc.service", "b.service"]);
        out.push(Entry::Symlink { path: format!("{config}/alias3.service"), target: format!("/{vendor}/{real}") });
    }

    // A pre-existing enablement symlink in a .wants directory.
    if rng.chance(2) {
        let tgt = *rng.pick(&["multi-user.target", "graphical.target"]);
        let real = *rng.pick(&["a.service", "svc.service", "b.service"]);
        out.push(Entry::Symlink { path: format!("{config}/{tgt}.wants/{real}"), target: format!("/{vendor}/{real}") });
    }

    // Sometimes a default.target symlink already set.
    if rng.chance(2) {
        let tgt = *rng.pick(&["multi-user.target", "graphical.target"]);
        out.push(Entry::Symlink { path: format!("{config}/default.target"), target: format!("/{vendor}/{tgt}") });
    }

    out
}

fn materialize(root: &Path, plan: &[Entry]) {
    for e in plan {
        match e {
            Entry::File { path, contents } => {
                let full = root.join(path);
                if full.symlink_metadata().is_ok() {
                    continue;
                }
                if let Some(parent) = full.parent() {
                    std::fs::create_dir_all(parent).unwrap();
                }
                std::fs::write(&full, contents).unwrap();
            }
            Entry::Symlink { path, target } => {
                let full = root.join(path);
                if full.symlink_metadata().is_ok() {
                    continue;
                }
                if let Some(parent) = full.parent() {
                    std::fs::create_dir_all(parent).unwrap();
                }
                std::os::unix::fs::symlink(target, &full).unwrap();
            }
        }
    }
}

// ---------- operations ----------

struct Op {
    verb: &'static str,
    args: Vec<String>,
    global: bool,
    runtime: bool,
    force: bool,
    quiet: bool,
    no_reload: bool,
}

const UNIT_VERBS: &[&str] =
    &["enable", "disable", "reenable", "revert", "mask", "unmask", "is-enabled"];

/// A unit name as a user might type it: the full name, or without a suffix so
/// mangling adds `.service`, or a template/instance.
fn gen_unit_arg(rng: &mut Rng) -> String {
    match rng.below(10) {
        0 => "a".to_owned(),
        1 => "svc".to_owned(),
        2 => "ghost".to_owned(),
        3 => "tmpl@one.service".to_owned(),
        4 => "tmpl@.service".to_owned(),
        5 => "nosuch.service".to_owned(),
        _ => (*rng.pick(NAMES)).to_owned(),
    }
}

fn gen_op(rng: &mut Rng, global: bool) -> Op {
    let verb = *rng.pick(&[
        "enable",
        "disable",
        "reenable",
        "link",
        "revert",
        "mask",
        "unmask",
        "add-wants",
        "add-requires",
        "is-enabled",
        "set-default",
        "get-default",
    ]);
    let args: Vec<String> = match verb {
        "link" => {
            let name = *rng.pick(&["ext.service", "svc.service", "lnk.target", "a.service"]);
            // An absolute path (interpreted under --root). Some are inside the
            // search path (→ already-in-hierarchy error), some in /opt.
            let dir = *rng.pick(&["opt", vendor_dir(global), "srv"]);
            vec![format!("/{dir}/{name}")]
        }
        "add-wants" | "add-requires" => {
            let target = *rng.pick(&["multi-user.target", "graphical.target", "ghost.target"]);
            let mut v = vec![target.to_owned()];
            for _ in 0..1 + rng.below(2) {
                v.push(gen_unit_arg(rng));
            }
            v
        }
        "set-default" => {
            vec![(*rng.pick(&["multi-user.target", "graphical.target", "ghost.target", "svc.service"])).to_owned()]
        }
        "get-default" => Vec::new(),
        // the per-unit verbs
        _ => {
            let n = 1 + rng.below(2);
            (0..n).map(|_| gen_unit_arg(rng)).collect()
        }
    };
    let _ = UNIT_VERBS; // documents which verbs take plain unit operands
    Op {
        verb,
        args,
        global,
        runtime: rng.chance(2),
        force: rng.chance(2),
        quiet: rng.chance(4),
        no_reload: rng.chance(3),
    }
}

// ---------- comparison ----------

/// The exact "no installation config" notice, collapsed to a token before
/// the line filter so it is compared as one unit.
const NOTICE_TEXT: &str = "The unit files have no installation config (WantedBy=, RequiredBy=, UpheldBy=,\n\
Also=, or Alias= settings in the [Install] section, and DefaultInstance= for\n\
template units). This means they are not meant to be enabled or disabled using systemctl.\n \n\
Possible reasons for having these kinds of units are:\n\
\u{2022} A unit may be statically enabled by being symlinked from another unit's\n  .wants/, .requires/, or .upholds/ directory.\n\
\u{2022} A unit's purpose may be to act as a helper for some other unit which has\n  a requirement dependency on it.\n\
\u{2022} A unit may be started when needed via activation (socket, path, timer,\n  D-Bus, udev, scripted systemctl call, ...).\n\
\u{2022} In case of template units, the unit is meant to be enabled with some\n  instance name specified.\n";
const NOTICE_TOKEN: &str = "<<NO-INSTALL-NOTICE>>";

/// Whether a stderr line reports a change, a change failure, or one of the
/// notices the glue prints — the lines worth comparing. Everything else
/// (mangling and unit-file content warnings) is counted, not compared.
fn is_change_line(l: &str) -> bool {
    const PREFIXES: &[&str] = &[
        "Created symlink '",
        "Removed '",
        "Masked dependency '",
        "Unmasked dependency '",
        "Unit ",
        "Failed to enable auxiliary unit ",
        "Failed to get default target",
        "Failed to get unit file state for ",
        "Note: \"",
        NOTICE_TOKEN,
    ];
    if PREFIXES.iter().any(|p| l.starts_with(p)) {
        return true;
    }
    // changes_dump's error lines: "Failed to <verb> unit…".
    l.starts_with("Failed to ") && (l.contains(" unit:") || l.contains(" unit ") || l.contains(" units:"))
}

/// The comparable form of one run: sorted change lines, the stdout lines, and
/// the exit status. Paths have the root replaced by `ROOT`.
fn canonical(root: &Path, out: (Vec<u8>, Vec<u8>, i32)) -> (Vec<String>, i32, usize) {
    let (stdout, stderr, code) = out;
    let root_s = root.to_string_lossy().into_owned();
    let neutral = |s: &str| s.replace(&root_s, "ROOT");

    let stderr = String::from_utf8_lossy(&stderr).replace(NOTICE_TEXT, &format!("{NOTICE_TOKEN}\n"));
    let total = stderr.lines().count();
    let mut lines: Vec<String> = stderr.lines().filter(|l| is_change_line(l)).map(neutral).collect();
    let compared = lines.len();
    for l in String::from_utf8_lossy(&stdout).lines() {
        lines.push(format!("stdout: {}", neutral(l)));
    }
    lines.sort();
    (lines, code, total - compared)
}

/// The whole tree below `root`: every path (root-relative) mapped to what it
/// is — a directory, a file, or a symlink with its target (root neutralized).
fn tree(root: &Path) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let root_s = root.to_string_lossy().into_owned();
    let mut todo = vec![root.to_path_buf()];
    while let Some(dir) = todo.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            let rel = path.strip_prefix(root).unwrap_or(&path).to_string_lossy().into_owned();
            let meta = match path.symlink_metadata() {
                Ok(m) => m,
                Err(_) => continue,
            };
            if meta.is_symlink() {
                let target = std::fs::read_link(&path).unwrap_or_default().to_string_lossy().replace(&root_s, "ROOT");
                map.insert(rel, format!("symlink -> {target}"));
            } else if meta.is_dir() {
                map.insert(rel, "dir".to_owned());
                todo.push(path);
            } else {
                map.insert(rel, "file".to_owned());
            }
        }
    }
    map
}

// ---------- scratch ----------

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        if std::env::var_os("SD_SYSTEMCTL_KEEP").is_none() {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}
impl Scratch {
    fn new(w: usize) -> Scratch {
        let dir = std::env::temp_dir().join(format!("sdox-{}-sctl-{w}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Scratch(dir.canonicalize().unwrap())
    }
}

// ---------- the test ----------

fn one_case(oracle: &Oracle, w: usize) -> Vec<String> {
    let mut rng = Rng(oracle.seed ^ (w as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let global = w % 2 == 1;
    let scratch = Scratch::new(w);
    let root_a = scratch.0.join("a");
    let root_b = scratch.0.join("b");
    std::fs::create_dir_all(&root_a).unwrap();
    std::fs::create_dir_all(&root_b).unwrap();

    let plan = gen_world(&mut rng, global);
    materialize(&root_a, &plan);
    materialize(&root_b, &plan);

    let mut failures = Vec::new();
    for _ in 0..1 + rng.below(4) {
        let op = gen_op(&mut rng, global);

        let a = canonical(&root_a, run(&oracle.bin, &root_a, &op));
        let b = canonical(&root_b, run(ours_bin(), &root_b, &op));
        let ta = tree(&root_a);
        let tb = tree(&root_b);

        if differs(&a, &ta, &b, &tb) {
            let mut msg = String::new();
            let _ = write!(msg, "case w={w} scope={} op: {} {:?}", if global { "global" } else { "system" }, op.verb, op.args);
            let _ = write!(
                msg,
                " [runtime={} force={} quiet={} no_reload={}]",
                op.runtime, op.force, op.quiet, op.no_reload
            );
            if a.1 != b.1 {
                let _ = write!(msg, "\n  exit: oracle={} ours={}", a.1, b.1);
            }
            if a.0 != b.0 {
                let _ = write!(msg, "\n  oracle out: {:?}\n  ours   out: {:?}", a.0, b.0);
            }
            if ta != tb {
                let only_a: Vec<_> = ta.iter().filter(|(k, v)| tb.get(*k) != Some(v)).collect();
                let only_b: Vec<_> = tb.iter().filter(|(k, v)| ta.get(*k) != Some(v)).collect();
                let _ = write!(msg, "\n  tree oracle-only: {only_a:?}\n  tree ours-only:   {only_b:?}");
            }
            failures.push(msg);
            break; // the trees have diverged; later ops are not meaningful
        }
    }
    failures
}

#[test]
fn matches_upstream_on_file_verbs() {
    let Some(oracle) = Oracle::from_env() else { return };
    let work: Vec<usize> = (0..oracle.cases).collect();
    let failures = parallel(&work, |w| one_case(&oracle, *w));
    report("cases", oracle.cases, &failures, &oracle.version);
}

/// The difference predicate the main test uses: a case fails iff this is
/// true for the oracle vs our side.
fn differs(
    a: &(Vec<String>, i32, usize),
    ta: &BTreeMap<String, String>,
    b: &(Vec<String>, i32, usize),
    tb: &BTreeMap<String, String>,
) -> bool {
    a.0 != b.0 || a.1 != b.1 || ta != tb
}

/// Change one thing about our side at a time, and confirm the comparison
/// flags it — so the main test is not vacuous. Each mutation stands in for a
/// class of real bug: a missing/extra output line, a wrong stream, a wrong
/// exit status, a missing/renamed symlink, a wrong symlink target.
#[test]
fn planted_bugs_are_noticed() {
    let Some(oracle) = Oracle::from_env() else { return };
    let scratch = Scratch::new(usize::MAX);

    let plan = vec![
        Entry::File {
            path: "usr/lib/systemd/system/svc.service".to_owned(),
            contents: "[Unit]\nDescription=x\n[Service]\nExecStart=/bin/true\n[Install]\nWantedBy=multi-user.target\nAlias=al.service\n".to_owned(),
        },
        Entry::File {
            path: "usr/lib/systemd/system/graphical.target".to_owned(),
            contents: "[Unit]\nDescription=g\n".to_owned(),
        },
        Entry::File {
            path: "usr/lib/systemd/system/stat.service".to_owned(),
            contents: "[Unit]\nDescription=s\n[Service]\nExecStart=/bin/true\n".to_owned(),
        },
    ];

    // Mutations of our side. Each returns a label and whether it applied; an
    // unapplicable mutation (e.g. no line to drop) is skipped, not counted.
    #[allow(clippy::type_complexity)]
    let line_mutations: &[(&str, &dyn Fn(&mut (Vec<String>, i32, usize)) -> bool)] = &[
        ("drop an output line", &|c| c.0.pop().is_some()),
        ("add a spurious line", &|c| {
            c.0.push("stdout: spurious".to_owned());
            c.0.sort();
            true
        }),
        ("alter the exit status", &|c| {
            c.1 += 1;
            true
        }),
        ("corrupt a line", &|c| {
            if let Some(first) = c.0.first_mut() {
                first.push('X');
                true
            } else {
                false
            }
        }),
    ];
    #[allow(clippy::type_complexity)]
    let tree_mutations: &[(&str, &dyn Fn(&mut BTreeMap<String, String>) -> bool)] = &[
        ("drop a tree entry", &|t| {
            let k = t.keys().next().cloned();
            k.map(|k| t.remove(&k).is_some()).unwrap_or(false)
        }),
        ("change a symlink target", &|t| {
            if let Some((_, v)) = t.iter_mut().find(|(_, v)| v.starts_with("symlink")) {
                *v = "symlink -> /wrong".to_owned();
                true
            } else {
                false
            }
        }),
        ("add a tree entry", &|t| {
            t.insert("etc/systemd/system/planted.link".to_owned(), "symlink -> /dev/null".to_owned());
            true
        }),
    ];

    // Operations chosen to produce output/trees on each path.
    let ops: &[(&str, Vec<&str>)] = &[
        ("enable", vec!["svc.service"]),
        ("mask", vec!["stat.service"]),
        ("is-enabled", vec!["nosuch.service"]),
        ("is-enabled", vec!["stat.service"]),
        ("get-default", vec![]),
        ("set-default", vec!["graphical.target"]),
    ];

    let mut failures = Vec::new();
    for (verb, args) in ops {
        let tag = format!("{verb}-{}", args.join("_"));
        let root_a = scratch.0.join(format!("a-{tag}"));
        let root_b = scratch.0.join(format!("b-{tag}"));
        std::fs::create_dir_all(&root_a).unwrap();
        std::fs::create_dir_all(&root_b).unwrap();
        materialize(&root_a, &plan);
        materialize(&root_b, &plan);
        let op = Op {
            verb,
            args: args.iter().map(|s| (*s).to_owned()).collect(),
            global: false,
            runtime: false,
            force: false,
            quiet: false,
            no_reload: false,
        };
        let base_a = canonical(&root_a, run(&oracle.bin, &root_a, &op));
        let base_b = canonical(&root_b, run(ours_bin(), &root_b, &op));
        let ta = tree(&root_a);
        let tb = tree(&root_b);

        // Baseline: unmutated, we must agree with the oracle.
        if differs(&base_a, &ta, &base_b, &tb) {
            failures.push(format!("baseline mismatch for {tag}: {base_a:?}/{ta:?} vs {base_b:?}/{tb:?}"));
            continue;
        }

        for (name, mutate) in line_mutations {
            let mut m = base_b.clone();
            if mutate(&mut m) && !differs(&base_a, &ta, &m, &tb) {
                failures.push(format!("{tag}: mutation '{name}' went unnoticed"));
            }
        }
        for (name, mutate) in tree_mutations {
            let mut mt = tb.clone();
            if mutate(&mut mt) && !differs(&base_a, &ta, &base_b, &mt) {
                failures.push(format!("{tag}: tree mutation '{name}' went unnoticed"));
            }
        }
    }

    assert!(failures.is_empty(), "planted bugs: {failures:?}");
}
