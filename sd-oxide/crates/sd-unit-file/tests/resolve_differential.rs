// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for unit file resolution, against three upstream
//! tools that reach it without a running manager:
//!
//! - `systemd-analyze unit-paths [--user|--global]`: `lookup_paths_init()`,
//!   under generated environments (`SYSTEMD_UNIT_PATH`, `HOME` and the XDG
//!   variables);
//! - `systemd-analyze unit-files`: `unit_file_build_name_map()`, both maps,
//!   over generated directory trees;
//! - `systemctl cat NAME`: `unit_file_find_fragment()` and
//!   `unit_file_find_dropin_paths()`, the unit file and the drop-ins in the
//!   order they apply, over the same trees.
//!
//! The trees hold plain units, templates and instances, alias symlinks that
//! are valid and that are not, chains and loops of them, linked unit files,
//! masks, and drop-in directories for names, templates, dash prefixes and
//! unit types, spread over three search directories so that they override
//! each other. The trees are passed in `SYSTEMD_UNIT_PATH`: `systemctl cat`
//! refuses `--root=`, so the root prefix is not compared.
//!
//! Upstream walks the names of a unit in hash table order, which differs
//! from run to run. Where two names of one unit both have a drop-in with the
//! same file name, the winner is random there. So a tree with aliases gets
//! drop-in file names that are distinct per directory name. In the other
//! trees a unit still has two names when it is an instance whose unit file
//! is its template (`systemctl cat` counts the template's name too); for
//! those, the unit file and the drop-in file names are compared, but not
//! which directory each drop-in comes from.
//!
//! Environment: `SD_ORACLE_ANALYZE` and `SD_ORACLE_SYSTEMCTL`, the v263
//! `systemd-analyze` and `systemctl`; a test is skipped when its variable is
//! unset. `SD_ORACLE_CASES` (default 400) and `SD_ORACLE_SEED` as for the
//! other differential tests, and `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::resolve::{Scope, Target};
use sd_unit_file::{LookupPaths, UnitFiles};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Settings {
    cases: usize,
    seed: u64,
}

/// The oracle named by `var`, with its version, or `None` to skip.
fn oracle(var: &str) -> Option<(String, String, Settings)> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against upstream");
        return None;
    }
    let Ok(bin) = std::env::var(var) else {
        eprintln!("{var} not set, not comparing against upstream");
        return None;
    };
    let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let out = Command::new(&bin).arg("--version").output().unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
    let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {bin}: {version}");
    Some((bin, version, Settings { cases, seed }))
}

fn lossy(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

// ---------------------------------------------------------------------------
// Search paths.
// ---------------------------------------------------------------------------

const UNIT_PATHS: &[&str] = &[
    "",
    ":",
    "::",
    ":/a",
    "/a::/b",
    "/a",
    "/a:",
    "/a:/b",
    "/a:/b:",
    "/a:/a:/b:/a",
    "/a//b/./c/:/a/b/c",
    "/../x:/y/..",
    "rel:other/dir",
    "rel:",
    "./rel/",
    "/etc/systemd/system:",
    "/usr/lib/systemd/user:/etc/systemd/user:",
    "/a\\:b:/c",
    "/a\\b",
    "/a\\\\b:",
    "/a\\",
    "/a:\\",
    "/with space:/tab\there",
    "/a/:",
];

const DIRS: &[&str] = &[
    "",
    "/h",
    "/home/u",
    "/home//u/",
    "/home/u/.",
    "/home/../u",
    "rel",
    "./rel",
    "/x y",
    "/",
    "//",
    "/run/user/1000",
    "/run/user/1000/",
];

const DIR_LISTS: &[&str] = &[
    "",
    ":",
    "/etc/xdg",
    "/etc/xdg:/opt/etc",
    "/a::/b:",
    "rel:/abs",
    "/usr/local/share:/usr/share",
    "/usr/share:/usr/share",
    "/a\\:b",
    "/a\\",
    "/a//b/",
];

#[derive(Debug)]
struct EnvCase {
    scope: Scope,
    vars: Vec<(&'static str, String)>,
}

fn gen_env(rng: &mut Rng) -> EnvCase {
    let scope = match rng.below(5) {
        0 => Scope::System,
        1 => Scope::Global,
        _ => Scope::User,
    };
    let mut vars = Vec::new();
    if rng.below(3) == 0 {
        vars.push(("SYSTEMD_UNIT_PATH", rng.pick(UNIT_PATHS).to_owned()));
    }
    // $HOME is usually there; a missing one makes upstream ask the user
    // database, which works here too.
    if rng.below(8) != 0 {
        vars.push(("HOME", if rng.below(3) == 0 { rng.pick(DIRS).to_owned() } else { "/home/u".to_owned() }));
    }
    for var in ["XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_RUNTIME_DIR"] {
        if rng.below(2) == 0 {
            vars.push((var, rng.pick(DIRS).to_owned()));
        }
    }
    for var in ["XDG_CONFIG_DIRS", "XDG_DATA_DIRS"] {
        if rng.below(3) == 0 {
            vars.push((var, rng.pick(DIR_LISTS).to_owned()));
        }
    }
    EnvCase { scope, vars }
}

fn scope_flag(scope: Scope) -> &'static str {
    match scope {
        Scope::System => "--system",
        Scope::Global => "--global",
        Scope::User => "--user",
    }
}

#[test]
fn unit_paths_match_systemd_analyze() {
    let Some((bin, version, settings)) = oracle("SD_ORACLE_ANALYZE") else {
        return;
    };
    let mut rng = Rng(settings.seed | 1);
    let mut work: Vec<EnvCase> = Vec::new();
    // Each scope with nothing set but $HOME, then generated environments.
    for scope in [Scope::System, Scope::Global, Scope::User] {
        work.push(EnvCase { scope, vars: vec![("HOME", "/home/u".to_owned())] });
        work.push(EnvCase { scope, vars: Vec::new() });
    }
    for p in UNIT_PATHS {
        for scope in [Scope::System, Scope::User] {
            work.push(EnvCase {
                scope,
                vars: vec![("HOME", "/home/u".to_owned()), ("SYSTEMD_UNIT_PATH", (*p).to_owned())],
            });
        }
    }
    while work.len() < settings.cases {
        work.push(gen_env(&mut rng));
    }

    let failures = parallel(&work, |case| {
        let out = Command::new(&bin)
            .args(["unit-paths", scope_flag(case.scope)])
            .env_clear()
            .envs(case.vars.iter().map(|(k, v)| (k, v)))
            .output()
            .unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
        let theirs: Option<Vec<String>> =
            out.status.success().then(|| String::from_utf8_lossy(&out.stdout).lines().map(str::to_owned).collect());

        let getenv = |name: &str| case.vars.iter().find(|(k, _)| *k == name).map(|(_, v)| v.clone().into_bytes());
        let ours: Option<Vec<String>> = LookupPaths::input_with(case.scope, None, getenv)
            .ok()
            .and_then(|input| LookupPaths::new(&input).ok())
            .map(|lp| lp.search_path.iter().map(|p| lossy(p)).collect());

        (theirs != ours).then(|| format!("{case:?}\n    upstream: {theirs:?}\n    ours:     {ours:?}"))
    });
    report("cases", work.len(), &failures, &version);
}

// ---------------------------------------------------------------------------
// Unit files and drop-ins.
// ---------------------------------------------------------------------------

const PREFIXES: &[&str] = &["a", "b", "a-b", "a-b-c", "a-", "-a", "a--b", "x.y", "foo"];
const TYPES: &[&str] = &["service", "service", "service", "socket", "target", "timer", "mount", "slice", "path"];
const INSTANCES: &[&str] = &["i", "i-j", "x@y", "1"];
const CONF_NAMES: &[&str] = &["10-x.conf", "20-y.conf", "50-z.conf", "90-last.conf", "A.conf", "a.conf"];
const DECOYS: &[&str] = &[".hidden.conf", "note.txt", "x.conf~", "10-x.conf.bak", "conf"];

struct Tree {
    root: PathBuf,
    /// The search directories, most important first.
    dirs: Vec<PathBuf>,
    /// The names to ask for.
    queries: BTreeSet<String>,
    /// Drop-in file names are distinct per directory name.
    tagged: bool,
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn gen_name(rng: &mut Rng) -> String {
    let prefix = rng.pick(PREFIXES);
    let ty = rng.pick(TYPES);
    match rng.below(6) {
        0 => format!("{prefix}@.{ty}"),
        1 => format!("{prefix}@{}.{ty}", rng.pick(INSTANCES)),
        _ => format!("{prefix}.{ty}"),
    }
}

/// The directory names upstream looks for drop-ins of `name` in, plus some
/// that it does not.
fn dropin_dir_names(rng: &mut Rng, name: &str) -> Vec<String> {
    let mut out = vec![format!("{name}.d")];
    let (head, ty) = name.rsplit_once('.').unwrap();
    if let Some((prefix, _)) = head.split_once('@') {
        out.push(format!("{prefix}@.{ty}.d"));
    }
    let prefix = head.split('@').next().unwrap();
    for (i, _) in prefix.match_indices('-') {
        let p = &prefix[..=i];
        out.push(format!("{p}.{ty}.d"));
        out.push(format!("{p}@.{ty}.d"));
    }
    out.push(format!("{ty}.d"));
    out.push(format!("{name}.wants"));
    let n = 1 + rng.below(3);
    (0..n).map(|_| out[rng.below(out.len())].clone()).collect()
}

fn gen_tree(n: usize, rng: &mut Rng) -> Tree {
    let root = std::env::temp_dir().join(format!("sd-oxide-resolve-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let mut dirs: Vec<PathBuf> = ["etc/systemd/system", "run/systemd/system", "usr/lib/systemd/system"]
        .iter()
        .map(|d| root.join(d))
        .collect();
    for d in &dirs {
        fs::create_dir_all(d).unwrap();
    }
    fs::create_dir_all(root.join("opt")).unwrap();
    // Sometimes a search directory that is a symlink to another one, or one
    // that does not exist.
    match rng.below(6) {
        0 => {
            std::os::unix::fs::symlink("usr/lib/systemd/system", root.join("link")).unwrap();
            dirs.insert(rng.below(4), root.join("link"));
        }
        1 => dirs.insert(rng.below(4), root.join("missing")),
        _ => {}
    }

    // A tree has either aliases or drop-in file names shared between
    // directories of different names, not both: see the top of this file.
    let aliases = rng.below(2) == 0;
    let names: Vec<String> = (0..3 + rng.below(6)).map(|_| gen_name(rng)).collect();
    let mut queries: BTreeSet<String> = names.iter().cloned().collect();
    let pick_dir = |rng: &mut Rng| ["etc/systemd/system", "run/systemd/system", "usr/lib/systemd/system"][rng.below(3)];

    for name in &names {
        for _ in 0..1 + rng.below(2) {
            let dir = root.join(pick_dir(rng));
            let file = dir.join(name);
            if file.symlink_metadata().is_ok() {
                continue;
            }
            // What an alias points to: half the time a name that the
            // rules allow (same type, same kind, for an instance the same
            // instance or the template), else any of the names.
            let compatible = {
                let (head, ty) = name.rsplit_once('.').unwrap();
                let prefix = rng.pick(PREFIXES);
                match head.split_once('@') {
                    None => format!("{prefix}.{ty}"),
                    Some((_, "")) => format!("{prefix}@.{ty}"),
                    Some((_, instance)) if rng.below(2) == 0 => format!("{prefix}@{instance}.{ty}"),
                    Some(_) => format!("{prefix}@.{ty}"),
                }
            };
            let other = if rng.below(2) == 0 { &compatible } else { &names[rng.below(names.len())] };
            if aliases && rng.below(4) != 0 {
                let target = root.join(pick_dir(rng)).join(other);
                if target.symlink_metadata().is_err() {
                    fs::write(&target, "[Unit]\n").unwrap();
                }
            }
            if aliases {
                queries.insert(other.clone());
            }
            if file.symlink_metadata().is_ok() {
                continue;
            }
            let kind = rng.below(if aliases { 16 } else { 8 });
            match kind {
                0..=3 => fs::write(&file, "[Unit]\nDescription=x\n").unwrap(),
                4 => fs::write(&file, "").unwrap(),
                5 => std::os::unix::fs::symlink("/dev/null", &file).unwrap(),
                6 => {
                    // A linked unit file, present or dangling.
                    let target = root.join("opt").join(name);
                    if rng.below(3) != 0 {
                        fs::write(&target, "[Unit]\n").unwrap();
                    }
                    std::os::unix::fs::symlink(&target, &file).unwrap();
                }
                7 => {
                    // A link out of the search path by a relative path.
                    fs::write(root.join("opt").join(name), "[Unit]\n").unwrap();
                    std::os::unix::fs::symlink(format!("../../../opt/{name}"), &file).unwrap();
                }
                // Aliases: by bare name, through another search directory,
                // by absolute path, with needless components, to an
                // instance's template, and to itself.
                8..=10 => std::os::unix::fs::symlink(other, &file).unwrap(),
                11 => std::os::unix::fs::symlink(format!("../../../{}/{other}", pick_dir(rng)), &file).unwrap(),
                12 => std::os::unix::fs::symlink(root.join(pick_dir(rng)).join(other), &file).unwrap(),
                13 => std::os::unix::fs::symlink(format!("./../system//{other}"), &file).unwrap(),
                14 => {
                    let (head, ty) = name.rsplit_once('.').unwrap();
                    let target = match head.split_once('@') {
                        Some((prefix, _)) => format!("{prefix}@.{ty}"),
                        None => other.clone(),
                    };
                    std::os::unix::fs::symlink(target, &file).unwrap();
                }
                _ => std::os::unix::fs::symlink(name, &file).unwrap(),
            }
        }
        // Instances to ask for that have no file of their own.
        if let Some((prefix, rest)) = name.split_once('@') {
            let ty = rest.rsplit_once('.').unwrap().1;
            queries.insert(format!("{prefix}@zz.{ty}"));
            queries.insert(format!("{prefix}@.{ty}"));
        }
    }

    for name in &names {
        for dir_name in dropin_dir_names(rng, name) {
            for _ in 0..1 + rng.below(3) {
                let dir = root.join(pick_dir(rng)).join(&dir_name);
                if fs::create_dir_all(&dir).is_err() {
                    continue;
                }
                for _ in 0..1 + rng.below(3) {
                    let conf = rng.pick(CONF_NAMES);
                    let file = if aliases { format!("{dir_name}-{conf}") } else { conf.to_owned() };
                    fs::write(dir.join(file), "[Unit]\n").unwrap();
                }
                if rng.below(3) == 0 {
                    fs::write(dir.join(rng.pick(DECOYS)), "[Unit]\n").unwrap();
                }
            }
        }
    }
    queries.insert("missing.service".to_owned());
    Tree { root, dirs, queries, tagged: aliases }
}

/// What asking for a unit gives.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Masked,
    /// The unit file, if any, then the drop-ins.
    Files(Vec<String>),
    Error,
}

fn unit_path_var(tree: &Tree) -> Vec<u8> {
    tree.dirs.iter().map(|d| d.as_os_str().as_bytes()).collect::<Vec<_>>().join(&b':')
}

fn upstream_cat(systemctl: &str, tree: &Tree, name: &str) -> Outcome {
    let out = Command::new(systemctl)
        // --global keeps systemctl from asking a running manager.
        .args(["--global", "cat", "--", name])
        .env_clear()
        .env("SYSTEMD_UNIT_PATH", OsStr::from_bytes(&unit_path_var(tree)))
        .env("SYSTEMD_COLORS", "0")
        .env("SYSTEMD_PAGER", "cat")
        .output()
        .unwrap_or_else(|e| panic!("cannot run oracle {systemctl}: {e}"));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let mut files = Vec::new();
    for line in stdout.lines() {
        if line.starts_with("# Unit ") && line.ends_with(" is masked.") {
            return Outcome::Masked;
        }
        // "# PATH", or "# PATH -> RESOLVED" for a symlink.
        if let Some(path) = line.strip_prefix("# /") {
            files.push(format!("/{}", path.split(" -> ").next().unwrap()));
        }
    }
    if out.status.success() || stderr.contains("No files found for") {
        Outcome::Files(files)
    } else {
        Outcome::Error
    }
}

type Maps = (BTreeMap<String, String>, BTreeMap<String, BTreeSet<String>>);

fn upstream_maps(analyze: &str, tree: &Tree) -> Maps {
    let out = Command::new(analyze)
        .arg("unit-files")
        .env_clear()
        .env("SYSTEMD_UNIT_PATH", OsStr::from_bytes(&unit_path_var(tree)))
        .output()
        .unwrap_or_else(|e| panic!("cannot run oracle {analyze}: {e}"));
    assert!(out.status.success(), "systemd-analyze unit-files failed");
    let mut maps = Maps::default();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        if let Some((k, v)) = line.strip_prefix("ids: ").and_then(|l| l.split_once(" \u{2192} ")) {
            maps.0.insert(k.to_owned(), v.to_owned());
        } else if let Some((k, v)) = line.strip_prefix("aliases: ").and_then(|l| l.split_once(" \u{2190} ")) {
            maps.1.insert(k.to_owned(), v.split(", ").map(str::to_owned).collect());
        }
    }
    maps
}

fn our_files(tree: &Tree) -> UnitFiles {
    let var = unit_path_var(tree);
    let input = LookupPaths::input_with(Scope::Global, None, |name| (name == "SYSTEMD_UNIT_PATH").then(|| var.clone()))
        .unwrap();
    UnitFiles::load(&LookupPaths::new(&input).unwrap())
}

fn our_maps(files: &UnitFiles) -> Maps {
    let mut maps = Maps::default();
    for e in files.ids() {
        let dst = match &e.target {
            Target::File { path, .. } => path,
            Target::Alias { name } => name,
        };
        maps.0.insert(lossy(&e.name), lossy(dst));
    }
    for e in files.names() {
        maps.1.insert(lossy(&e.name), e.aliases.iter().map(|a| lossy(a)).collect());
    }
    maps
}

/// Our outcome, and whether upstream's choice of directory for a drop-in
/// is settled: the unit has one name only.
fn our_cat(files: &UnitFiles, name: &str) -> (Outcome, bool) {
    match files.find(name.as_bytes()) {
        Err(_) => (Outcome::Error, true),
        Ok(r) if r.masked => (Outcome::Masked, true),
        Ok(r) => (
            Outcome::Files(r.fragment.iter().chain(&r.dropins).map(|p| lossy(p.as_os_str().as_bytes())).collect()),
            r.names.len() <= 1,
        ),
    }
}

/// Without the directories of the drop-ins.
fn file_names_only(o: Outcome) -> Outcome {
    match o {
        Outcome::Files(files) => Outcome::Files(
            files
                .into_iter()
                .map(|f| match f.rsplit_once(".d/") {
                    Some((_, file)) => file.to_owned(),
                    None => f,
                })
                .collect(),
        ),
        other => other,
    }
}

fn listing(dir: &Path, depth: usize, out: &mut String) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).collect();
    entries.sort_by_key(fs::DirEntry::file_name);
    for e in entries {
        let t = e.file_type().unwrap();
        let link = if t.is_symlink() { format!(" -> {}", fs::read_link(e.path()).unwrap().display()) } else { String::new() };
        out.push_str(&format!("    {}{}{link}\n", "  ".repeat(depth), e.file_name().to_string_lossy()));
        if t.is_dir() {
            listing(&e.path(), depth + 1, out);
        }
    }
}

#[test]
fn unit_files_match_systemd() {
    let Some((analyze, version, settings)) = oracle("SD_ORACLE_ANALYZE") else {
        return;
    };
    let systemctl = std::env::var("SD_ORACLE_SYSTEMCTL").ok();
    if systemctl.is_none() {
        eprintln!("SD_ORACLE_SYSTEMCTL not set, comparing the unit file maps only");
    }
    let seeds: Vec<(usize, u64)> = {
        let mut rng = Rng(settings.seed | 1);
        (0..settings.cases.div_ceil(8).max(1)).map(|n| (n, rng.next())).collect()
    };
    // What the generated cases covered: [aliases, masked, errors, with a
    // unit file, with drop-ins, nothing found].
    let seen: [AtomicUsize; 6] = Default::default();
    let count = |i: usize, n: usize| seen[i].fetch_add(n, Ordering::Relaxed);
    let results = parallel(&seeds, |&(n, seed)| {
        let mut rng = Rng(seed | 1);
        let tree = gen_tree(n, &mut rng);
        let files = our_files(&tree);
        let mut compared = 1;
        let mut bad = Vec::new();
        let (theirs, ours) = (upstream_maps(&analyze, &tree), our_maps(&files));
        count(0, files.ids().iter().filter(|e| matches!(e.target, Target::Alias { .. })).count());
        if theirs != ours {
            bad.push(format!("unit-files\n    upstream: {theirs:?}\n    ours:     {ours:?}"));
        }
        if let Some(systemctl) = &systemctl {
            for name in &tree.queries {
                compared += 1;
                let theirs = upstream_cat(systemctl, &tree, name);
                let (ours, settled) = our_cat(&files, name);
                match &ours {
                    Outcome::Masked => count(1, 1),
                    Outcome::Error => count(2, 1),
                    Outcome::Files(f) if f.is_empty() => count(5, 1),
                    Outcome::Files(f) => {
                        count(3, usize::from(f.iter().any(|p| !p.ends_with(".conf"))));
                        count(4, usize::from(f.iter().any(|p| p.ends_with(".conf"))))
                    }
                };
                let same = if tree.tagged || settled {
                    theirs == ours
                } else {
                    file_names_only(theirs.clone()) == file_names_only(ours.clone())
                };
                if !same {
                    bad.push(format!("cat {name}\n    upstream: {theirs:?}\n    ours:     {ours:?}"));
                }
            }
        }
        let report = (!bad.is_empty()).then(|| {
            let mut tree_listing = String::new();
            listing(&tree.root, 0, &mut tree_listing);
            format!("{}\n  in tree {n} (search path {:?})\n{tree_listing}", bad.join("\n"), tree.dirs)
        });
        Some(format!("{compared} {}", report.unwrap_or_default()))
    });
    let mut total = 0;
    let mut failures = Vec::new();
    for r in &results {
        let (count, rest) = r.split_once(' ').unwrap();
        total += count.parse::<usize>().unwrap();
        if !rest.is_empty() {
            failures.push(rest.to_owned());
        }
    }
    let seen = seen.map(AtomicUsize::into_inner);
    eprintln!(
        "units: {} masked, {} errors, {} with a unit file, {} with drop-ins, {} not found; {} aliases",
        seen[1], seen[2], seen[3], seen[4], seen[5], seen[0]
    );
    report("cases", total, &failures, &version);
}
