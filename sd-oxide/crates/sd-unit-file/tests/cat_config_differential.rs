// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for `systemd-analyze cat-config`: a generated root
//! directory tree and a list of configuration names go to `systemd-analyze`
//! of systemd v263 (with `--root=DIR`) and through ours
//! (`analyze::cat_config()`). The standard output, the standard error and
//! the exit status must match, byte for byte.
//!
//! Each case builds a fresh temporary tree with the four `CONF_PATHS("")`
//! directories and places, at random: a main configuration file present in
//! one of the prefixes or absent (or itself masked); drop-ins spread across
//! the prefixes, some sharing a file name across directories (so the
//! first-in-cascade override is exercised) and some masked (an empty file,
//! or a symlink to `/dev/null`); drop-ins that are symlinks to a file
//! elsewhere (so the `original -> resolved` header is exercised); file
//! contents that do and do not end in a newline, hold `#`, `[`, `=`, `\` and
//! bytes above 0x7f; and for the positional arguments a plain name, a
//! collection name (`foo.d`, `tmpfiles.d`, a preset), an `environment.d`
//! name, or an absolute path whose prefix is known or unknown.
//!
//! `planted_bugs_are_noticed` runs the comparison with our side changed in
//! one way at a time (a shadowed file shown, masking skipped, the sort
//! dropped, the "not found" line dropped, the blank line between files
//! dropped) and fails unless each change is noticed.
//!
//! Environment:
//! - `SD_ORACLE_ANALYZE`: `systemd-analyze` of v263. The test is skipped
//!   when it is unset.
//! - `SD_ORACLE_CASES`: cases (default 400).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::analyze;
use sd_unit_file::conf_files::{self, ConfFile};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

struct Settings {
    analyze: String,
    version: String,
    cases: usize,
    seed: u64,
}

fn settings(default_cases: usize) -> Option<Settings> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing cat-config");
        return None;
    }
    let Ok(analyze) = std::env::var("SD_ORACLE_ANALYZE") else {
        eprintln!("SD_ORACLE_ANALYZE not set, not comparing cat-config");
        return None;
    };
    let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let out = Command::new(&analyze).arg("--version").output().unwrap_or_else(|e| panic!("cannot run {analyze}: {e}"));
    let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {analyze}: {version}");
    Some(Settings { analyze, version, cases, seed })
}

/// The four `CONF_PATHS("")` directories.
const PREFIXES: &[&str] = &["etc", "run", "usr/local/lib", "usr/lib"];

/// One positional argument: the command-line token, the name after any
/// absolute-prefix stripping (`None` when the prefix is unknown, i.e. the
/// error path), the drop-in directory name relative to a prefix, and the
/// drop-in extension.
struct Arg {
    token: Vec<u8>,
    name: Option<Vec<u8>>,
    dropin_dir: Vec<u8>,
    ext: Vec<u8>,
}

/// One generated invocation: a root tree on disk and its arguments.
struct Case {
    root: PathBuf,
    args: Vec<Arg>,
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

impl Case {
    fn tokens(&self) -> Vec<&[u8]> {
        self.args.iter().map(|a| a.token.as_slice()).collect()
    }
}

/// What both sides are compared on.
#[derive(PartialEq, Eq)]
struct Outcome {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    exit: i32,
}

/// A unique scratch directory under the system temporary directory, with
/// the four cascade directories made.
fn fresh_root() -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sd-oxide-catcfg-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    for p in PREFIXES {
        fs::create_dir_all(dir.join(p)).unwrap();
    }
    dir
}

/// A random configuration file body. Mostly short lines of printable bytes,
/// sometimes with a trailing backslash, a comment, a section header, a byte
/// above 0x7f, and sometimes with no final newline (so the newline
/// `cat_file()` adds is exercised). Never empty (that would be a mask) and
/// never holds `\r` or a NUL, which `read_line()` treats as line endings.
fn body(rng: &mut Rng) -> Vec<u8> {
    const PALETTE: &[u8] = b"abcXYZ012 ==[]#\\.-_/";
    let lines = 1 + rng.below(4);
    let mut out = Vec::new();
    for _ in 0..lines {
        let len = rng.below(10);
        for _ in 0..len {
            let c = if rng.below(20) == 0 { 0x80u8 + (rng.below(0x80) as u8) } else { PALETTE[rng.below(PALETTE.len())] };
            out.push(c);
        }
        out.push(b'\n');
    }
    if rng.below(4) == 0 {
        while out.last() == Some(&b'\n') {
            out.pop();
        }
        if out.is_empty() {
            out.push(b'x');
        }
    }
    out
}

/// A drop-in file name (without the extension), from a small pool so names
/// collide across directories; occasionally a leading-dot name, which
/// `conf_files_cat()` does not skip.
fn stem(rng: &mut Rng) -> String {
    let n = 10 + rng.below(4);
    let word = ["aa", "bb", "cc", "dd"][rng.below(4)];
    if rng.below(8) == 0 {
        format!(".{n}-{word}")
    } else {
        format!("{n}-{word}")
    }
}

/// Fill the drop-in directory `<prefix>/<dir_name>` with a random mix of
/// files; `targets` collects the root-relative absolute paths (e.g.
/// `/usr/lib/tgt-3.conf`) of real files that later symlinks may point at.
/// Those are the paths systemd stores in real symlinks: an absolute symlink
/// target is read relative to the root.
fn populate_dropins(
    rng: &mut Rng,
    root: &Path,
    prefix: &str,
    dir_name: &[u8],
    ext: &str,
    targets: &mut Vec<Vec<u8>>,
) {
    let dir = root.join(prefix).join(OsStr::from_bytes(dir_name));
    fs::create_dir_all(&dir).unwrap();
    for _ in 0..rng.below(4) {
        let name = format!("{}{ext}", stem(rng));
        let path = dir.join(&name);
        // symlink_metadata, not exists(), so a dangling symlink already
        // planted under this name is not written through.
        if fs::symlink_metadata(&path).is_ok() {
            continue;
        }
        match rng.below(10) {
            0..=1 => {
                fs::write(&path, "").unwrap(); // empty: masked
            }
            2 => {
                let _ = symlink("/dev/null", &path); // masked
            }
            3 if !targets.is_empty() => {
                let t = &targets[rng.below(targets.len())];
                let _ = symlink(OsStr::from_bytes(t), &path);
            }
            _ => {
                fs::write(&path, body(rng)).unwrap();
                let mut rel = Vec::new();
                rel.push(b'/');
                rel.extend_from_slice(prefix.as_bytes());
                rel.push(b'/');
                rel.extend_from_slice(dir_name);
                rel.push(b'/');
                rel.extend_from_slice(name.as_bytes());
                targets.push(rel);
            }
        }
    }
}

/// Build a random tree and the arguments for one case.
fn generate(rng: &mut Rng) -> Case {
    let root = fresh_root();
    let mut targets: Vec<Vec<u8>> = Vec::new();

    // A few free-standing real files that symlinks can target, recorded by
    // their root-relative absolute path.
    for _ in 0..(1 + rng.below(2)) {
        let name = format!("tgt-{}.conf", rng.below(10000));
        let p = root.join("usr/lib").join(&name);
        if !p.exists() {
            fs::write(&p, body(rng)).unwrap();
            targets.push(format!("/usr/lib/{name}").into_bytes());
        }
    }

    // The first positional argument's shape.
    struct Shape {
        token: Vec<u8>,
        name: Option<Vec<u8>>,  // None for the unknown-prefix error path
        main: Option<Vec<u8>>,  // the main file name, when one is looked for
        dropin_dir: Vec<u8>,
        ext: Vec<u8>,
    }
    let shape = match rng.below(10) {
        0 => Shape { token: b"gen.d".to_vec(), name: Some(b"gen.d".to_vec()), main: None, dropin_dir: b"gen.d".to_vec(), ext: b".conf".to_vec() },
        1 => Shape { token: b"tmpfiles.d".to_vec(), name: Some(b"tmpfiles.d".to_vec()), main: None, dropin_dir: b"tmpfiles.d".to_vec(), ext: b".conf".to_vec() },
        2 => Shape {
            token: b"systemd/system-preset".to_vec(),
            name: Some(b"systemd/system-preset".to_vec()),
            main: None,
            dropin_dir: b"systemd/system-preset".to_vec(),
            ext: b".preset".to_vec(),
        },
        3 => Shape {
            token: b"environment.d".to_vec(),
            name: Some(b"environment".to_vec()),
            main: Some(b"environment".to_vec()),
            dropin_dir: b"environment.d".to_vec(),
            ext: b".conf".to_vec(),
        },
        4 => {
            let t = format!("/opt/bad-{}.conf", rng.below(10000)).into_bytes();
            Shape { token: t, name: None, main: None, dropin_dir: Vec::new(), ext: b".conf".to_vec() }
        }
        5 => {
            let p = ["/etc/", "/run/", "/usr/local/lib/", "/usr/lib/"][rng.below(4)];
            Shape {
                token: format!("{p}abs.conf").into_bytes(),
                name: Some(b"abs.conf".to_vec()),
                main: Some(b"abs.conf".to_vec()),
                dropin_dir: b"abs.conf.d".to_vec(),
                ext: b".conf".to_vec(),
            }
        }
        _ => Shape { token: b"foo.conf".to_vec(), name: Some(b"foo.conf".to_vec()), main: Some(b"foo.conf".to_vec()), dropin_dir: b"foo.conf.d".to_vec(), ext: b".conf".to_vec() },
    };

    // The main file: present in one random prefix (sometimes masked), or
    // absent. Collections and the error path have none.
    if let Some(mn) = &shape.main {
        if rng.below(4) != 0 {
            let prefix = PREFIXES[rng.below(PREFIXES.len())];
            let path = root.join(prefix).join(OsStr::from_bytes(mn));
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            if rng.below(6) == 0 {
                fs::write(&path, "").unwrap(); // masked main
            } else {
                fs::write(&path, body(rng)).unwrap();
            }
        }
    }

    // Drop-ins across the prefixes.
    let mut args = Vec::new();
    if !shape.dropin_dir.is_empty() {
        for prefix in PREFIXES {
            if rng.below(5) != 0 {
                let ext = String::from_utf8_lossy(&shape.ext).into_owned();
                populate_dropins(rng, &root, prefix, &shape.dropin_dir, &ext, &mut targets);
            }
        }
    }
    args.push(Arg { token: shape.token, name: shape.name, dropin_dir: shape.dropin_dir, ext: shape.ext });

    // Sometimes a second plain argument, to exercise the separator.
    if rng.below(3) == 0 {
        if rng.below(2) == 0 {
            let prefix = PREFIXES[rng.below(PREFIXES.len())];
            fs::write(root.join(prefix).join("second.conf"), body(rng)).unwrap();
            let d = root.join(prefix).join("second.conf.d");
            fs::create_dir_all(&d).unwrap();
            fs::write(d.join("10-x.conf"), body(rng)).unwrap();
        }
        args.push(Arg {
            token: b"second.conf".to_vec(),
            name: Some(b"second.conf".to_vec()),
            dropin_dir: b"second.conf.d".to_vec(),
            ext: b".conf".to_vec(),
        });
    }

    Case { root, args }
}

fn theirs(s: &Settings, case: &Case) -> Outcome {
    let mut root_arg = b"--root=".to_vec();
    root_arg.extend_from_slice(case.root.as_os_str().as_bytes());
    let out = Command::new(&s.analyze)
        .arg("cat-config")
        .arg(OsStr::from_bytes(&root_arg))
        .args(case.args.iter().map(|a| OsStr::from_bytes(&a.token)))
        .env_clear()
        .output()
        .unwrap_or_else(|e| panic!("cannot run {}: {e}", s.analyze));
    Outcome { stdout: out.stdout, stderr: out.stderr, exit: out.status.code().unwrap_or(-1) }
}

/// A bug planted in our side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mutation {
    /// Overriding is dropped, so a file shadowed by an earlier directory is
    /// shown too.
    ShowShadowed,
    /// Masking is ignored, so empty and /dev/null files are shown.
    KeepMasked,
    /// The drop-ins are not sorted by file name.
    Unsorted,
    /// The "Main configuration file ... not found" line is dropped.
    DropNotFound,
    /// The blank line between files is dropped.
    DropBlankLine,
}

const MUTATIONS: &[Mutation] = &[
    Mutation::ShowShadowed,
    Mutation::KeepMasked,
    Mutation::Unsorted,
    Mutation::DropNotFound,
    Mutation::DropBlankLine,
];

/// Our side: `analyze::cat_config()` verbatim, or, with a mutation, the
/// output rebuilt from `conf_files_cat()` with one rule changed.
fn ours(case: &Case, mutation: Option<Mutation>) -> Outcome {
    let root = case.root.as_os_str().as_bytes();
    let tokens = case.tokens();
    match mutation {
        None => {
            let out = analyze::cat_config(&tokens, Some(root));
            Outcome { stdout: out.stdout, stderr: out.stderr, exit: i32::from(out.exit) }
        }
        Some(m) => {
            let real = analyze::cat_config(&tokens, Some(root));
            // The error path (unknown prefix) is unchanged by these
            // mutations; keep the real output there.
            let stdout = if real.exit != 0 { real.stdout.clone() } else { mutate(case, root, m) };
            Outcome { stdout, stderr: real.stderr, exit: i32::from(real.exit) }
        }
    }
}

/// Rebuild the standard output with one rule changed.
fn mutate(case: &Case, root: &[u8], m: Mutation) -> Vec<u8> {
    let mut out = Vec::new();
    for (i, arg) in case.args.iter().enumerate() {
        if i > 0 {
            out.extend_from_slice(b"\n\n");
        }
        let Some(name) = &arg.name else {
            continue; // the error path; unreachable here (handled by caller)
        };
        let cfg = conf_files::conf_files_cat(Some(root), name);

        if m != Mutation::DropNotFound && !cfg.is_collection && cfg.main.is_none() {
            out.extend_from_slice(b"# Main configuration file ");
            out.extend_from_slice(&cfg.name);
            out.extend_from_slice(b" not found\n");
        }

        let mut dropins: Vec<ConfFile> = cfg.dropins.clone();
        if m == Mutation::Unsorted {
            dropins.reverse();
        }
        if m == Mutation::ShowShadowed {
            dropins.extend(shadowed_files(root, arg, &cfg.dropins));
        }
        if m == Mutation::KeepMasked {
            dropins.extend(masked_files(root, arg));
        }

        let mut newline = false;
        if let Some(main) = &cfg.main {
            emit(&mut out, main, &mut newline, m);
        }
        for d in &dropins {
            emit(&mut out, d, &mut newline, m);
        }
    }
    out
}

fn emit(out: &mut Vec<u8>, cf: &ConfFile, newline: &mut bool, m: Mutation) {
    if *newline && m != Mutation::DropBlankLine {
        out.push(b'\n');
    }
    *newline = true;
    out.extend_from_slice(b"# ");
    if cf.original_path != cf.resolved_path {
        out.extend_from_slice(&cf.original_path);
        out.extend_from_slice(b" -> ");
    }
    out.extend_from_slice(&cf.resolved_path);
    out.push(b'\n');
    out.extend_from_slice(&cf.contents);
    if cf.contents.last() != Some(&b'\n') {
        out.push(b'\n');
    }
}

/// Real regular files across the cascade whose file name is already shown
/// but which come from a different directory: the copies that overriding
/// dropped.
fn shadowed_files(root: &[u8], arg: &Arg, shown: &[ConfFile]) -> Vec<ConfFile> {
    let shown_paths: BTreeSet<Vec<u8>> = shown.iter().map(|d| d.resolved_path.clone()).collect();
    let shown_names: BTreeSet<Vec<u8>> = shown.iter().map(|d| basename(&d.resolved_path).to_vec()).collect();
    let mut extra = Vec::new();
    for (path, bn) in scan_cascade(root, arg) {
        if !bn.ends_with(&arg.ext) || !shown_names.contains(&bn) {
            continue;
        }
        let pbytes = path.as_os_str().as_bytes().to_vec();
        if shown_paths.contains(&pbytes) {
            continue;
        }
        let masked = is_masked(&path);
        if masked {
            continue;
        }
        if let Ok(contents) = fs::read(&path) {
            extra.push(ConfFile { original_path: pbytes.clone(), resolved_path: pbytes, contents });
        }
    }
    extra
}

/// The masked files across the cascade, rendered as if they were real
/// (their bytes, which are empty, or /dev/null's, which are also empty):
/// the ones that masking removed.
fn masked_files(root: &[u8], arg: &Arg) -> Vec<ConfFile> {
    let mut extra = Vec::new();
    for (path, bn) in scan_cascade(root, arg) {
        if !bn.ends_with(&arg.ext) || !is_masked(&path) {
            continue;
        }
        let pbytes = path.as_os_str().as_bytes().to_vec();
        // An empty file reads as empty; a /dev/null symlink reads as empty.
        let contents = fs::read(&path).unwrap_or_default();
        extra.push(ConfFile { original_path: pbytes.clone(), resolved_path: pbytes, contents });
    }
    extra
}

/// Every entry of every `<prefix>/<dropin_dir>` directory under the root,
/// as (path, file name).
fn scan_cascade(root: &[u8], arg: &Arg) -> Vec<(PathBuf, Vec<u8>)> {
    let mut out = Vec::new();
    if arg.dropin_dir.is_empty() {
        return out;
    }
    for prefix in PREFIXES {
        let mut dir = root.to_vec();
        dir.push(b'/');
        dir.extend_from_slice(prefix.as_bytes());
        dir.push(b'/');
        dir.extend_from_slice(&arg.dropin_dir);
        let Ok(entries) = fs::read_dir(OsStr::from_bytes(&dir)) else {
            continue;
        };
        for e in entries.filter_map(Result::ok) {
            out.push((e.path(), e.file_name().as_bytes().to_vec()));
        }
    }
    out
}

fn is_masked(path: &Path) -> bool {
    if fs::read_link(path).ok().as_deref() == Some(Path::new("/dev/null")) {
        return true;
    }
    fs::symlink_metadata(path).is_ok_and(|m| m.is_file() && m.len() == 0)
}

fn basename(p: &[u8]) -> &[u8] {
    match p.iter().rposition(|&c| c == b'/') {
        Some(i) => p.get(i + 1..).unwrap_or(p),
        None => p,
    }
}

fn describe(case: &Case, a: &Outcome, b: &Outcome) -> String {
    let show = |o: &Outcome| {
        format!(
            "exit={} stdout={:?} stderr={:?}",
            o.exit,
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    let args: Vec<String> = case.args.iter().map(|a| String::from_utf8_lossy(&a.token).into_owned()).collect();
    let mut tree = String::new();
    fn walk(dir: &Path, out: &mut String) {
        if let Ok(entries) = fs::read_dir(dir) {
            let mut es: Vec<_> = entries.filter_map(Result::ok).collect();
            es.sort_by_key(std::fs::DirEntry::path);
            for e in es {
                let p = e.path();
                let md = fs::symlink_metadata(&p);
                let kind = match &md {
                    Ok(m) if m.file_type().is_symlink() => format!("-> {:?}", fs::read_link(&p).unwrap_or_default()),
                    Ok(m) if m.is_dir() => "dir".to_owned(),
                    Ok(m) => format!("file len={}", m.len()),
                    Err(_) => "?".to_owned(),
                };
                out.push_str(&format!("    {} [{kind}]\n", p.display()));
                if md.is_ok_and(|m| m.is_dir()) {
                    walk(&p, out);
                }
            }
        }
    }
    walk(&case.root, &mut tree);
    format!("root={} {args:?}\n  theirs {}\n  ours   {}\n  tree:\n{tree}", case.root.display(), show(a), show(b))
}

/// How many cases reached each behaviour the comparison relies on.
fn coverage(s: &Settings, work: &[Case]) -> BTreeMap<&'static str, usize> {
    let mut seen: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut bump = |k| *seen.entry(k).or_default() += 1;
    for case in work {
        let o = theirs(s, case);
        if o.exit == 1 {
            bump("prefix-error");
        }
        if o.stdout.windows(9).any(|w| w == b"not found") {
            bump("not-found");
        }
        if o.stdout.windows(4).any(|w| w == b" -> ") {
            bump("symlink-header");
        }
        if o.stdout.windows(3).any(|w| w == b"\n# ") {
            bump("header");
        }
        if case.args.len() > 1 {
            bump("two-args");
        }
    }
    seen
}

fn cases(s: &Settings, n: usize) -> Vec<Case> {
    let mut rng = Rng(s.seed | 1);
    (0..n).map(|_| generate(&mut rng)).collect()
}

#[test]
fn cat_config_matches_upstream() {
    let Some(s) = settings(400) else {
        return;
    };
    let work = cases(&s, s.cases);
    let failures = parallel(&work, |case| {
        let (a, b) = (theirs(&s, case), ours(case, None));
        (a != b).then(|| describe(case, &a, &b))
    });
    let seen = coverage(&s, &work);
    eprintln!("coverage: {seen:?}");
    if s.cases >= 200 {
        for kind in ["not-found", "symlink-header", "header", "two-args", "prefix-error"] {
            assert!(seen.get(kind).copied().unwrap_or(0) > 0, "no case was {kind}");
        }
    }
    report("cases", work.len(), &failures, &s.version);
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(s) = settings(400) else {
        return;
    };
    let work = cases(&s, s.cases.min(400));
    let noticed = parallel(&work, |case| {
        let a = theirs(&s, case);
        let hits: Vec<String> =
            MUTATIONS.iter().filter(|m| ours(case, Some(**m)) != a).map(|m| format!("{m:?}")).collect();
        (!hits.is_empty()).then(|| hits.join(","))
    });
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for n in noticed.iter().flat_map(|h| h.split(',')) {
        *count.entry(n.to_owned()).or_default() += 1;
    }
    eprintln!("planted bugs: differences per mutation: {count:?}");
    for m in MUTATIONS {
        assert!(
            count.get(&format!("{m:?}")).copied().unwrap_or(0) > 0,
            "the comparison does not notice the planted bug {m:?}"
        );
    }
}
