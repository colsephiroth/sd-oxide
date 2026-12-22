// SPDX-License-Identifier: LGPL-2.1-or-later
//! `sd_path_lookup()` and `sd_path_lookup_strv()` of the Rust
//! `libsystemd.so.0` against systemd v263's: `tools/oracle/path-oracle.c`
//! is run once with each library and given the same commands, and the two
//! outputs must be the same line for line.
//!
//! What the functions answer depends on the environment, on the user, on
//! the working directory and on a few files, so each case sets those and
//! then asks for every type, with and without a suffix:
//!
//! - the variables the functions read (`$HOME`, the `$XDG_*` ones,
//!   `$TMPDIR` and its like, `$PATH`, `$LD_LIBRARY_PATH` and the three
//!   `$SYSTEMD_*_PATH` lists), each unset or set to a usable value or to
//!   one of the unusable kinds: empty, relative, not normalized, not a
//!   directory, too long, a list with empty entries or a colon at its end;
//! - the working directory: entered under its own name or removed after
//!   that, and `$PWD` with another name of it, a name of something else, or
//!   one that is not absolute;
//! - the real user ID: root, nobody, a user of the host's database, one
//!   that is not in it and 65535, which cannot be one (only when the test
//!   runs as root);
//! - configuration directories whose `user-dirs.dirs` is missing, a
//!   directory, a symlink to itself, has a line that is too long, or
//!   lines of every kind the parser tells apart.
//!
//! The host is only read: `/tmp`, `/var/tmp`, `/usr/sbin` and the user
//! database are looked at, nothing outside the test's directory is
//! written.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory; without
//! it the test does nothing), `SD_ORACLE_CASES`, `SD_ORACLE_SEED`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{BusOracle, Rng};
use sd_libsystemd::paths;
use std::collections::BTreeMap;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

/// A string argument of the oracle: `-` for NULL, `=` for the empty
/// string, else hex.
fn arg(bytes: Option<&[u8]>) -> String {
    match bytes {
        None => "-".to_owned(),
        Some([]) => "=".to_owned(),
        Some(b) => b.iter().map(|b| format!("{b:02x}")).collect(),
    }
}

fn unarg(s: &str) -> String {
    match s {
        _ if s.len() % 2 == 1 || !s.bytes().all(|c| c.is_ascii_hexdigit()) => s.to_owned(),
        _ => {
            let bytes: Vec<u8> = (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect();
            String::from_utf8_lossy(&bytes).into_owned()
        },
    }
}

/// A line of the oracle, readable. The first `plain` words are not hex.
fn readable(line: &str, plain: usize) -> String {
    let words = line.split(' ').enumerate();
    words.map(|(i, w)| if i < plain { w.to_owned() } else { format!("{:?}", unarg(w)) }).collect::<Vec<_>>().join(" ")
}

/// How many words of a command are not strings.
fn plain(command: &str) -> usize {
    if command.starts_with("cd ") || command.starts_with("gone ") { 1 } else { 2 }
}

const PATH_VARS: &[&str] =
    &["HOME", "XDG_DATA_HOME", "XDG_CONFIG_HOME", "XDG_CACHE_HOME", "XDG_STATE_HOME", "XDG_RUNTIME_DIR", "TMPDIR", "TEMP", "TMP"];
const LIST_VARS: &[&str] = &[
    "XDG_DATA_DIRS",
    "XDG_CONFIG_DIRS",
    "PATH",
    "LD_LIBRARY_PATH",
    "SYSTEMD_UNIT_PATH",
    "SYSTEMD_GENERATOR_PATH",
    "SYSTEMD_ENVIRONMENT_GENERATOR_PATH",
];

/// The contents of the `user-dirs.dirs` files, one configuration
/// directory each.
fn user_dirs_files(rng: &mut Rng, top: &Path) -> Vec<Vec<u8>> {
    let abs = format!("{}/abs", top.display());
    let mut files: Vec<Vec<u8>> = vec![
        Vec::new(),
        b"XDG_DESKTOP_DIR=\"$HOME/Desktop\"\nXDG_DOWNLOAD_DIR=\"$HOME/Downloads\"\nXDG_TEMPLATES_DIR=\"$HOME/Templates\"\nXDG_PUBLICSHARE_DIR=\"$HOME/Public\"\nXDG_DOCUMENTS_DIR=\"$HOME/Documents\"\nXDG_MUSIC_DIR=\"$HOME/Music\"\nXDG_PICTURES_DIR=\"$HOME/Pictures\"\nXDG_VIDEOS_DIR=\"$HOME/Videos\"\n".to_vec(),
        format!("# comment\n  XDG_MUSIC_DIR = \"{abs}/music\"  \r\nXDG_DESKTOP_DIR=\"$HOME\"\nXDG_PROJECTS_DIR=\"$HOME/\"\nXDG_VIDEOS_DIR=\"$HOME//v/./\"\n").into_bytes(),
        b"XDG_MUSIC_DIR=\"relative\"\nXDG_MUSIC_DIR=\"$HOMER\"\nXDG_MUSIC_DIR=$HOME/x\nXDG_MUSIC_DIR=\"/unterminated\nXDG_MUSIC_DIRS=\"/other\"\nXDG_MUSIC_DIR=\"/second\" \"tail\"\nXDG_MUSIC_DIR=\"/third\"\n".to_vec(),
        b"XDG_DOCUMENTS_DIR=\"/doc\"\0XDG_PICTURES_DIR=\"/pic\"\rXDG_VIDEOS_DIR\t=\t\"/vid\"\n\rXDG_DOWNLOAD_DIR=\"\"\nXDG_PUBLICSHARE_DIR=\"/\"\nXDG_TEMPLATES_DIR=\"/t\" # \"quoted\" comment".to_vec(),
    ];
    // answers beyond the first piece that is read, and the end of a line on
    // the border between two
    for before in [4093, 4094, 4095, 4096, 8191, 20000] {
        let mut far = vec![b'#'; before];
        far.extend_from_slice(b"\r\n\0XDG_MUSIC_DIR=\"/far\"\r\nXDG_VIDEOS_DIR=\"$HOME/far\"\n");
        far.extend(b"# filler\n".repeat(500));
        far.extend_from_slice(b"XDG_PICTURES_DIR=\"/farther\"");
        files.push(far);
    }
    // a line that is too long, behind one field and in front of another
    let mut long = b"XDG_MUSIC_DIR=\"/before\"\nXDG_VIDEOS_DIR=\"/".to_vec();
    long.extend(std::iter::repeat_n(b'x', 1024 * 1024 + 10));
    long.extend_from_slice(b"\"\nXDG_PICTURES_DIR=\"/after\"\n");
    files.push(long);
    // lines put together from the pieces the parser looks at
    let fields: &[&str] = &[
        "XDG_DESKTOP_DIR", "XDG_DOCUMENTS_DIR", "XDG_MUSIC_DIR", "XDG_PICTURES_DIR", "XDG_VIDEOS_DIR", "XDG_DOWNLOAD_DIR",
        "XDG_PUBLICSHARE_DIR", "XDG_TEMPLATES_DIR", "XDG_PROJECTS_DIR", "XDG_MUSIC", "xdg_music_dir", "",
    ];
    let gaps: &[&str] = &["", "", " ", "\t", "  "];
    let quotes: &[&str] = &["\"", "\"", "\"", "'", ""];
    let values: &[&str] = &["$HOME", "$HOME/", "$HOME/a b", "$HOME//x/../y", "$HOMEx", "${HOME}/z", "/abs", "/abs//./dir/", "rel", "", "/a\"b", "~/x", "$HOME/\"q\"", "/"];
    let ends: &[&str] = &["\n", "\n", "\r\n", " \n", "\t#c\n", "\"\n", " \"x\"\n"];
    for _ in 0..40 {
        let mut text = String::new();
        for _ in 0..rng.below(14) {
            text.push_str(rng.pick(gaps));
            text.push_str(rng.pick(fields));
            text.push_str(rng.pick(gaps));
            text.push_str(rng.pick(&["=", "=", "=", ":", "==", ""]));
            text.push_str(rng.pick(gaps));
            text.push_str(rng.pick(quotes));
            text.push_str(rng.pick(values));
            text.push_str(rng.pick(quotes));
            text.push_str(rng.pick(ends));
        }
        files.push(text.into_bytes());
    }
    files
}

/// The tree the environment points into.
struct Tree {
    top: PathBuf,
    /// Values for a variable that names one directory.
    dirs: Vec<Vec<u8>>,
    /// Values for a variable that names a list.
    lists: Vec<Vec<u8>>,
    /// Working directories.
    cwds: Vec<Vec<u8>>,
    /// One that is made, entered and removed.
    gone: Vec<u8>,
    /// Values for `$PWD`: other names of the working directories, right and
    /// wrong ones.
    pwds: Vec<Vec<u8>>,
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.top);
    }
}

fn make_tree(rng: &mut Rng, what: &str) -> Tree {
    let top = std::env::temp_dir().join(format!("sd-oxide-path-{}-{what}", std::process::id()));
    let _ = std::fs::remove_dir_all(&top);
    std::fs::create_dir_all(&top).unwrap();
    let top = top.canonicalize().unwrap();
    let t = top.as_os_str().as_bytes().to_vec();
    let under = |name: &str| [&t, b"/".as_slice(), name.as_bytes()].concat();
    let mut dirs: Vec<Vec<u8>> = Vec::new();

    // configuration directories, and homes with one in them
    for (i, contents) in user_dirs_files(rng, &top).iter().enumerate() {
        let cfg = top.join(format!("cfg{i}"));
        let home = top.join(format!("home{i}"));
        std::fs::create_dir_all(&cfg).unwrap();
        std::fs::create_dir_all(home.join(".config")).unwrap();
        std::fs::write(cfg.join("user-dirs.dirs"), contents).unwrap();
        std::fs::write(home.join(".config/user-dirs.dirs"), contents).unwrap();
        dirs.push(under(&format!("cfg{i}")));
        dirs.push(under(&format!("home{i}")));
    }
    // a file that is a directory, one that is a symlink to itself, none at all
    std::fs::create_dir_all(top.join("cfgdir/user-dirs.dirs")).unwrap();
    std::fs::create_dir_all(top.join("cfgloop")).unwrap();
    std::os::unix::fs::symlink("user-dirs.dirs", top.join("cfgloop/user-dirs.dirs")).unwrap();
    std::fs::create_dir_all(top.join("cfgnone")).unwrap();
    std::fs::create_dir_all(top.join("tmp/sub")).unwrap();
    std::fs::write(top.join("file"), b"").unwrap();
    std::os::unix::fs::symlink("tmp", top.join("link")).unwrap();
    std::os::unix::fs::symlink("missing", top.join("dangling")).unwrap();
    for name in ["cfgdir", "cfgloop", "cfgnone", "tmp", "tmp/sub", "tmp/", "tmp/.", "tmp//sub", "tmp/../tmp", "tmp/./sub", "file", "file/x", "link", "dangling", "missing", "missing/deeper/"] {
        dirs.push(under(name));
    }
    for fixed in ["", "/", "//", "/.", "/..", ".", "relative", "relative/dir", "tmp", "/a//b/./c/", "/a/../b", "/ends/in/slash/", "/with space/and:colon", "/root", "/tmp", "/var/tmp", "/nonexistent"] {
        dirs.push(fixed.as_bytes().to_vec());
    }
    // not a valid path: a component that is too long, a path that is
    dirs.push([b"/x/".as_slice(), &[b'y'; 300]].concat());
    dirs.push(b"/z".repeat(2100));

    let mut lists: Vec<Vec<u8>> = Vec::new();
    for fixed in [
        "", ":", "::", "/a", "/a:/b", "/a::/b", ":/a", "/a:", "/a:/b:", "/a:/b::", "rel", "rel:/abs", "rel/sub:other:", "/a//b/:/c/.",
        "/a:/a", "/a:/b:/a:", ".", "..:/x", "/q'uote:\"dq\":back\\slash", "/usr/lib/systemd/system-generators:",
        "/run/systemd/user-generators:/etc/systemd/user-generators:", "/usr/lib/systemd/system-environment-generators/:",
        "/usr/local/bin:/usr/bin:/bin", "/etc/systemd/system:", "/usr/lib/systemd/user:/x:", "/etc/xdg", "/usr/local/share:/usr/share",
    ] {
        lists.push(fixed.as_bytes().to_vec());
    }
    lists.push([under("tmp"), b":".to_vec(), under("cfg1"), b":".to_vec()].concat());

    std::fs::create_dir_all(top.join("cwd")).unwrap();
    let cwds = vec![b"/".to_vec(), under("cwd"), under("tmp/sub")];
    std::os::unix::fs::symlink("cwd", top.join("cwdlink")).unwrap();
    let pwds = ["cwd", "cwdlink", "cwdlink/", "cwdlink/./", "tmp/sub", "link/sub", "link//sub/", "gone", "file"];
    let mut pwds: Vec<Vec<u8>> = pwds.iter().map(|name| under(name)).collect();
    pwds.extend(["", "/", ".", "..", "../sub", "../cwd", "/nonexistent"].map(|p| p.as_bytes().to_vec()));
    let gone = under("gone");
    Tree { top, dirs, lists, cwds, gone, pwds }
}

const SUFFIXES: &[Option<&[u8]>] = &[
    None,
    None,
    None,
    Some(b""),
    Some(b"foo"),
    Some(b"/foo"),
    Some(b"foo/"),
    Some(b"foo/."),
    Some(b"foo/bar"),
    Some(b"//foo//./bar//"),
    Some(b"../up"),
    Some(b"/"),
    Some(b"."),
    Some(b"./"),
    Some(b".."),
    Some(b"systemd/user"),
    Some(b"with space"),
    Some(b":"),
];

/// The types to ask for: all of them, the first numbers that are none,
/// and a few far away.
fn types() -> Vec<u64> {
    let mut t: Vec<u64> = (0..paths::MAX + 3).collect();
    t.extend([1000, u64::from(u32::MAX), 1 << 32, u64::MAX - 1, u64::MAX]);
    t
}

/// A case that is not left to chance: the variables that are set, and
/// whether the working directory is gone. The user is the first of the
/// list the test makes, one that has to be looked up.
#[derive(Default)]
struct Fixed {
    vars: Vec<(&'static str, Vec<u8>)>,
    gone: bool,
}

/// What each way to fail needs, so that every seed has it.
fn fixed_cases(tree: &Tree) -> Vec<Fixed> {
    let under = |name: &str| [tree.top.as_os_str().as_bytes(), b"/", name.as_bytes()].concat();
    let mut cases = vec![Fixed::default()];
    // every file of user_dirs_files() that is not random, and the ones that cannot be read
    let configs = (0..12).map(|i| format!("cfg{i}")).chain(["cfgdir", "cfgloop", "cfgnone", "file"].map(str::to_owned));
    for config in configs {
        cases.push(Fixed { vars: vec![("HOME", b"/home/u".to_vec()), ("XDG_CONFIG_HOME", under(&config))], gone: false });
    }
    // in a directory that is there, or it would only be missing
    let long = under(&"y".repeat(300));
    cases.push(Fixed { vars: vec![("HOME", b"/home/u".to_vec()), ("XDG_CONFIG_HOME", long)], gone: false });
    cases.push(Fixed { vars: vec![("SYSTEMD_GENERATOR_PATH", b":/a".to_vec())], gone: false });
    for var in ["SYSTEMD_UNIT_PATH", "SYSTEMD_GENERATOR_PATH", "XDG_CONFIG_DIRS"] {
        for (gone, pwd) in [(true, None), (false, Some(".")), (false, Some("cwdlink"))] {
            let mut vars = vec![("HOME", b"/home/u".to_vec()), (var, b"rel:/abs:".to_vec())];
            vars.extend(pwd.map(|p| ("PWD", if p == "." { b".".to_vec() } else { under(p) })));
            cases.push(Fixed { vars, gone });
        }
    }
    cases
}

/// The commands of one case: an environment, a user, a working directory,
/// and then both functions for every type.
fn case(rng: &mut Rng, tree: &Tree, root: bool, uids: &[u32], fixed: Option<&Fixed>, out: &mut Vec<String>) {
    // the value of a fixed case, else a random one
    let set = |var: &str, random: Option<&[u8]>| match fixed {
        Some(f) => f.vars.iter().find(|(name, _)| *name == var).map(|(_, value)| value.clone()),
        None => random.map(<[u8]>::to_vec),
    };
    for var in PATH_VARS {
        // mostly unset, so that the fallbacks behind a variable are reached
        let value = if rng.chance(3) { Some(tree.dirs[rng.below(tree.dirs.len())].as_slice()) } else { None };
        let value = set(var, value);
        let value = value.as_deref();
        out.push(format!("env {var} {}", arg(value)));
    }
    for var in LIST_VARS {
        let value = if rng.chance(3) { Some(tree.lists[rng.below(tree.lists.len())].as_slice()) } else { None };
        let value = set(var, value);
        let value = value.as_deref();
        out.push(format!("env {var} {}", arg(value)));
    }
    if root {
        let uid = match fixed {
            Some(_) => uids[0],
            None if rng.chance(2) => 0,
            None => uids[rng.below(uids.len())],
        };
        out.push(format!("uid {uid}"));
    }
    let value = if rng.chance(2) { Some(tree.pwds[rng.below(tree.pwds.len())].as_slice()) } else { None };
    out.push(format!("env PWD {}", arg(set("PWD", value).as_deref())));
    let gone = rng.chance(6);
    if fixed.map_or(gone, |f| f.gone) {
        out.push(format!("gone {}", arg(Some(&tree.gone))));
    } else {
        let cwd = if fixed.is_some() { 1 } else { rng.below(tree.cwds.len()) };
        out.push(format!("cd {}", arg(Some(&tree.cwds[cwd]))));
    }
    for t in types() {
        let suffix = SUFFIXES[rng.below(SUFFIXES.len())];
        out.push(format!("l {t} {}", arg(suffix)));
        let suffix = if rng.chance(2) { suffix } else { SUFFIXES[rng.below(SUFFIXES.len())] };
        out.push(format!("v {t} {}", arg(suffix)));
        if rng.chance(40) {
            out.push(format!("ln {t} {}", arg(suffix)));
            out.push(format!("vn {t} {}", arg(suffix)));
        }
    }
}

/// A user of the host's database that is not root or nobody and has a
/// home directory, if there is one.
fn host_user() -> Option<u32> {
    let passwd = std::fs::read("/etc/passwd").ok()?;
    passwd.split(|&c| c == b'\n').find_map(|line| {
        let fields: Vec<&[u8]> = line.split(|&c| c == b':').collect();
        let uid: u32 = std::str::from_utf8(fields.get(2)?).ok()?.parse().ok()?;
        (uid != 0 && uid != 65534 && fields.get(5)?.first() == Some(&b'/')).then_some(uid)
    })
}

#[test]
fn matches_upstream() {
    let Some(oracle) = BusOracle::path(300) else {
        return;
    };
    oracle.assert_libraries();
    let mut rng = Rng(oracle.seed);
    let tree = make_tree(&mut rng, "main");
    let root = std::fs::metadata("/proc/self").map(|m| m.uid() == 0).unwrap_or(false);
    // a user that is not in the database, nobody, one that cannot be, and one that is there
    let mut uids = vec![4_242_424, 65534, 65535];
    uids.extend(host_user());
    if !root {
        eprintln!("sd-path: not root, so the user database is asked for this user only");
    }

    let mut commands = Vec::new();
    for fixed in &fixed_cases(&tree) {
        case(&mut rng, &tree, root, &uids, Some(fixed), &mut commands);
    }
    for _ in 0..oracle.cases {
        case(&mut rng, &tree, root, &uids, None, &mut commands);
    }
    let script: String = commands.iter().map(|c| format!("{c}\n")).collect();
    let theirs = oracle.run(&script);
    let ours = oracle.run_on_ours(&script);
    assert_eq!(theirs.len(), commands.len(), "v263 answered {} of {} commands", theirs.len(), commands.len());
    assert_eq!(ours.len(), commands.len(), "ours answered {} of {} commands", ours.len(), commands.len());

    let (mut cases, mut differences) = (0usize, 0usize);
    let mut context: Vec<&str> = Vec::new();
    let mut results: BTreeMap<String, usize> = BTreeMap::new();
    for ((command, t), o) in commands.iter().zip(&theirs).zip(&ours) {
        let is_query = matches!(command.split(' ').next(), Some("l" | "v" | "ln" | "vn"));
        if !is_query {
            if command.starts_with("env HOME ") {
                context.clear();
            }
            context.push(command);
            assert_eq!(t, o, "{command}");
            assert_eq!(t, "0", "{command}");
            continue;
        }
        cases += 1;
        *results.entry(t.split(' ').next().unwrap_or("").to_owned()).or_default() += 1;
        if t != o {
            differences += 1;
            if differences <= 10 {
                let set: Vec<String> = context.iter().filter(|c| !c.ends_with(" -")).map(|c| readable(c, plain(c))).collect();
                eprintln!("DIFFERENCE for {}\n  with {}\n  v263: {}\n  ours: {}", readable(command, 2), set.join("; "), readable(t, 1), readable(o, 1));
            }
        }
    }
    eprintln!("sd-path: return values seen: {results:?}");
    // every way to fail has to be among the cases
    let mut wanted = vec!["0", "-2", "-6", "-12", "-20", "-21", "-22", "-36", "-40", "-95", "-105", "-123"];
    if root {
        wanted.push("-3");
    }
    eprintln!("sd-path: compared {cases} cases, {differences} differences");
    assert_eq!(differences, 0);
    for r in wanted {
        assert!(results.contains_key(r), "no case returned {r}");
    }
}
