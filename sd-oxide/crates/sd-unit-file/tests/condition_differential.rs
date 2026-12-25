// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for conditions and asserts: generated
//! `Condition…=` and `Assert…=` lines go to `systemd-analyze condition` of
//! systemd v263 and through ours (`settings::parse_conditions()`, then
//! `condition::condition_test_list()`), in the same environment and on the
//! same files. What the manager logs for each condition it tests
//! (`test.service: ConditionPathExists=/etc succeeded.`), in that order,
//! the two summaries (`Asserts succeeded.`, `Conditions failed.`) and the
//! exit status must match.
//!
//! The comparison runs under both manager scopes: the system manager
//! (`systemd-analyze condition`) and the user manager (`--user condition`,
//! with a sandbox `$HOME` and `$XDG_RUNTIME_DIR`). Almost every condition is
//! scope-independent; `ConditionCredential=` is the exception — the user
//! manager also searches the user's credential stores (under
//! `$XDG_CONFIG_HOME`, `$XDG_RUNTIME_DIR` and `$HOME/.local/lib`), which the
//! user scope exercises.
//!
//! The cases cover the ported types, each with its own generator: files of
//! every kind below a scratch directory, a kernel command line in
//! `$SYSTEMD_PROC_CMDLINE`, generated `os-release` and `machine-info` files
//! (`$SYSTEMD_OS_RELEASE`, `$SYSTEMD_ETC_MACHINE_INFO`) whose values meet
//! generated versions and `fnmatch()` patterns, this host's name, IDs,
//! users, groups, modules and CPUs, and the hardware conditions
//! (`Architecture`, `Memory`, `ACPower`, `Firmware`) read from this host. A
//! case is one to four lines, with `|` and `!` in front.
//!
//! Not compared: what the parser says about a line it drops (`(cmdline):
//! … path is not absolute`); the wording of those is not ported.
//!
//! `planted_bugs_are_noticed` runs the comparison with our side changed in
//! one way at a time and fails unless each change is noticed.
//!
//! Environment:
//! - `SD_ORACLE_ANALYZE`: `systemd-analyze` of v263. The test is skipped
//!   when it is unset.
//! - `SD_ORACLE_CASES`: cases (default 6000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, Rng};
use sd_unit_file::condition::{condition_test_list, Host};
use sd_unit_file::resolve::Scope;
use sd_unit_file::settings::{parse_conditions, Condition};
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::process::Command;

struct Settings {
    analyze: String,
    version: String,
    cases: usize,
    seed: u64,
}

fn settings(default_cases: usize) -> Option<Settings> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing conditions");
        return None;
    }
    let Ok(analyze) = std::env::var("SD_ORACLE_ANALYZE") else {
        eprintln!("SD_ORACLE_ANALYZE not set, not comparing conditions");
        return None;
    };
    let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
    let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let out = Command::new(&analyze).arg("--version").output().unwrap_or_else(|e| panic!("cannot run {analyze}: {e}"));
    let version = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned();
    eprintln!("oracle: {analyze}: {version}");
    Some(Settings { analyze, version, cases, seed })
}

/// The files the path conditions look at.
struct Scratch {
    dir: PathBuf,
    /// `ID=` and `VERSION_ID=` of each generated os-release file.
    os_releases: Vec<(Option<String>, String)>,
    /// `TAGS=` of each generated machine-info file.
    tags: Vec<Vec<String>>,
    _socket: std::os::unix::net::UnixListener,
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

const OS_RELEASES: usize = 24;
const MACHINE_INFOS: usize = 12;

fn scratch(tag: &str, rng: &mut Rng) -> Scratch {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("sdox-cond-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let w = |name: &str, content: &[u8]| std::fs::write(dir.join(name), content).unwrap();
    for d in ["empty", "hidden", "full", "backups", "locked"] {
        std::fs::create_dir_all(dir.join(d)).unwrap();
    }
    w("hidden/.x", b"");
    w("hidden/lost+found", b"");
    w("full/.x", b"");
    w("full/file", b"x");
    for n in ["a~", "b.bak", "c.dpkg-old", "d.rpmnew", "e.swp", "aquota.user", "f.x.old", "g.ucf-dist", "h.ignore"] {
        w(&format!("backups/{n}"), b"");
    }
    std::fs::create_dir_all(dir.join("almost")).unwrap();
    w("almost/.x", b"");
    w("almost/x.dpkg-old.keep", b"");
    w("zero", b"");
    w("data", b"data");
    w("script", b"#!/bin/sh\n");
    std::fs::set_permissions(dir.join("script"), std::fs::Permissions::from_mode(0o755)).unwrap();
    w("group-exec", b"x");
    std::fs::set_permissions(dir.join("group-exec"), std::fs::Permissions::from_mode(0o610)).unwrap();
    std::os::unix::fs::symlink("full", dir.join("to-dir")).unwrap();
    std::os::unix::fs::symlink("script", dir.join("to-script")).unwrap();
    std::os::unix::fs::symlink("nowhere", dir.join("dangling")).unwrap();
    std::os::unix::fs::symlink("zero", dir.join("to-zero")).unwrap();
    let socket = std::os::unix::net::UnixListener::bind(dir.join("socket")).unwrap();
    std::os::unix::fs::symlink("socket", dir.join("to-socket")).unwrap();
    // For NeedsUpdate: a directory whose `.updated` is newer than /usr (so
    // no update is needed) and one whose `.updated` is older (so one is).
    use std::time::{Duration, SystemTime};
    for (d, secs) in [("updated-new", 4_000_000_000u64), ("updated-old", 1)] {
        std::fs::create_dir_all(dir.join(d)).unwrap();
        let f = std::fs::File::create(dir.join(d).join(".updated")).unwrap();
        f.set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(secs)).unwrap();
    }
    // For Credential: a directory of regular files, one subdirectory and one
    // dangling symlink, that $CREDENTIALS_DIRECTORY can point at.
    std::fs::create_dir_all(dir.join("creds")).unwrap();
    std::fs::create_dir_all(dir.join("creds-enc")).unwrap();
    for n in ["mycred", "foo.cred", "db-password", "regular"] {
        w(&format!("creds/{n}"), b"secret");
    }
    w("creds-enc/enccred", b"secret");
    std::fs::create_dir_all(dir.join("creds/subdir")).unwrap();
    std::os::unix::fs::symlink("nowhere", dir.join("creds/dangling")).unwrap();
    // For the user scope's Credential: a sandbox home and the credential stores
    // the user manager searches — the configuration directory ($XDG_CONFIG_HOME),
    // the runtime directory ($XDG_RUNTIME_DIR) and the private library directory
    // ($HOME/.local/lib), each with a `credstore` and a `credstore.encrypted`.
    // Credentials placed here are found under `--user` but not the system scope.
    for base in ["xdg-config", "xdg-runtime", "home/.local/lib"] {
        std::fs::create_dir_all(dir.join(base).join("credstore")).unwrap();
        std::fs::create_dir_all(dir.join(base).join("credstore.encrypted")).unwrap();
    }
    w("xdg-config/credstore/cfgcred", b"secret");
    w("xdg-runtime/credstore/rtcred", b"secret");
    w("home/.local/lib/credstore/libcred", b"secret");
    w("xdg-config/credstore.encrypted/enccfgcred", b"secret");
    let mut os_releases = Vec::new();
    for i in 0..OS_RELEASES {
        let mut c = String::new();
        let id = (i % 6 != 5).then(|| value(rng));
        if let Some(id) = &id {
            // In single quotes every character but the quote stands for
            // itself; value() has no quote and no backslash.
            c.push_str(&format!("ID='{id}'\n"));
        }
        let v = version(rng);
        c.push_str(&format!("VERSION_ID={v}\n"));
        os_releases.push((id, v));
        if i % 3 == 0 {
            c.push_str(&format!("NAME=\"{}\"\n", value(rng)));
        }
        if i % 4 == 0 {
            c.push_str("EMPTY=\n");
        }
        if i == 7 {
            c.push_str("this line is no assignment\n");
        }
        w(&format!("os-release-{i}"), c.as_bytes());
    }
    let mut all_tags = Vec::new();
    for i in 0..MACHINE_INFOS {
        let tags: Vec<String> = match i {
            // A bare tag and an assignment of the same name are two tags,
            // and of two assignments the last one stays.
            2 => ["role=db", "role", "x=1", "x=2"].map(str::to_owned).to_vec(),
            3 => ["role", "x=2", "role=db", "x"].map(str::to_owned).to_vec(),
            _ => (0..rng.below(6)).map(|_| tag_word(rng)).collect(),
        };
        all_tags.push(if i < 2 { Vec::new() } else { tags.clone() });
        let c = match i {
            0 => String::new(),
            1 => "PRETTY_HOSTNAME=x\n".to_owned(),
            _ => format!("TAGS={}\n", tags.join(":")),
        };
        w(&format!("machine-info-{i}"), c.as_bytes());
    }
    Scratch { dir, os_releases, tags: all_tags, _socket: socket }
}

fn chars(rng: &mut Rng, alphabet: &[u8], max: usize) -> String {
    (0..rng.below(max + 1)).map(|_| alphabet[rng.below(alphabet.len())] as char).collect()
}

/// A value for a pattern to meet.
fn value(rng: &mut Rng) -> String {
    match rng.below(4) {
        0 => rng.pick(&["ubuntu", "fedora", "Debian", "a", "ab", "abc", "a.b", "a-b", "[", "]", "a]", "*", "?", "x*y"]).to_owned(),
        _ => chars(rng, b"abcABC012.-_[]*?!^:=", 5),
    }
}

/// A pattern for `fnmatch()`.
fn pattern(rng: &mut Rng) -> String {
    match rng.below(8) {
        0 => rng
            .pick(&[
                "*", "?", "a*", "*b", "a?c", "[abc]", "[!abc]", "[^abc]", "[a-c]*", "[[:alpha:]]*", "[[:digit:]]",
                "[[:upper:]][[:lower:]]*", "[[:nosuch:]]", "[[.a.]]", "[[.a.]-c]", "[[=a=]]", "[]]", "[a", "[a-", "a\\",
                "\\*", "[\\]]", "[a-]", "[]-a]", "[[:alpha:]", "[[:alphz:]]", "[[.ab.]]", "[[=a=]", "[!]a]", "*[*", "[--0]",
                "[[.-.]-0]", "[a-[.c.]]", "[[:space:][:punct:]]", "[[:xdigit:]][[:alnum:]]", "[[:blank:][:cntrl:]]x",
                "[[:graph:]][[:print:]]", "ubuntu", "U*", "*[!a-z]*", "[[:alpha:]a", "[[=a=]b", "[[.a.]b", "[a[:digit:]]",
                "[[:digit:]-z]", "[z-a]", "[a-\\c]", "[\\a-c]",
            ])
            .to_owned(),
        _ => chars(rng, b"abcAB01.-*?[]!^:=\\", 7),
    }
}

/// A version string.
fn version(rng: &mut Rng) -> String {
    match rng.below(6) {
        0 => rng
            .pick(&["", "1", "1.0", "1.0-1", "1.0~rc1", "1.0^post1", "24.04", "263", "263.1", "263~rc1", "0263", "5.15.0-91-generic", "40", "a", "1a", "1.a"])
            .to_owned(),
        _ => chars(rng, b"0012349ab.-~^_", 7),
    }
}

/// A pattern made from `value`, so that it often matches it: characters
/// kept, escaped, or replaced by a wildcard or a bracket expression that
/// holds them (or just misses them).
fn derive_pattern(rng: &mut Rng, value: &str) -> String {
    let mut p = String::new();
    for c in value.chars() {
        let special = matches!(c, '*' | '?' | '[' | ']' | '\\' | '!' | '^' | '-' | ':' | '=' | '.');
        let next = char::from_u32(c as u32 + 1).unwrap_or(c);
        let prev = char::from_u32((c as u32).saturating_sub(1).max(1)).unwrap_or(c);
        match rng.below(24) {
            0..=7 => p.push(c),
            8 | 9 => {
                p.push('\\');
                p.push(c);
            }
            10 | 11 => p.push('?'),
            12 | 13 => p.push('*'),
            14 if !special => p.push_str(&format!("[{c}]")),
            15 if !special => p.push_str(&format!("[{prev}-{next}]")),
            16 if !special => p.push_str(&format!("[!{next}]")),
            17 if !special => p.push_str(&format!("[^{c}]")),
            18 => p.push_str(rng.pick(&[
                "[[:alpha:]]", "[[:digit:]]", "[[:alnum:]]", "[[:upper:]]", "[[:lower:]]", "[[:punct:]]", "[[:graph:]]",
                "[[:print:]]", "[[:xdigit:]]", "[![:space:]]", "[![:cntrl:][:blank:]]",
            ])),
            19 if !special => p.push_str(&format!("[[.{c}.]]")),
            20 if !special => p.push_str(&format!("[[={c}=]]")),
            21 if !special => p.push_str(&format!("[x{c}-{next}y]")),
            22 => p.push_str(&format!("[\\{c}]")),
            23 => p.push_str("[]*?[]"),
            _ => p.push(next),
        }
    }
    match rng.below(8) {
        0 => p.push('*'),
        1 => p.insert(0, '*'),
        2 => p.push('?'),
        3 => p.push('['),
        _ => {}
    }
    p
}

/// A version near `v`.
fn derive_version(rng: &mut Rng, v: &str) -> String {
    let mut b: Vec<u8> = v.bytes().collect();
    for _ in 0..rng.below(3) {
        let i = rng.below(b.len() + 1);
        match rng.below(7) {
            0 => b.insert(i, b'0'),
            1 => b.insert(i, *rng.pick(&[&b'.', &b'-', &b'~', &b'^', &b'_'])),
            2 => b.insert(i, *rng.pick(&[&b'1', &b'9', &b'a', &b'b'])),
            3 if i < b.len() => {
                b.remove(i);
            }
            4 if i < b.len() && b[i].is_ascii_digit() => b[i] = b'0' + (b[i] - b'0' + 1) % 10,
            5 if i < b.len() => b[i] = *rng.pick(&[&b'.', &b'-', &b'~', &b'^']),
            _ => {}
        }
    }
    String::from_utf8_lossy(&b).into_owned()
}

/// For `extract_first_word()` with `EXTRACT_UNQUOTE` to hand on as it is.
fn quote_word(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        if matches!(c, '\\' | '\'' | '"' | ' ' | '\t') {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// A case of many triggering conditions, each of which is tested and
/// logged: patterns against one value, or versions against one version.
fn battery(rng: &mut Rng, scratch: &Scratch, host: &HostFacts, env: &mut BTreeMap<String, Vec<u8>>) -> Vec<Vec<u8>> {
    let d = scratch.dir.display();
    let n = 8 + rng.below(17);
    let i = rng.below(OS_RELEASES);
    let (id, ver) = &scratch.os_releases[i];
    env.insert("SYSTEMD_OS_RELEASE".into(), format!("{d}/os-release-{i}").into_bytes());
    let id = id.clone().unwrap_or_default();
    let which = rng.below(6);
    (0..n)
        .map(|_| {
            let line = match which {
                0 | 1 => {
                    let pat = if rng.below(5) == 0 { pattern(rng) } else { derive_pattern(rng, &id) };
                    format!("ConditionOSRelease=|{}ID{}{}", rng.pick(&["", "", "!"]), rng.pick(&["$=", "$=", "!$="]), quote_word(&pat))
                }
                2 | 3 => {
                    let v = if rng.below(4) == 0 { version(rng) } else { derive_version(rng, ver) };
                    format!("ConditionOSRelease=|VERSION_ID{}{}", rng.pick(&["<", "<=", "==", "!=", "<>", ">=", ">", "="]), quote_word(&v))
                }
                4 => {
                    let v = if rng.below(2) == 0 { derive_version(rng, "263") } else { derive_version(rng, &host.kernel) };
                    let subject = rng.pick(&["systemd", "kernel", ""]);
                    format!("ConditionVersion=|{subject}{}{}", rng.pick(&["<", "<=", "==", "!=", "<>", ">=", ">", "=", "$=", " "]), quote_word(&v))
                }
                _ => {
                    let name = if rng.below(2) == 0 { host.hostname.to_uppercase() } else { host.hostname.clone() };
                    format!("ConditionHost=|{}", derive_pattern(rng, &name))
                }
            };
            line.replace('%', "%%").into_bytes()
        })
        .collect()
}

fn tag_word(rng: &mut Rng) -> String {
    match rng.below(5) {
        0 => rng.pick(&["prod", "role=db", "role=web", "x", "-bad", "bad-", "b.=x", "=x", "a b", "A1", "zone=eu-1", ""]).to_owned(),
        _ => chars(rng, b"abAB01-.=", 5),
    }
}

struct Case {
    env: BTreeMap<String, Vec<u8>>,
    lines: Vec<Vec<u8>>,
}

/// What this host has, for the generators to aim at.
struct HostFacts {
    hostname: String,
    machine_id: String,
    boot_id: String,
    kernel: String,
    /// The user this process runs as, by number, and those of /etc/passwd.
    users: Vec<String>,
    /// The groups this process is in, by number, and those of /etc/group.
    groups: Vec<String>,
    modules: Vec<String>,
}

/// The numbers after `key` in /proc/self/status.
fn own_ids(key: &str) -> Vec<String> {
    std::fs::read_to_string("/proc/self/status")
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.strip_prefix(key))
        .flat_map(|l| l.split_whitespace().map(str::to_owned))
        .collect()
}

fn host_facts() -> HostFacts {
    let read = |p: &str| std::fs::read_to_string(p).unwrap_or_default().trim().to_owned();
    let names = |p: &str| -> Vec<String> {
        std::fs::read_to_string(p)
            .unwrap_or_default()
            .lines()
            .filter_map(|l| l.split(':').next().map(str::to_owned))
            .filter(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-' || c == b'_'))
            .take(12)
            .collect()
    };
    let mut modules: Vec<String> =
        std::fs::read_dir("/sys/module").map(|d| d.filter_map(|e| e.ok()?.file_name().into_string().ok()).collect()).unwrap_or_default();
    modules.sort();
    modules.truncate(40);
    HostFacts {
        hostname: read("/proc/sys/kernel/hostname"),
        machine_id: read("/etc/machine-id"),
        boot_id: read("/proc/sys/kernel/random/boot_id"),
        kernel: read("/proc/sys/kernel/osrelease"),
        // The process's own come first and are always there: an ordinary user
        // is rarely among the first of /etc/passwd and /etc/group.
        users: own_ids("Uid:").into_iter().take(1).chain(names("/etc/passwd")).collect(),
        groups: own_ids("Gid:").into_iter().take(1).chain(own_ids("Groups:").into_iter().take(4)).chain(names("/etc/group")).collect(),
        modules,
    }
}

fn mutate_case(rng: &mut Rng, s: &str) -> String {
    let mut b: Vec<u8> = s.bytes().collect();
    if b.is_empty() {
        return String::new();
    }
    let i = rng.below(b.len());
    match rng.below(5) {
        0 => b[i] = b[i].to_ascii_uppercase(),
        1 => b[i] = b'?',
        2 => {
            b.truncate(i);
            b.push(b'*');
        }
        3 => b[i] = b'x',
        _ => {
            b.remove(i);
        }
    }
    String::from_utf8_lossy(&b).into_owned()
}

const OPERATORS: &[&str] = &["<", "<=", "=", "==", "!=", "<>", ">=", ">", "$=", "!$=", "", " ", "= ", ">= ", "lt", "~"];

/// One `Type=parameter`, and the environment it wants.
fn one(rng: &mut Rng, scratch: &Scratch, host: &HostFacts, env: &mut BTreeMap<String, Vec<u8>>) -> (String, String) {
    let d = scratch.dir.display();
    let path = |rng: &mut Rng| -> String {
        let name = rng.pick(&[
            "empty", "hidden", "full", "backups", "almost", "zero", "data", "script", "group-exec", "to-dir", "to-script",
            "dangling", "to-zero", "socket", "to-socket", "nowhere", "data/below", "full/file", "to-dir/file", "full/.x",
        ]);
        match rng.below(12) {
            0 => rng.pick(&["/", "/etc", "/etc/passwd", "/bin/sh", "/proc/self", "/dev/null", "/dev/log", "/nonexistent", "relative", "/a/../b", ""]).to_owned(),
            1 => format!("{d}//{name}/"),
            _ => format!("{d}/{name}"),
        }
    };
    // A path for the mount, read-write and encrypted tests: real mount
    // points, directories and files below the scratch tree, and misses.
    let syspath = |rng: &mut Rng| -> String {
        match rng.below(12) {
            0 => "/".to_owned(),
            1 => "/proc".to_owned(),
            2 => "/sys".to_owned(),
            3 => "/dev".to_owned(),
            4 => "/dev/shm".to_owned(),
            5 => "/proc/self".to_owned(),
            6 => format!("{d}"),
            7 => format!("{d}/full"),
            8 => format!("{d}/zero"),
            9 => "/nonexist-xyz".to_owned(),
            10 => rng.pick(&["/usr", "/etc", "/tmp", "/var", "/run", "/opt"]).to_owned(),
            _ => format!("{d}/{}", rng.pick(&["data", "script", "to-dir", "dangling", "empty", "to-zero"])),
        }
    };
    // Arms 18 and 28 fall through to CPUs.
    match rng.below(34) {
        0 => ("PathExists".into(), path(rng)),
        1 => ("PathIsDirectory".into(), path(rng)),
        2 => ("PathIsSymbolicLink".into(), path(rng)),
        3 => ("PathIsSocket".into(), path(rng)),
        4 => ("DirectoryNotEmpty".into(), path(rng)),
        5 => ("FileNotEmpty".into(), path(rng)),
        6 => ("FileIsExecutable".into(), path(rng)),
        7 => {
            let mut names: Vec<String> = host.modules.clone();
            names.extend(["nosuchmodule", "a/b", "..", ".", "", "no-such-module"].map(str::to_owned));
            let n = names[rng.below(names.len())].clone();
            ("KernelModuleLoaded".into(), if rng.below(4) == 0 { n.replace('_', "-") } else { n })
        }
        8 => {
            let cmdline = rng.pick(&[
                "quiet root=/dev/sda1 ro",
                "quiet",
                "",
                "a=b a=c \"quoted word\" x='y z'",
                "root=UUID=1234 rootflags=subvol=@ rd.break",
                "trailing\\",
                "\"unbalanced",
                "foo=bar\tbaz  qux=",
            ]);
            if rng.below(8) != 0 {
                env.insert("SYSTEMD_PROC_CMDLINE".into(), cmdline.as_bytes().to_vec());
            }
            let p = rng.pick(&[
                "quiet", "root", "root=/dev/sda1", "root=", "ro", "r", "a", "a=b", "a=c", "x", "x=y z", "quoted word", "qux", "qux=", "rd.break",
                "rootflags=subvol=@", "rootflags", "baz", "nomodule", "console", "trailing\\", "",
            ]);
            ("KernelCommandLine".into(), p.to_owned())
        }
        9 => {
            let subject = rng.pick(&["systemd", "kernel", "", "systemd ", "kernel ", "systemd", "other"]);
            let n = rng.below(3) + 1;
            let mut p = String::from(subject);
            for i in 0..n {
                let op = rng.pick(OPERATORS);
                let v = match rng.below(6) {
                    0 => "263".to_owned(),
                    1 => host.kernel.clone(),
                    2 => mutate_case(rng, &host.kernel),
                    3 => pattern(rng),
                    _ => version(rng),
                };
                if i > 0 || rng.below(3) == 0 {
                    p.push(' ');
                }
                p.push_str(op);
                p.push_str(&v);
            }
            (rng.pick(&["Version", "KernelVersion", "Version"]).to_owned(), p)
        }
        10 => {
            if rng.below(12) != 0 {
                let i = rng.below(OS_RELEASES + 1);
                env.insert("SYSTEMD_OS_RELEASE".into(), format!("{d}/os-release-{i}").into_bytes());
            }
            let n = rng.below(3) + 1;
            let exprs: Vec<String> = (0..n)
                .map(|_| {
                    let key = rng.pick(&["ID", "VERSION_ID", "NAME", "EMPTY", "MISSING", "1BAD", "bad-key", ""]);
                    let op = rng.pick(OPERATORS);
                    let v = match rng.below(3) {
                        0 => pattern(rng),
                        1 => value(rng),
                        _ => version(rng),
                    };
                    format!("{key}{op}{v}")
                })
                .collect();
            ("OSRelease".into(), exprs.join(" "))
        }
        11 => {
            let mut known: &[String] = &[];
            if rng.below(12) != 0 {
                let i = rng.below(MACHINE_INFOS + 1);
                env.insert("SYSTEMD_ETC_MACHINE_INFO".into(), format!("{d}/machine-info-{i}").into_bytes());
                known = scratch.tags.get(i).map_or(&[], Vec::as_slice);
            }
            let p = match rng.below(4) {
                0 => tag_word(rng),
                1 => pattern(rng),
                _ if known.is_empty() => tag_word(rng),
                2 => known[rng.below(known.len())].clone(),
                _ => {
                    let tag = &known[rng.below(known.len())];
                    derive_pattern(rng, tag)
                }
            };
            ("MachineTag".into(), p)
        }
        12 => {
            for _ in 0..rng.below(3) {
                let name = rng.pick(&["FOO", "FOOBAR", "BAR", "EMPTY", "A"]);
                let val = rng.pick(&["", "1", "bar", "a=b", "x y"]);
                env.insert(name.to_owned(), val.as_bytes().to_vec());
            }
            let p = rng.pick(&["FOO", "FOO=", "FOO=1", "FOO=bar", "FOOBAR", "BAR=a=b", "BAR=a", "A", "A=x y", "EMPTY", "EMPTY=", "MISSING", "LC_ALL", "LC_ALL=C", "FO", "="]);
            ("Environment".into(), p.to_owned())
        }
        13 => {
            if rng.below(3) == 0 {
                let u = rng.pick(&["root", "nobody", "daemon", "someone", ""]);
                env.insert("USER".into(), u.as_bytes().to_vec());
            }
            let mut names: Vec<String> = host.users.clone();
            names.extend(["root", "nobody", "@system", "0", "1", "65534", "65535", "4294967295", "00", "+0", " 0", "someone", "@other", "-1", "99999999999", ""].map(str::to_owned));
            ("User".into(), names[rng.below(names.len())].clone())
        }
        14 => {
            let mut names: Vec<String> = host.groups.clone();
            names.extend(["root", "nobody", "nogroup", "0", "1", "65534", "65535", "00", "somegroup", ""].map(str::to_owned));
            ("Group".into(), names[rng.below(names.len())].clone())
        }
        15 => {
            let dashed = |id: &str| -> String {
                if id.len() != 32 {
                    return id.to_owned();
                }
                format!("{}-{}-{}-{}-{}", &id[..8], &id[8..12], &id[12..16], &id[16..20], &id[20..])
            };
            let p = match rng.below(10) {
                0 => host.hostname.clone(),
                1 => host.hostname.to_uppercase(),
                2 | 3 => mutate_case(rng, &host.hostname),
                4 => host.machine_id.clone(),
                5 => dashed(&host.machine_id),
                6 => host.boot_id.clone(),
                7 => host.boot_id.replace('-', ""),
                8 => rng.pick(&["00000000000000000000000000000000", "ffffffffffffffffffffffffffffffff", "0123456789abcdef0123456789abcdef", "urn:uuid:01234567-89ab-cdef-0123-456789abcdef"]).to_owned(),
                _ => pattern(rng),
            };
            ("Host".into(), p)
        }
        16 => {
            let pct = rng.pick(&["0%", "100%", "50%", "1%", "99%", "12.5%", "33.33%", "5‰", "7‱", "101%", "50", "%", "x%", "25%", "75%", "10%", "90%"]);
            let p = match rng.below(5) {
                0 => format!("{} {pct}", chars(rng, b"abc-_.01", 6)),
                1 => format!("a {pct} b"),
                2 => format!("  {pct}  "),
                _ => pct.to_owned(),
            };
            ("Fraction".into(), p)
        }
        17 => {
            if rng.below(2) == 0 {
                let v = rng.pick(&["1", "0", "yes", "no", "maybe", ""]);
                env.insert("SYSTEMD_FIRST_BOOT".into(), v.as_bytes().to_vec());
            }
            ("FirstBoot".into(), rng.pick(&["yes", "no", "true", "false", "1", "0", "on", "off", "maybe", ""]).to_owned())
        }
        19 => {
            let names = [
                "empty", "full", "hidden", "backups", "almost", "zero", "data", "script", "group-exec", "to-dir",
                "to-script", "dangling", "to-zero", "socket", "to-socket",
            ];
            let p = match rng.below(18) {
                0 => format!("{d}/*"),
                1 => format!("{d}/.*"),
                2 => format!("{d}/{}*", rng.pick(&["f", "e", "d", "s", "z", "t", "b", "a", "x", "nomatch"])),
                3 => format!("{d}/*{}", rng.pick(&["y", "a", "o", "e", "z", "t"])),
                4 => format!("{d}/?{}", rng.pick(&["mpty", "ull", "ata", "ero", "idden"])),
                5 => format!("{d}/[a-z]*"),
                6 => format!("{d}/[fdsz]*"),
                7 => format!("{d}/[!.]*"),
                8 => format!("{d}/[.]*"),
                9 => format!("{d}/{}", rng.pick(&names)),
                10 => format!("{d}/full/*"),
                11 => format!("{d}/*/*"),
                12 => format!("{d}/{{full,empty}}/*"),
                13 => format!("{d}/{{nope1,nope2}}"),
                14 => format!("{d}/f{{ull,oo}}"),
                15 => format!("{d}/\\*"),
                16 => rng.pick(&["/etc/*", "/dev/*", "/proc/*", "/nonexist-xyz/*", "/", "/etc", "/etc/hos?s"]).to_owned(),
                _ => format!("{d}/nomatch-xyz*"),
            };
            ("PathExistsGlob".into(), p)
        }
        20 => ("PathIsMountPoint".into(), syspath(rng)),
        21 => {
            // Also reach read-only mounts, where they exist on the host.
            let p = if rng.below(3) == 0 {
                rng.pick(&["/opt/rclone", "/mnt/skills/public", "/mnt/skills/examples", "/opt/claude-code", "/usr", "/proc"]).to_owned()
            } else {
                syspath(rng)
            };
            ("PathIsReadWrite".into(), p)
        }
        22 => ("PathIsEncrypted".into(), syspath(rng)),
        23 => {
            if rng.below(2) == 0 {
                let base = rng.pick(&["quiet ro", "quiet", "", "ro quiet splash"]);
                let extra = match rng.below(3) {
                    0 => " systemd.condition_needs_update",
                    1 => rng.pick(&[
                        " systemd.condition_needs_update=1",
                        " systemd.condition_needs_update=0",
                        " systemd.condition_needs_update=yes",
                        " systemd.condition_needs_update=maybe",
                    ]),
                    _ => "",
                };
                env.insert("SYSTEMD_PROC_CMDLINE".into(), format!("{base}{extra}").into_bytes());
            }
            if rng.below(4) == 0 {
                env.insert("SYSTEMD_IN_INITRD".into(), rng.pick(&["1", "0", "yes", "no"]).as_bytes().to_vec());
            }
            let p = match rng.below(8) {
                0 => "/usr".to_owned(),
                1 => format!("{d}"),
                2 => format!("{d}/updated-new"),
                3 => format!("{d}/updated-old"),
                4 => format!("{d}/full"),
                5 => format!("{d}/zero"),
                6 => "/nonexist-xyz".to_owned(),
                _ => rng.pick(&["/opt/rclone", "/mnt/skills/public", "/etc", "/var", "/run"]).to_owned(),
            };
            ("NeedsUpdate".into(), p)
        }
        24 => {
            // uname arch "x86-64" on this host; "native" and the matching
            // name hold, every other known or unknown name does not.
            let p = rng.pick(&[
                "native", "x86-64", "x86", "arm64", "arm", "ppc64", "ppc64-le", "s390x", "mips", "riscv64", "sparc64",
                "x86_64", "amd64", "frobnicate", "X86-64",
            ]);
            ("Architecture".into(), p.to_owned())
        }
        25 => {
            // Firmware reads /sys directly; here every sub-case is false,
            // and a malformed smbios expression is an error.
            let p = rng.pick(&[
                "device-tree",
                "uefi",
                "device-tree-compatible(foo)",
                "device-tree-compatible(simple-bus)",
                "device-tree-compatible(foo",
                "smbios-field(sys_vendor=QEMU)",
                "smbios-field(product_name$=*)",
                "smbios-field(board_vendor!$=none)",
                "smbios-field(chassis_type = 3)",
                "smbios-field(x)",
                "smbios-field()",
                "smbios-field(bad/name=v)",
                "smbios-field(sys_vendor=QEMU",
                "smbios-field(sys vendor=x)",
                "foobar",
                "",
            ]);
            ("Firmware".into(), p.to_owned())
        }
        26 => {
            // on_ac_power() is true here (no power supply); a boolean holds
            // or not accordingly, and a non-boolean is an error.
            ("ACPower".into(), rng.pick(&["yes", "no", "true", "false", "1", "0", "on", "off", "maybe", "x"]).to_owned())
        }
        27 => {
            let op = rng.pick(&["<", "<=", "=", "==", "!=", "<>", ">=", ">", "", " "]);
            // Sizes well clear of this host's memory, so the comparison is
            // decided the same way on both sides regardless of page rounding.
            let n = rng.pick(&[
                "0", "1", "1K", "1M", "1G", "2G", "8G", "64G", "128G", "1T", "1P", "8E", "1024E", "x", "1Q", "-1", " 1G", "1G ",
            ]);
            ("Memory".into(), format!("{op}{n}"))
        }
        29 => {
            // Security: `measured-os` reaches both outcomes through the env
            // and kernel-command-line overrides; every other sub-case reads
            // /sys and is false here. `cvm` is not generated (it is deferred,
            // needing CPUID).
            let sec = rng.pick(&[
                "selinux", "smack", "apparmor", "audit", "ima", "tomoyo", "uefi-secureboot", "tpm2", "measured-uki",
                "measured-os", "measured-os", "measured-os", "bogus", "",
            ]);
            if sec == "measured-os" {
                match rng.below(3) {
                    0 => {
                        env.insert("SYSTEMD_FORCE_MEASURE".into(), rng.pick(&["1", "0", "yes", "no", "maybe", ""]).as_bytes().to_vec());
                    }
                    1 => {
                        env.insert(
                            "SYSTEMD_PROC_CMDLINE".into(),
                            rng.pick(&["systemd.tpm2_measured_os=1", "systemd.tpm2_measured_os=0", "systemd.tpm2_measured_os", "quiet"]).as_bytes().to_vec(),
                        );
                    }
                    _ => {}
                }
            }
            ("Security".into(), sec.to_owned())
        }
        30 => {
            // Capability: low numbers and names in the bounding set hold, the
            // high ones do not, and an unknown name or out-of-range number is
            // an error.
            let mut names: Vec<String> = (0..=40).map(|n| n.to_string()).collect();
            names.extend(
                [
                    "cap_chown", "CAP_CHOWN", "cap_kill", "cap_sys_admin", "cap_net_bind_service", "cap_audit_read",
                    "cap_checkpoint_restore", "Cap_Sys_Admin", "62", "61", "63", "99", "-1", "0x4", "04", "chown",
                    "cap_bogus", "cap_",
                ]
                .map(str::to_owned),
            );
            ("Capability".into(), names[rng.below(names.len())].clone())
        }
        31 => {
            // Credential: $CREDENTIALS_DIRECTORY points at a filled directory
            // most of the time; sometimes it is unset or an invalid value.
            match rng.below(8) {
                0 => {}
                1 => {
                    env.insert("CREDENTIALS_DIRECTORY".into(), b"relative/dir".to_vec());
                }
                2 => {
                    env.insert("CREDENTIALS_DIRECTORY".into(), b"/etc/../etc".to_vec());
                }
                _ => {
                    env.insert("CREDENTIALS_DIRECTORY".into(), format!("{d}/creds").into_bytes());
                }
            }
            if rng.below(3) == 0 {
                env.insert("ENCRYPTED_CREDENTIALS_DIRECTORY".into(), format!("{d}/creds-enc").into_bytes());
            }
            let name = rng.pick(&[
                "mycred", "foo.cred", "db-password", "regular", "enccred", "subdir", "dangling", "missing", "nope",
                "has:colon", "has/slash", "..", ".", "a b", "a~b",
                // Found only via the user scope's credential stores.
                "cfgcred", "rtcred", "libcred", "enccfgcred",
            ]);
            ("Credential".into(), name.to_owned())
        }
        32 => {
            // ControlGroupController: `v2`/`v1` are decided outright; every
            // real controller errors here (no unified hierarchy at
            // /sys/fs/cgroup), as it does upstream.
            let p = rng.pick(&[
                "v2", "v1", "v2", "v1", "cpu", "memory", "io", "pids", "cpuset", "blkio", "devices", "blah", "bogus",
                "cpu io", "cpu bogus", "v2x", "v1x",
            ]);
            ("ControlGroupController".into(), p.to_owned())
        }
        33 => {
            // MemoryPressure / CPUPressure / IOPressure. The threshold is
            // `[SLICE:]PERCENT[/TIMESPAN]`; the condition holds when the
            // pressure is at or below it. The cases are built so the result
            // cannot depend on the exact reading, which drifts between the
            // two sides' reads (see the comment on PRESSURE below).
            let kind = rng.pick(&["MemoryPressure", "CPUPressure", "IOPressure"]);
            let timespan = rng.pick(&["", "", "/10sec", "/1min", "/5min"]);
            let p = match rng.below(12) {
                // Held: 100% is the maximum the kernel ever reports, so the
                // pressure can never exceed it and the condition always holds,
                // whatever either side reads and whichever window is chosen.
                0..=2 => format!("100%{timespan}"),
                3 => rng.pick(&["100.00%", "100.0%"]).to_owned(),
                // Not held on a loaded resource: 0% over the default (5-minute)
                // window. On this busy host cpu and io keep a 5-minute average
                // comfortably above zero, so both sides read a value above the
                // threshold and the comparison lands the same way. Memory
                // pressure is idle (exactly 0.00), where 0% would hold — a
                // boundary we avoid, so for memory use the always-held 100%.
                4..=6 => {
                    if kind == "MemoryPressure" {
                        "100%".to_owned()
                    } else {
                        rng.pick(&["0%", "0.00%"]).to_owned()
                    }
                }
                // Errors, with the same errno on both sides: a bad percentage
                // (EINVAL), one out of range (ERANGE), and a bad timespan
                // (EINVAL, before the percentage is even parsed).
                7 => "x%".to_owned(),
                8 => "101%".to_owned(),
                9 => rng.pick(&["50%/9sec", "50%/2min", "10%/30sec"]).to_owned(),
                // The cgroup (slice) form. There is no unified hierarchy at
                // /sys/fs/cgroup here, so cg_mask_supported() fails and the
                // condition errors (ENOENT) on both sides before any pressure
                // file is read, whatever the slice or threshold.
                _ => {
                    let slice = rng.pick(&["system.slice", "user.slice", "foo.slice", "a-b.slice", "machine.slice", "init.scope"]);
                    let val = rng.pick(&["50%", "100%", "0%", "50%/10sec"]);
                    format!("{slice}:{val}")
                }
            };
            (kind.to_owned(), p)
        }
        _ => {
            let op = rng.pick(&["<", "<=", "=", "==", "!=", "<>", ">=", ">", "", "$=", " "]);
            let n = rng.pick(&["0", "1", "2", "3", "4", "5", "8", "64", "1000", "0x4", "0b100", "+0b100", "0b0b100", "0b -1", "0b +100", "0o4", "04", "+4", " 4", "4 ", "x", "", "-1", "4294967296"]);
            ("CPUs".into(), format!("{op}{n}"))
        }
    }
}

fn generate(rng: &mut Rng, scratch: &Scratch, host: &HostFacts, scope: Scope) -> Case {
    let mut env: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    env.insert("LC_ALL".into(), b"C".to_vec());
    env.insert("SYSTEMD_LOG_LEVEL".into(), b"info".to_vec());
    env.insert("SYSTEMD_LOG_TARGET".into(), b"console".to_vec());
    if scope == Scope::User {
        // The user manager needs $XDG_RUNTIME_DIR to start at all; a sandbox
        // $HOME keeps its state, cache and private library directories off the
        // real home. The configuration directory ($XDG_CONFIG_HOME), the
        // runtime directory ($XDG_RUNTIME_DIR) and the private library
        // directory ($HOME/.local/lib) are where the user scope's
        // ConditionCredential= looks for its credential stores.
        let d = scratch.dir.display();
        env.insert("HOME".into(), format!("{d}/home").into_bytes());
        env.insert("XDG_RUNTIME_DIR".into(), format!("{d}/xdg-runtime").into_bytes());
        env.insert("XDG_CONFIG_HOME".into(), format!("{d}/xdg-config").into_bytes());
    }
    if rng.below(5) == 0 {
        let lines = battery(rng, scratch, host, &mut env);
        return Case { env, lines };
    }
    let n = match rng.below(6) {
        0 | 1 => 1,
        2 | 3 => 2,
        4 => 3,
        _ => 4,
    };
    let lines = (0..n)
        .map(|_| {
            let (kind, parameter) = one(rng, scratch, host, &mut env);
            // Firmware has only a Condition form upstream, no AssertFirmware.
            let what = if kind != "Firmware" && rng.below(3) == 0 { "Assert" } else { "Condition" };
            let marks = rng.pick(&["", "", "", "!", "|", "|!", "|", "!"]);
            // Specifiers are expanded: write a literal `%` as `%%`.
            format!("{what}{kind}={marks}{}", parameter.replace('%', "%%")).into_bytes()
        })
        .collect();
    Case { env, lines }
}

/// What both sides are compared on.
#[derive(PartialEq, Eq, Debug)]
struct Outcome {
    lines: Vec<Vec<u8>>,
    success: bool,
}

fn theirs(s: &Settings, case: &Case, scope: Scope) -> Outcome {
    let mut cmd = Command::new(&s.analyze);
    if scope == Scope::User {
        cmd.arg("--user");
    }
    let out = cmd
        .arg("condition")
        .args(case.lines.iter().map(|l| OsStr::from_bytes(l)))
        .env_clear()
        .envs(case.env.iter().map(|(k, v)| (k, OsStr::from_bytes(v))))
        .output()
        .unwrap_or_else(|e| panic!("cannot run {}: {e}", s.analyze));
    let lines = out
        .stderr
        .split(|&c| c == b'\n')
        .filter(|l| l.starts_with(b"test.service: ") || l.starts_with(b"Asserts ") || l.starts_with(b"Conditions "))
        .map(<[u8]>::to_vec)
        .collect();
    Outcome { lines, success: out.status.success() }
}

/// A bug planted in our side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mutation {
    /// The conditions are tested in the order of the file.
    FileOrder,
    /// `!` is not applied.
    NoNegate,
    /// `|` is not seen.
    NoTrigger,
    /// A condition that cannot be tested counts as false.
    ErrorIsFalse,
    /// A list with only triggering conditions that all fail holds.
    TriggersOptional,
}

const MUTATIONS: &[Mutation] =
    &[Mutation::FileOrder, Mutation::NoNegate, Mutation::NoTrigger, Mutation::ErrorIsFalse, Mutation::TriggersOptional];

fn ours(case: &Case, mutation: Option<Mutation>, scope: Scope) -> Outcome {
    let getenv = |name: &str| case.env.get(name).cloned();
    let environment: Vec<Vec<u8>> = case.env.iter().map(|(k, v)| [k.as_bytes(), b"=", v.as_slice()].concat()).collect();
    let host = Host { scope, getenv: &getenv, environment: &environment };
    let unit = parse_conditions(scope, &case.lines, &getenv).expect("the lines are conditions");
    let mut lines = Vec::new();
    let mut success = true;
    for (list, prefix, what) in [(&unit.asserts, "Assert", "Asserts"), (&unit.conditions, "Condition", "Conditions")] {
        let mut list: Vec<Condition> = list.clone();
        match mutation {
            Some(Mutation::FileOrder) => list.reverse(),
            Some(Mutation::NoNegate) => list.iter_mut().for_each(|c| c.negate = false),
            Some(Mutation::NoTrigger) => list.iter_mut().for_each(|c| c.trigger = false),
            _ => {}
        }
        let r = condition_test_list(&list, prefix, &host).unwrap_or_else(|e| panic!("{} is not ported", e.name));
        let mut holds = r.result > 0;
        let mut log = r.log;
        match mutation {
            Some(Mutation::ErrorIsFalse) => {
                for l in &mut log {
                    if l.starts_with(b"Couldn't determine result for ") {
                        let end = l.windows(2).rposition(|w| w == b": ").unwrap_or(l.len());
                        *l = [&l[b"Couldn't determine result for ".len()..end], b" failed."].concat();
                    }
                }
            }
            Some(Mutation::TriggersOptional)
                if !list.is_empty() && list.iter().all(|c| c.trigger) && r.result == 0 =>
            {
                holds = true;
            }
            _ => {}
        }
        // With NoNegate and NoTrigger the marks still have to be printed
        // as the unit has them; the lists are short, so put them back.
        if matches!(mutation, Some(Mutation::NoNegate | Mutation::NoTrigger)) {
            let original: Vec<&Condition> = if prefix == "Assert" { unit.asserts.iter().rev().collect() } else { unit.conditions.iter().rev().collect() };
            for (l, c) in log.iter_mut().zip(original) {
                let marks = format!("{}{}", if c.trigger { "|" } else { "" }, if c.negate { "!" } else { "" });
                let head = format!("{prefix}{}=", c.kind);
                if let Some(at) = l.windows(head.len()).position(|w| w == head.as_bytes()) {
                    let after = at + head.len();
                    let skip = l[after..].iter().take_while(|c| matches!(c, b'|' | b'!')).count().min(
                        usize::from(matches!(mutation, Some(Mutation::NoNegate)) && c.trigger)
                            + usize::from(matches!(mutation, Some(Mutation::NoTrigger)) && c.negate),
                    );
                    l.splice(after..after + skip, marks.bytes());
                }
            }
        }
        for l in log {
            lines.push([b"test.service: ".as_slice(), &l].concat());
        }
        if !list.is_empty() {
            lines.push(format!("{what} {}.", if holds { "succeeded" } else { "failed" }).into_bytes());
        }
        success &= holds;
    }
    Outcome { lines, success }
}

fn describe(case: &Case, a: &Outcome, b: &Outcome) -> String {
    let show = |o: &Outcome| {
        let l: Vec<String> = o.lines.iter().map(|l| String::from_utf8_lossy(l).into_owned()).collect();
        format!("{l:?} success={}", o.success)
    };
    let lines: Vec<String> = case.lines.iter().map(|l| String::from_utf8_lossy(l).into_owned()).collect();
    let env: Vec<String> = case.env.iter().map(|(k, v)| format!("{k}={}", String::from_utf8_lossy(v))).collect();
    format!("{lines:?}\n  env    {env:?}\n  theirs {}\n  ours   {}", show(a), show(b))
}

fn cases(s: &Settings, scratch: &Scratch, n: usize, scope: Scope) -> Vec<Case> {
    let host = host_facts();
    // Keep the two scopes' streams apart, so the user cases are not a prefix
    // of the system ones.
    let mut rng = Rng((s.seed | 1) ^ if scope == Scope::User { 0xa5a5_5a5a } else { 0 });
    (0..n).map(|_| generate(&mut rng, scratch, &host, scope)).collect()
}

/// The types `condition.rs` tests that reach both outcomes on this host.
// `PathIsEncrypted` is left out: this environment has no dm-crypt device, so
// the test can only ever observe the "not encrypted" result for it (its
// evaluator is still exercised and compared, always giving `false`).
// `Firmware` is left out for the same reason: with no firmware of its own
// every sub-case is observed `false` (or an error for a malformed smbios
// expression); the evaluator is still exercised and compared. `CPUFeature`
// is not ported (it needs CPUID, which cannot be read without `unsafe`).
// `Security` is included: although every detector but `measured-os` is only
// ever observed `false` here (no security modules, EFI or TPM), `measured-os`
// reaches both outcomes through `$SYSTEMD_FORCE_MEASURE` and the
// `systemd.tpm2_measured_os` kernel command line.
// `MemoryPressure`, `CPUPressure` and `IOPressure` are compared on every
// generated case but left out of this both-ways list: upstream's operator is
// `current <= limit`, so the only reading-independent "held" is the 100%
// threshold (the pressure can never exceed it). "Not held" needs the live
// pressure above the threshold, which cpu and io reach at 0% on this busy
// host but memory never does (its pressure is idle at 0.00). Their evaluators
// are still exercised and compared (held at 100%, not held for cpu/io at 0%,
// and errors for malformed values and the slice form).
const PORTED: &[&str] = &[
    "PathExists", "PathExistsGlob", "PathIsDirectory", "PathIsSymbolicLink", "PathIsSocket", "PathIsMountPoint",
    "PathIsReadWrite", "DirectoryNotEmpty", "FileNotEmpty", "FileIsExecutable", "NeedsUpdate", "KernelModuleLoaded",
    "KernelCommandLine", "Version", "OSRelease", "MachineTag", "Environment", "User", "Group", "Host", "Fraction",
    "FirstBoot", "CPUs", "Architecture", "Memory", "ACPower", "Security", "Capability", "Credential",
    "ControlGroupController",
];

/// How often each type held, did not hold and could not be tested, by the
/// lines both sides agree on; conditions with `!` are left out.
fn coverage(work: &[Case], scope: Scope) -> BTreeMap<String, [usize; 3]> {
    let mut seen: BTreeMap<String, [usize; 3]> = BTreeMap::new();
    for case in work {
        for line in ours(case, None, scope).lines {
            let line = String::from_utf8_lossy(&line).into_owned();
            let Some(rest) = line.strip_prefix("test.service: ") else {
                continue;
            };
            let (rest, error) = match rest.strip_prefix("Couldn't determine result for ") {
                Some(r) => (r, true),
                None => (rest, false),
            };
            let Some((name, parameter)) = rest.split_once('=') else {
                continue;
            };
            if parameter.trim_start_matches('|').starts_with('!') {
                continue;
            }
            let kind = name.trim_start_matches("Condition").trim_start_matches("Assert").to_owned();
            let slot = if error { 2 } else if rest.ends_with(" succeeded.") { 0 } else { 1 };
            seen.entry(kind).or_default()[slot] += 1;
        }
    }
    seen
}

#[test]
fn conditions_match_upstream() {
    let Some(s) = settings(6000) else {
        return;
    };
    // The whole suite runs under both manager scopes: the system manager
    // (`systemd-analyze condition`) and the user manager (`--user`). Almost
    // every condition is scope-independent; `ConditionCredential=` is not — the
    // user manager also searches the user's credential stores — so the user
    // scope exercises that path (the `cfgcred`/`rtcred`/`libcred`/`enccfgcred`
    // credentials are found only there).
    for scope in [Scope::System, Scope::User] {
        let tag = if scope == Scope::User { "main-user" } else { "main" };
        let scratch = scratch(tag, &mut Rng(s.seed ^ 0x9e37_79b9));
        let work = cases(&s, &scratch, s.cases, scope);
        let failures = parallel(&work, |case| {
            let (a, b) = (theirs(&s, case, scope), ours(case, None, scope));
            (a != b).then(|| describe(case, &a, &b))
        });
        // The generators have to reach both answers of every type, or the
        // comparison says little.
        let seen = coverage(&work, scope);
        eprintln!("{scope:?}: held, did not hold, could not be tested: {seen:?}");
        if s.cases >= 3000 {
            for kind in PORTED {
                let [yes, no, _] = seen.get(*kind).copied().unwrap_or_default();
                assert!(yes > 0 && no > 0, "{scope:?}: {kind} was only ever {}", if yes > 0 { "true" } else { "false" });
            }
        }
        report(&format!("{scope:?} cases"), work.len(), &failures, &s.version);
    }
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(s) = settings(6000) else {
        return;
    };
    // The planted bugs probe the list-combination logic (negation, triggers,
    // order, errors), which is the same in both scopes, so the system scope is
    // enough to catch them.
    let scope = Scope::System;
    let scratch = scratch("planted", &mut Rng(s.seed ^ 0x9e37_79b9));
    let work = cases(&s, &scratch, s.cases.min(3000), scope);
    let noticed = parallel(&work, |case| {
        let a = theirs(&s, case, scope);
        let hits: Vec<String> = MUTATIONS.iter().filter(|m| ours(case, Some(**m), scope) != a).map(|m| format!("{m:?}")).collect();
        (!hits.is_empty()).then(|| hits.join(","))
    });
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for n in noticed.iter().flat_map(|h| h.split(',')) {
        *count.entry(n.to_owned()).or_default() += 1;
    }
    eprintln!("planted bugs: differences per mutation: {count:?}");
    for m in MUTATIONS {
        assert!(count.get(&format!("{m:?}")).copied().unwrap_or(0) > 0, "the comparison does not notice the planted bug {m:?}");
    }
}
