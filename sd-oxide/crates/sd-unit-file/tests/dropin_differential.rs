// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential tests for `dropin.rs`: where a drop-in goes, what is
//! escaped in a setting, and what writing one leaves in the file system,
//! each against systemd v263 through `sd-oxide-unit-oracle`
//! (`tools/oracle/unit-oracle.c`), which calls upstream's `xescape()`,
//! `cescape()`, `shell_escape()`, `unit_escape_setting()`,
//! `unit_concat_strv()`, `unit_escape_line_continuations()`,
//! `drop_in_file()` and `write_drop_in()`.
//!
//! - `matches_upstream_on_generated_strings`: the pure functions, on
//!   strings heavy in what they treat specially.
//! - `matches_upstream_on_written_drop_ins`: `write_drop_in()` under six
//!   umasks, two of which lock the owner out of what is made until its mode
//!   is set, into directories prepared the same way for both sides
//!   (nothing there, parts there, a file or a symlink in the way, a
//!   target to replace, a default ACL). Compared are the result and every entry below
//!   the directory afterwards: name, kind, mode, content. Our side runs in
//!   a child process, this test binary started again under the umask,
//!   since a process cannot have two umasks.
//!
//! Nothing is written outside the scratch directory: every path handed to
//! either side starts with it, and no prepared symlink leaves it.
//!
//! Environment:
//! - `SD_ORACLE_UNIT`: the oracle binary. The tests are skipped when it is
//!   unset.
//! - `SD_ORACLE_CASES`: generated strings (default 30000); a tenth of it
//!   is the number of drop-ins written for each umask.
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{report, Rng};
use sd_unit_file::dropin;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::io::Write as _;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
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

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn lossy(b: &[u8]) -> String {
    b.iter().map(|&c| if (0x20..0x7f).contains(&c) && c != b'\\' { (c as char).to_string() } else { format!("\\x{c:02x}") }).collect()
}

fn oracle() -> Option<PathBuf> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against upstream's dropin.c");
        return None;
    }
    let bin = std::env::var_os("SD_ORACLE_UNIT");
    if bin.is_none() {
        eprintln!("SD_ORACLE_UNIT not set, not comparing against upstream's dropin.c");
    }
    bin.map(PathBuf::from)
}

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sdox-{}-dropin-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir.canonicalize().unwrap()
}

/// Runs the oracle on `lines` and returns one answer per line.
fn ask(bin: &Path, dir: &Path, lines: &[String]) -> Vec<String> {
    let units = dir.join("oracle-units");
    std::fs::create_dir_all(&units).unwrap();
    let mut child = Command::new(bin)
        .arg("--system")
        .env("SYSTEMD_UNIT_PATH", &units)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("start the oracle");
    let mut stdin = child.stdin.take().unwrap();
    let input = lines.iter().fold(String::new(), |mut s, l| {
        s.push_str(l);
        s.push('\n');
        s
    });
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let out = child.wait_with_output().expect("the oracle's answers");
    writer.join().unwrap();
    let answers: Vec<String> = String::from_utf8(out.stdout).unwrap().lines().map(str::to_owned).collect();
    assert_eq!(
        answers.len(),
        lines.len(),
        "the oracle answered {} of {} commands; the next one was: {}",
        answers.len(),
        lines.len(),
        lines.get(answers.len()).map_or("", String::as_str)
    );
    answers
}

/// Pieces the functions treat specially, and some they do not.
const PIECES: &[&[u8]] = &[
    b"a", b"b", b"x", b"0", b"f", b" ", b"  ", b"\\", b"\\\\", b"\"", b"'", b"$", b"$$", b"%", b"%%", b"\n", b"\r", b"\r\n", b"\t",
    b"\x07", b"\x08", b"\x0b", b"\x0c", b"\x01", b"\x1b", b"\x1f", b"\x7f", b"/", b".", b"..", b"-", b"~", b"=", b";", b"#",
    "é".as_bytes(), "€".as_bytes(), "😀".as_bytes(), "\u{7ff}".as_bytes(), "\u{fffd}".as_bytes(),
    // Not UTF-8, or not a character upstream takes: a lone lead or
    // continuation byte, an overlong form, a surrogate, U+FFFE, U+FDD0,
    // past U+10FFFF, a sequence cut short.
    b"\xff", b"\x80", b"\xc3", b"\xe2\x82", b"\xc0\x80", b"\xed\xa0\x80", b"\xef\xbf\xbe", b"\xef\xb7\x90", b"\xf4\x90\x80\x80",
    b"\xf0\x9f\x98", b"\xf8\x88\x80\x80\x80",
];

fn text(rng: &mut Rng, max: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for _ in 0..rng.below(max + 1) {
        out.extend_from_slice(PIECES[rng.below(PIECES.len())]);
    }
    out
}

const BAD: &[&[u8]] = &[b"", b"\"", b"/.", b"$\"", b"a", b"x\\", b" '", "é".as_bytes(), b"\n%"];
const DIRS: &[&[u8]] = &[b"", b"/", b"/etc/systemd/system", b"/run/x/", b"rel", b"a//b", b"/a/b//", b"./x", b"/a/../b", b" "];
const UNITS: &[&[u8]] = &[b"foo.service", b"a@b.service", b"x.slice", b"", b"we ird", b"-.mount", b"a/b.service", b".."];

/// A choice of escapes, and upstream's `UnitWriteFlags` for it.
fn escapes(rng: &mut Rng) -> (bool, dropin::Escape, u32) {
    let specifiers = rng.below(2) == 0;
    let (escape, bit) = [
        (dropin::Escape::None, 0),
        (dropin::Escape::ExecSyntaxEnv, 1 << 4),
        (dropin::Escape::ExecSyntax, 1 << 5),
        (dropin::Escape::C, 1 << 6),
    ][rng.below(4)];
    (specifiers, escape, bit | if specifiers { 1 << 3 } else { 0 })
}

/// One call of a pure function: the oracle's command and our answer in
/// the oracle's form.
fn pure_case(rng: &mut Rng) -> (String, String) {
    let ok = |b: &[u8]| format!("ok {}", hex(b));
    match rng.below(7) {
        0 => {
            let (bad, t) = (BAD[rng.below(BAD.len())], text(rng, 10));
            (format!("xescape {} {}", hex(bad), hex(&t)), ok(&dropin::xescape(&t, bad)))
        }
        1 => {
            let t = text(rng, 10);
            (format!("cescape {}", hex(&t)), ok(&dropin::cescape(&t)))
        }
        2 => {
            let (bad, t) = (BAD[rng.below(BAD.len())], text(rng, 10));
            (format!("shell-escape {} {}", hex(bad), hex(&t)), ok(&dropin::shell_escape(&t, bad)))
        }
        3 => {
            let (specifiers, escape, flags) = escapes(rng);
            // The bits that say where to write change nothing here.
            let flags = flags | rng.below(8) as u32;
            let t = text(rng, 10);
            (format!("escape {flags} {}", hex(&t)), ok(&dropin::unit_escape_setting(&t, specifiers, escape)))
        }
        4 => {
            let (specifiers, escape, flags) = escapes(rng);
            let l: Vec<Vec<u8>> = (0..rng.below(5)).map(|_| text(rng, 5)).collect();
            let mut cmd = format!("concat {flags}");
            for s in &l {
                cmd.push(' ');
                cmd.push_str(&hex(s));
            }
            (cmd, ok(&dropin::unit_concat_strv(&l, specifiers, escape)))
        }
        5 => {
            let t = text(rng, 12);
            (format!("continuations {}", hex(&t)), ok(&dropin::unit_escape_line_continuations(&t)))
        }
        _ => {
            let dir = DIRS[rng.below(DIRS.len())];
            let unit = UNITS[rng.below(UNITS.len())];
            let level = match rng.below(6) {
                0 => None,
                1 => Some(0),
                2 => Some(4_294_967_294),
                3 => Some(rng.below(100_000) as u32),
                _ => Some(50),
            };
            let name = match rng.below(8) {
                // Around the longest file name, plain and escaped.
                0 => vec![b'n'; 240 + rng.below(20)],
                1 => vec![b'/'; 58 + rng.below(8)],
                _ => text(rng, 6),
            };
            let cmd = format!(
                "dropin-file {} {} {} {}",
                hex(dir),
                hex(unit),
                level.map_or("-".to_owned(), |l| l.to_string()),
                hex(&name)
            );
            let ours = match dropin::drop_in_file(dir, unit, level, &name) {
                Ok(d) => format!("ok {} {}", hex(&d.unit_dir), hex(&d.path)),
                Err(e) => format!("err {e}"),
            };
            (cmd, ours)
        }
    }
}

#[test]
fn matches_upstream_on_generated_strings() {
    let Some(bin) = oracle() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(30000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let dir = scratch("strings");
    let mut rng = Rng(seed | 1);
    let (commands, ours): (Vec<String>, Vec<String>) = (0..cases).map(|_| pure_case(&mut rng)).unzip();
    let theirs = ask(&bin, &dir, &commands);
    let mut failures = Vec::new();
    let mut kinds = std::collections::BTreeMap::<String, (usize, usize)>::new();
    for ((c, o), t) in commands.iter().zip(&ours).zip(&theirs) {
        let kind = c.split(' ').next().unwrap().to_owned();
        let entry = kinds.entry(kind).or_default();
        entry.0 += 1;
        if t.starts_with("ok") {
            entry.1 += 1;
        }
        if o != t {
            // The fields in hex are those of even length made of hex digits
            // alone; a command's name, a number or "ok" is shown as it is.
            let show = |a: &str| {
                a.split(' ')
                    .map(|f| {
                        let is_hex = f.len() % 2 == 0 && f.len() > 3 && f.bytes().all(|c| c.is_ascii_hexdigit());
                        if is_hex { lossy(&unhex(f)) } else { f.to_owned() }
                    })
                    .collect::<Vec<_>>()
                    .join(" | ")
            };
            failures.push(format!("{}\n    upstream: {}\n    ours:     {}", show(c), show(t), show(o)));
        }
    }
    eprintln!("strings: calls and those upstream accepts, by function: {kinds:?}");
    // drop_in_file() has to be seen both to give a path and to refuse.
    let (calls, accepted) = kinds.get("dropin-file").copied().unwrap_or_default();
    assert!(accepted > calls / 4 && accepted < calls, "drop_in_file(): {accepted} of {calls} accepted");
    let _ = std::fs::remove_dir_all(&dir);
    report("cases", cases, &failures, "systemd 263");
}

/// What is below `root`, sorted: the path from there, what it is, its
/// permission bits, and its content or where it points.
fn snapshot(root: &Path) -> Vec<String> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<String>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for e in entries.flatten() {
            let p = e.path();
            let rel = lossy(p.strip_prefix(root).unwrap().as_os_str().as_bytes());
            let Ok(m) = std::fs::symlink_metadata(&p) else {
                continue;
            };
            let mode = m.mode() & 0o7777;
            if m.file_type().is_symlink() {
                let target = std::fs::read_link(&p).unwrap();
                out.push(format!("{rel} link -> {}", lossy(target.as_os_str().as_bytes())));
            } else if m.is_dir() {
                out.push(format!("{rel} dir {mode:04o}"));
                walk(root, &p, out);
            } else {
                out.push(format!("{rel} file {mode:04o} {}", lossy(&std::fs::read(&p).unwrap_or_default())));
            }
        }
    }
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out.sort();
    out
}

/// One drop-in to write: what is there before, and the call. `dir` is
/// given from the case's root.
struct WriteCase {
    before: usize,
    dir: Vec<u8>,
    unit: Vec<u8>,
    level: Option<u32>,
    name: Vec<u8>,
    data: Vec<u8>,
}

const BEFORE: usize = 17;

/// The default ACLs of the directories that `BEFORE` 15 and 16 stand for, as
/// `system.posix_acl_default` holds them (`linux/posix_acl_xattr.h`): one
/// that gives what a mode gives, and one with a named user and a mask.
const DEFAULT_ACLS: [(usize, &[AclEntry]); 2] = [
    (15, &[(ACL_USER_OBJ, 7, u32::MAX), (ACL_GROUP_OBJ, 5, u32::MAX), (ACL_OTHER, 5, u32::MAX)]),
    (
        16,
        &[
            (ACL_USER_OBJ, 7, u32::MAX),
            (ACL_USER, 7, 12345),
            (ACL_GROUP_OBJ, 5, u32::MAX),
            (ACL_MASK, 7, u32::MAX),
            (ACL_OTHER, 0, u32::MAX),
        ],
    ),
];
/// Tag, permissions and ID.
type AclEntry = (u16, u16, u32);
const ACL_USER_OBJ: u16 = 1;
const ACL_USER: u16 = 2;
const ACL_GROUP_OBJ: u16 = 4;
const ACL_MASK: u16 = 16;
const ACL_OTHER: u16 = 32;

/// Gives each directory the default ACL of its case. The standard library
/// cannot write extended attributes; Python, which building the oracle needs
/// as well, can. False where it is missing or the file system has no ACLs.
fn set_default_acls(dirs: &[(PathBuf, usize)]) -> bool {
    let input = dirs.iter().fold(String::new(), |mut s, (dir, before)| {
        let (_, entries) = DEFAULT_ACLS.iter().find(|(n, _)| n == before).unwrap();
        let mut acl = 2u32.to_le_bytes().to_vec();
        for (tag, permissions, id) in *entries {
            acl.extend(tag.to_le_bytes());
            acl.extend(permissions.to_le_bytes());
            acl.extend(id.to_le_bytes());
        }
        writeln!(s, "{} {}", hex(dir.as_os_str().as_bytes()), hex(&acl)).unwrap();
        s
    });
    let script = "import os, sys\n\
                  for line in sys.stdin:\n\
                  \x20   path, acl = map(bytes.fromhex, line.split())\n\
                  \x20   os.setxattr(path, 'system.posix_acl_default', acl)\n";
    let child = Command::new("python3").args(["-I", "-c", script]).stdin(Stdio::piped()).stderr(Stdio::null()).spawn();
    let Ok(mut child) = child else {
        return false;
    };
    let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
    child.wait().unwrap().success()
}

fn write_case(rng: &mut Rng) -> WriteCase {
    let before = rng.below(BEFORE);
    let dir: &[u8] = match before {
        9 => b"a/../b",
        10 => b"f/x",
        11 => b"a//b/",
        14 => b"a/./b",
        _ => b"a/b",
    };
    let name = match rng.below(12) {
        // Around what still leaves room for the temporary file's name.
        0 => vec![b'n'; 220 + rng.below(30)],
        1 => text(rng, 4),
        _ => b"CPUWeight".to_vec(),
    };
    let data = match rng.below(6) {
        0 => Vec::new(),
        1 => b"[Service]\nCPUWeight=5\n".to_vec(),
        2 => b"\n\n".to_vec(),
        3 => text(rng, 8),
        _ => b"[Service]\nCPUWeight=5".to_vec(),
    };
    WriteCase {
        before,
        dir: dir.to_vec(),
        unit: if rng.below(8) == 0 { b"t@i.service".to_vec() } else { b"foo.service".to_vec() },
        level: if rng.below(8) == 0 { None } else { Some(50) },
        name,
        data,
    }
}

/// Makes below `root` what case `c` finds there. The same calls for both
/// sides; a symlink points to a path from where it is.
fn prepare(root: &Path, c: &WriteCase) {
    let mk = |rel: &str, mode: u32| {
        let p = root.join(rel);
        std::fs::create_dir_all(&p).unwrap();
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    let file = |rel: &str, data: &[u8], mode: u32| {
        let p = root.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(&p, data).unwrap();
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    let link = |target: &str, rel: &str| {
        let p = root.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(target, &p).unwrap();
    };
    std::fs::create_dir_all(root).unwrap();
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o755)).unwrap();
    let unit_d = format!("a/b/{}.d", String::from_utf8_lossy(&c.unit));
    // The file a plain name and level give.
    let target = format!("{unit_d}/50-CPUWeight.conf");
    match c.before {
        0 => {}
        1 => mk("a/b", 0o755),
        2 => mk(&unit_d, 0o700),
        3 => file(&target, b"old\n", 0o600),
        4 => mk(&target, 0o755),
        5 => {
            file("elsewhere", b"kept\n", 0o640);
            mk(&unit_d, 0o755);
            link("../../../elsewhere", &target);
        }
        6 => file("a/b", b"a file\n", 0o644),
        7 => {
            mk("real", 0o750);
            link("../real", "a/b");
        }
        8 => link("nowhere", &unit_d),
        9 => mk("a", 0o755),
        10 => file("f", b"a file\n", 0o644),
        11 => mk("a", 0o777),
        12 => file(&format!("{unit_d}/.#50-CPUWeight.conf0123456789abcdef"), b"left over\n", 0o600),
        13 => file(&unit_d, b"a file\n", 0o644),
        // With a default ACL, which set_default_acls() adds.
        15 => mk(&unit_d, 0o755),
        16 => mk("a/b", 0o755),
        _ => mk("a", 0o700),
    }
}

fn case_line(root: &Path, c: &WriteCase) -> String {
    let mut dir = root.as_os_str().as_bytes().to_vec();
    dir.push(b'/');
    dir.extend_from_slice(&c.dir);
    format!(
        "write-dropin {} {} {} {} {}",
        hex(&dir),
        hex(&c.unit),
        c.level.map_or("-".to_owned(), |l| l.to_string()),
        hex(&c.name),
        hex(&c.data)
    )
}

/// The child's half of `matches_upstream_on_written_drop_ins`: does
/// nothing as a test of its own. Started again under a umask with
/// `SD_DROPIN_CHILD` naming a file of `write-dropin` lines, it makes each
/// call and writes the answers next to that file.
#[test]
fn child_writes() {
    let Some(ops) = std::env::var_os("SD_DROPIN_CHILD") else {
        return;
    };
    let ops = PathBuf::from(ops);
    let mut out = String::new();
    for line in std::fs::read_to_string(&ops).unwrap().lines() {
        let f: Vec<&str> = line.split(' ').collect();
        let level = if f[3] == "-" { None } else { Some(f[3].parse().unwrap()) };
        match dropin::write_drop_in(&unhex(f[1]), &unhex(f[2]), level, &unhex(f[4]), &unhex(f[5])) {
            Ok(()) => out.push_str("ok -\n"),
            Err(e) => writeln!(out, "err {e}").unwrap(),
        }
    }
    std::fs::write(ops.with_extension("out"), out).unwrap();
}

#[test]
fn matches_upstream_on_written_drop_ins() {
    let Some(bin) = oracle() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(30000) / 10;
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let dir = scratch("written");
    let mut rng = Rng(seed ^ 0x9E37_79B9_7F4A_7C15);
    let mut failures = Vec::new();
    let mut total = 0;
    let mut results = std::collections::BTreeMap::<String, usize>::new();
    // The directory that gets the ACL: below it the unit's own is made, or
    // the file is.
    let with_acl = |root: PathBuf, c: &WriteCase| {
        let dir = if c.before == 15 { format!("a/b/{}.d", String::from_utf8_lossy(&c.unit)) } else { "a/b".to_owned() };
        DEFAULT_ACLS.iter().any(|(n, _)| *n == c.before).then(|| (root.join(dir), c.before))
    };
    let probe = dir.join("acl");
    std::fs::create_dir(&probe).unwrap();
    let acls = set_default_acls(&[(probe, 16)]);
    let mut acl_cases = 0;
    for umask in ["022", "000", "077", "027", "0400", "0777"] {
        let list: Vec<WriteCase> = (0..cases).map(|_| write_case(&mut rng)).collect();
        // Roots of the same length, so that a path is as long for one
        // side as for the other.
        let root = |side: &str, i: usize| dir.join(format!("m{umask}")).join(side).join(format!("c{i}"));
        let mut theirs_lines = vec![format!("umask {umask}")];
        let mut ours_lines = Vec::new();
        for (i, c) in list.iter().enumerate() {
            for side in ["u", "o"] {
                prepare(&root(side, i), c);
            }
            theirs_lines.push(case_line(&root("u", i), c));
            ours_lines.push(case_line(&root("o", i), c));
        }
        if acls {
            let dirs: Vec<_> =
                list.iter().enumerate().flat_map(|(i, c)| ["u", "o"].map(|side| with_acl(root(side, i), c))).flatten().collect();
            assert!(set_default_acls(&dirs), "setting default ACLs");
            acl_cases += dirs.len() / 2;
        }
        let theirs = ask(&bin, &dir, &theirs_lines);

        let ops = dir.join(format!("ops-{umask}.txt"));
        std::fs::write(&ops, ours_lines.join("\n") + "\n").unwrap();
        // Made here, since under some of the umasks nobody could read it.
        std::fs::write(ops.with_extension("out"), "").unwrap();
        let status = Command::new("sh")
            .args(["-c", "umask \"$1\"; shift; exec \"$@\"", "sh", umask])
            .arg(std::env::current_exe().unwrap())
            .args(["--exact", "child_writes", "--nocapture"])
            .env("SD_DROPIN_CHILD", &ops)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .expect("start the child");
        assert!(status.success(), "the child failed under umask {umask}");
        let ours: Vec<String> = std::fs::read_to_string(ops.with_extension("out")).unwrap().lines().map(str::to_owned).collect();
        assert_eq!(ours.len(), list.len());

        for (i, c) in list.iter().enumerate() {
            total += 1;
            let (t, o) = (&theirs[i + 1], &ours[i]);
            *results.entry(t.clone()).or_default() += 1;
            let what = format!(
                "umask {umask}, before {}, dir {}, unit {}, level {:?}, name {}, data {}",
                c.before,
                lossy(&c.dir),
                lossy(&c.unit),
                c.level,
                lossy(&c.name),
                lossy(&c.data)
            );
            if t != o {
                failures.push(format!("{what}: result\n    upstream: {t}\n    ours:     {o}"));
                continue;
            }
            let (st, so) = (snapshot(&root("u", i)), snapshot(&root("o", i)));
            if st != so {
                failures.push(format!("{what}: what is there afterwards\n    upstream: {st:?}\n    ours:     {so:?}"));
            }
        }
    }
    eprintln!("written: upstream's results: {results:?}");
    if acls {
        eprintln!("written: {acl_cases} into a directory with a default ACL");
    } else {
        eprintln!("written: no default ACLs can be set here, not compared with one");
    }
    let written = results.get("ok -").copied().unwrap_or(0);
    assert!(written > total / 4 && written < total, "{written} of {total} drop-ins written upstream");
    // Directories without the search bit for the owner would be in the way.
    let _ = Command::new("chmod").arg("-R").arg("u+rwx").arg(OsStr::new(&dir)).status();
    let _ = std::fs::remove_dir_all(&dir);
    report("cases", total, &failures, "systemd 263");
}
