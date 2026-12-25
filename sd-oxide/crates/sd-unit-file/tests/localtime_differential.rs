// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the time-zone-name machinery of
//! `sd_unit_file::localtime` against systemd v263: `get_timezones()`,
//! `get_timezone()`, `get_timezone_prefer_env()` and `etc_localtime()` of
//! `src/basic/time-util.c`, run through `tools/oracle/time-oracle.c`.
//!
//! `get_timezones()` reads the same `/usr/share/zoneinfo/tzdata.zi` (or
//! `zone1970.tab`) as the oracle on this machine, so the two lists must be
//! identical. The other three are driven over symlinks and `$TZ`/`$SYSTEMD_
//! ETC_LOCALTIME` values set up per case: a fresh oracle process is given
//! the environment, and our parametrized cores ([`get_timezone_at`],
//! [`get_timezone_prefer_env_with`], [`etc_localtime_from`]) are called with
//! the same inputs, so no process-wide environment has to change.
//!
//! `in_utc_timezone()` is not ported (it reads glibc's conversion-dependent
//! `timezone`/`daylight` globals) and so is not compared here.
//!
//! Environment: as `tz_differential`, the oracle is `SD_ORACLE_TIME` or is
//! built from `SD_ORACLE_LIBSYSTEMD`; `SD_ORACLE_SKIP=1` skips.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::built_oracle;
use sd_unit_file::localtime;
use std::ffi::{OsStr, OsString};
use std::io::Write as _;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The oracle binary, or `None` (skip) when it is not available.
fn oracle() -> Option<String> {
    Some(built_oracle("time-oracle", "SD_ORACLE_TIME")?.to_string_lossy().into_owned())
}

/// Run the oracle with the given extra environment, send `line`, and return
/// its one output line. `TZ` and `TZDIR` are cleared first so only what a
/// case sets is in effect.
fn run(bin: &str, env: &[(&str, &OsStr)], line: &str) -> String {
    let mut cmd = Command::new(bin);
    cmd.env_remove("TZ").env_remove("TZDIR").env_remove("SYSTEMD_ETC_LOCALTIME");
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
    let mut child = cmd.spawn().unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
    let input = format!("{line}\n");
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_owned()
}

/// `put_hex()`: a byte string as the oracle prints it after the leading
/// space, `-` for the empty string.
fn put_hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".to_owned();
    }
    b.iter().map(|c| format!("{c:02x}")).collect()
}

/// Our `Result<Vec<u8>, i32>` as the oracle's one line: `ok HEX` or
/// `err ERRNO`.
fn line_of(r: &Result<Vec<u8>, i32>) -> String {
    match r {
        Ok(b) => format!("ok {}", put_hex(b)),
        Err(e) => format!("err {e}"),
    }
}

/// `get_timezones()`: the two lists must be byte-for-byte equal.
#[test]
fn get_timezones_matches() {
    let Some(bin) = oracle() else { return };
    let their_line = run(&bin, &[], "W");
    let mut toks = their_line.split(' ');
    assert_eq!(toks.next(), Some("ok"), "oracle W failed: {their_line}");
    let theirs: Vec<Vec<u8>> = toks.filter(|t| !t.is_empty()).map(hex_to_bytes).collect();

    let ours = localtime::get_timezones().expect("get_timezones");

    assert!(!theirs.is_empty(), "oracle returned no zones");
    if ours != theirs {
        let first = ours
            .iter()
            .zip(&theirs)
            .position(|(a, b)| a != b)
            .map(|i| {
                format!(
                    "at {i}: ours {:?} vs upstream {:?}",
                    String::from_utf8_lossy(&ours[i]),
                    String::from_utf8_lossy(&theirs[i])
                )
            })
            .unwrap_or_else(|| "length differs".to_owned());
        panic!("get_timezones differs: ours {} zones, upstream {} zones; {first}", ours.len(), theirs.len());
    }
    eprintln!("get_timezones: {} zones, 0 differences", ours.len());
}

fn hex_to_bytes(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// A fresh directory for this test's symlinks and files.
fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sd-oxide-localtime-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// `get_timezone()` over a set of `/etc/localtime` shapes.
#[test]
fn get_timezone_matches() {
    let Some(bin) = oracle() else { return };
    let dir = scratch("gt");

    // A symlink `name` -> `target` (its literal text), returned as a path.
    let link = |name: &str, target: &str| -> PathBuf {
        let p = dir.join(name);
        let _ = std::fs::remove_file(&p);
        std::os::unix::fs::symlink(target, &p).unwrap();
        p
    };

    // A regular file, not a symlink: readlink gives EINVAL.
    let regular = dir.join("regular");
    std::fs::write(&regular, b"x").unwrap();

    let cases: Vec<(&str, PathBuf)> = vec![
        ("abs-utc", link("abs-utc", "/usr/share/zoneinfo/UTC")),
        ("abs-berlin", link("abs-berlin", "/usr/share/zoneinfo/Europe/Berlin")),
        ("rel-berlin", link("rel-berlin", "../usr/share/zoneinfo/Europe/Berlin")),
        ("abs-nested", link("abs-nested", "/usr/share/zoneinfo/America/Argentina/Buenos_Aires")),
        // A target outside the zoneinfo tree: EINVAL.
        ("outside", link("outside", "/etc/hostname")),
        // Prefix matches but the zone does not exist: EINVAL.
        ("bogus", link("bogus", "/usr/share/zoneinfo/No/Such/Zone")),
        // The directory itself, so the rest after the prefix is empty: EINVAL.
        ("empty", link("empty", "/usr/share/zoneinfo/")),
        // A relative link that does not start with the "../" prefix: EINVAL.
        ("rel-plain", link("rel-plain", "usr/share/zoneinfo/UTC")),
        // No file at the path at all: readlink gives ENOENT, so UTC.
        ("missing", dir.join("does-not-exist")),
        ("regular", regular),
    ];

    for (tag, path) in &cases {
        let their = run(&bin, &[("SYSTEMD_ETC_LOCALTIME", path.as_os_str())], "C");
        let our = line_of(&localtime::get_timezone_at(path));
        assert_eq!(their, our, "get_timezone case {tag} (link {path:?}): upstream {their} vs ours {our}");
    }
    eprintln!("get_timezone: {} cases, 0 differences", cases.len());
}

/// `get_timezone_prefer_env()` over `$TZ` and `/etc/localtime` pairs.
#[test]
fn get_timezone_prefer_env_matches() {
    let Some(bin) = oracle() else { return };
    let dir = scratch("gtpe");

    let utc = dir.join("utc");
    std::os::unix::fs::symlink("/usr/share/zoneinfo/UTC", &utc).unwrap();
    let berlin = dir.join("berlin");
    std::os::unix::fs::symlink("/usr/share/zoneinfo/Europe/Berlin", &berlin).unwrap();
    let missing = dir.join("missing");

    // (tag, $TZ or None, /etc/localtime path)
    let cases: &[(&str, Option<&[u8]>, &PathBuf)] = &[
        // A ":ZONE" that is valid wins over the symlink.
        ("colon-valid", Some(b":Europe/Berlin"), &utc),
        ("colon-utc", Some(b":UTC"), &missing),
        // No colon: ignored, falls through to the symlink.
        ("no-colon", Some(b"Europe/Berlin"), &utc),
        // ":ZONE" that is invalid: falls through.
        ("colon-bogus", Some(b":No/Such/Zone"), &berlin),
        // Lone colon, so the zone name is empty: falls through.
        ("colon-empty", Some(b":"), &berlin),
        // No $TZ: the symlink alone.
        ("no-tz", None, &berlin),
        ("no-tz-missing", None, &missing),
    ];

    for (tag, tz, path) in cases {
        let mut env: Vec<(&str, &OsStr)> = vec![("SYSTEMD_ETC_LOCALTIME", path.as_os_str())];
        let tz_os: Option<OsString> = tz.map(|t| OsStr::from_bytes(t).to_owned());
        if let Some(t) = &tz_os {
            env.push(("TZ", t.as_os_str()));
        }
        let their = run(&bin, &env, "V");
        let our = line_of(&localtime::get_timezone_prefer_env_with(*tz, path));
        assert_eq!(their, our, "prefer_env case {tag}: upstream {their} vs ours {our}");
    }
    eprintln!("get_timezone_prefer_env: {} cases, 0 differences", cases.len());
}

/// The public wrappers `get_timezone()` and `get_timezone_prefer_env()`,
/// which read the process environment, against the oracle given that same
/// environment.
#[test]
fn public_wrappers_match() {
    let Some(bin) = oracle() else { return };
    let etc = std::env::var_os("SYSTEMD_ETC_LOCALTIME");
    let tz = std::env::var_os("TZ");
    let mut env: Vec<(&str, &OsStr)> = Vec::new();
    if let Some(e) = &etc {
        env.push(("SYSTEMD_ETC_LOCALTIME", e));
    }
    if let Some(t) = &tz {
        env.push(("TZ", t));
    }

    let their = run(&bin, &env, "C");
    let our = line_of(&localtime::get_timezone());
    assert_eq!(their, our, "get_timezone(): upstream {their} vs ours {our}");

    let their = run(&bin, &env, "V");
    let our = line_of(&localtime::get_timezone_prefer_env());
    assert_eq!(their, our, "get_timezone_prefer_env(): upstream {their} vs ours {our}");
    eprintln!("public wrappers: 2 cases, 0 differences");
}

/// `etc_localtime()`: the value of `$SYSTEMD_ETC_LOCALTIME`, else
/// `/etc/localtime`.
#[test]
fn etc_localtime_matches() {
    let Some(bin) = oracle() else { return };

    // Set to a path.
    let set = OsStr::new("/tmp/some/where/localtime");
    let their = run(&bin, &[("SYSTEMD_ETC_LOCALTIME", set)], "E");
    let our = format!("ok {}", put_hex(localtime::etc_localtime_from(Some(set)).as_os_str().as_bytes()));
    assert_eq!(their, our, "etc_localtime set: upstream {their} vs ours {our}");

    // Unset: the default.
    let their = run(&bin, &[], "E");
    let our = format!("ok {}", put_hex(localtime::etc_localtime_from(None).as_os_str().as_bytes()));
    assert_eq!(their, our, "etc_localtime unset: upstream {their} vs ours {our}");

    // The public wrapper reads the process environment; when the variable
    // is not set it is the default.
    if std::env::var_os("SYSTEMD_ETC_LOCALTIME").is_none() {
        assert_eq!(localtime::etc_localtime(), Path::new("/etc/localtime"));
    }
    eprintln!("etc_localtime: 2 cases, 0 differences");
}
