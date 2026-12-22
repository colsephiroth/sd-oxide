// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the sd-login functions that read the files of
//! logind and machined (`sd_login`, `login`). The test makes trees laid
//! out like `/run/systemd` in a directory of its own, and asks the
//! `libsystemd.so.0` of systemd v263 and the Rust the same questions about
//! each: every function, for users, sessions, seats and machines that
//! have a file, that have none, and whose names are not valid. Both
//! answers are printed as one line, the result and what was returned,
//! and every difference fails.
//!
//! v263's library has `/run/systemd` compiled in.
//! `tools/oracle/login-oracle.c` calls it with the library's `fopen()` and
//! `opendir()` redirected to the tree, so nothing of the host is read and
//! the test needs no privileges.
//!
//! The trees: `users`, `sessions`, `seats` and `machines`, each sometimes
//! missing or not a directory, with entries that are files, empty files,
//! directories, symbolic links to files and to nothing, under names that
//! are valid, hidden, backups, not user ids, or `unit:` links. The files
//! hold the keys the functions read, and others, with values of the right
//! kind and of the wrong one, in every form an environment file allows
//! (quotes, continuation lines, comments, `export`), and now and then
//! bytes that are not UTF-8, a NUL byte, or CRLF line ends.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory; without
//! it the test is skipped), `SD_ORACLE_CASES`, `SD_ORACLE_SEED`,
//! `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{BusOracle, Rng};
use sd_libsystemd::login;
use sd_libsystemd::sd_login::Login;
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

// ---- the words of a command ----

/// A string argument of the oracle: `=` for the empty string, else hex.
fn arg(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        "=".to_owned()
    } else {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }
}

fn unarg(s: &str) -> Vec<u8> {
    if s == "=" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

// ---- our side of the line ----

fn list(l: &Option<Vec<Vec<u8>>>, sort: bool) -> String {
    match l {
        None => " l=-".to_owned(),
        Some(l) => {
            let mut l = l.clone();
            if sort {
                l.sort();
            }
            format!(" l={}", l.iter().map(|s| arg(s)).collect::<Vec<_>>().join(","))
        },
    }
}

fn numbers<T: ToString>(label: &str, l: &Option<Vec<T>>) -> String {
    match l {
        None => format!(" {label}=-"),
        Some(l) => format!(" {label}={}", l.iter().map(T::to_string).collect::<Vec<_>>().join(",")),
    }
}

/// A result as upstream's `int`, and what follows it on success.
fn line<T>(r: Result<T, i32>, code: impl Fn(&T) -> usize, rest: impl Fn(&T) -> String) -> String {
    match r {
        Ok(v) => format!("{}{}", code(&v), rest(&v)),
        Err(e) => format!("-{e}"),
    }
}

fn string(r: Result<Vec<u8>, i32>) -> String {
    line(r, |_| 0, |s| format!(" s={}", arg(s)))
}

fn boolean(r: Result<bool, i32>) -> String {
    line(r, |b| usize::from(*b), |_| String::new())
}

fn counted(r: Result<Option<Vec<Vec<u8>>>, i32>, sort: bool) -> String {
    line(r, |l| l.as_ref().map_or(0, Vec::len), |l| list(l, sort))
}

/// Whether the last word of this command says which results to pass
/// pointers for.
fn has_out(command: &str) -> bool {
    !(command == "root" || command == "uid_is_on_seat" || command.starts_with("session_is_") || command.starts_with("seat_can_"))
}

/// The line `login-oracle` prints for this command. `planted` is a bug
/// to answer with, for the test of the test; 0 for none.
fn ours(l: &Login, w: &[&str], planted: usize) -> String {
    let line = answer(l, w, planted);
    // No result is printed for a NULL pointer; the functions here are
    // told nothing about the pointers, except those of a seat's active
    // session and sessions.
    if has_out(w[0]) && w.last() == Some(&"-") {
        return line.split(' ').next().unwrap().to_owned();
    }
    line
}

/// The same with every result.
fn answer(l: &Login, w: &[&str], planted: usize) -> String {
    let uid = |i: usize| w[i].parse::<u32>().unwrap();
    let int = |i: usize| w[i].parse::<i32>().unwrap();
    // A session or a seat: "-" is upstream's NULL, the caller's own.
    let own = |i: usize| if w[i] == "-" { None } else { Some(unarg(w[i])) };
    match w[0] {
        "uid_get_state" => {
            if planted == 1 && l.uid_get_state(uid(1)) == Ok(b"offline".to_vec()) {
                return "-6".to_owned();
            }
            string(l.uid_get_state(uid(1)))
        },
        "uid_get_display" => string(l.uid_get_display(uid(1))),
        "uid_get_login_time" => line(l.uid_get_login_time(uid(1)), |_| 0, |t| format!(" t={t}")),
        "uid_is_on_seat" => boolean(l.uid_is_on_seat(uid(1), int(2) != 0 && planted != 5, own(3).as_deref())),
        "uid_get_sessions" => counted(l.uid_get_sessions(uid(1), int(2)), false),
        "uid_get_seats" => counted(l.uid_get_seats(uid(1), int(2)), false),
        "session_is_active" => boolean(l.session_is_active(own(1).as_deref())),
        "session_is_remote" => {
            let r = l.session_is_remote(own(1).as_deref());
            boolean(if planted == 2 && r == Err(login::ENODATA) { Err(login::EIO) } else { r })
        },
        "session_get_string" => {
            let s = own(2);
            let s = s.as_deref();
            string(match w[1] {
                "state" => l.session_get_state(s),
                "username" => l.session_get_username(s),
                "seat" => l.session_get_seat(s),
                "tty" => l.session_get_tty(s),
                "service" => l.session_get_service(s),
                "type" => l.session_get_type(s),
                "class" => l.session_get_class(s),
                "desktop" => l.session_get_desktop(s),
                "display" => l.session_get_display(s),
                "remote_user" => l.session_get_remote_user(s),
                "remote_host" => l.session_get_remote_host(s),
                other => panic!("no field {other}"),
            })
        },
        "session_get_uid" => line(l.session_get_uid(own(1).as_deref()), |_| 0, |u| format!(" u={u}")),
        "session_get_start_time" => line(l.session_get_start_time(own(1).as_deref()), |_| 0, |t| format!(" t={t}")),
        "session_get_vt" => line(l.session_get_vt(own(1).as_deref()), |_| 0, |n| format!(" n={n}")),
        "session_get_leader" => line(l.session_get_leader(own(1).as_deref()), |_| 0, |p| format!(" p={p}")),
        "session_get_extra_device_access" => counted(l.session_get_extra_device_access(own(1).as_deref()), false),
        "seat_get_active" => {
            let (s, u) = (w[2].contains('s') || planted == 3, w[2].contains('u'));
            line(l.seat_get_active(own(1).as_deref(), s, u), |_| 0, |a| {
                let mut out = String::new();
                if w[2].contains('s') {
                    out += &format!(" s={}", a.session.as_deref().map_or("-".to_owned(), arg));
                }
                if let Some(uid) = a.uid {
                    out += &format!(" u={uid}");
                }
                out
            })
        },
        "seat_get_sessions" => {
            let (want_l, want_u, want_n) = (w[2].contains('l'), w[2].contains('u'), w[2].contains('n'));
            line(l.seat_get_sessions(own(1).as_deref(), want_u || planted == 6), |s| s.sessions.as_ref().map_or(0, Vec::len), |s| {
                let mut out = String::new();
                if want_l {
                    out += &list(&s.sessions, false);
                }
                if want_u {
                    out += &numbers("U", &s.uids);
                }
                if want_n {
                    out += &format!(" n={}", s.sessions.as_ref().map_or(0, Vec::len));
                }
                out
            })
        },
        "seat_can_tty" => boolean(l.seat_can_tty(own(1).as_deref())),
        "seat_can_graphical" => boolean(l.seat_can_graphical(own(1).as_deref())),
        "seat_can_multi_session" => boolean(Ok(l.seat_can_multi_session(own(1).as_deref()))),
        "get_seats" => counted(l.get_seats(), true),
        "get_sessions" => counted(l.get_sessions(), true),
        "get_machine_names" => counted(l.get_machine_names(), true),
        "get_uids" => line(l.get_uids(), |u| u.as_ref().map_or(0, Vec::len), |u| {
            let mut u = u.clone();
            if let Some(u) = &mut u {
                u.sort_unstable();
            }
            numbers("U", &u)
        }),
        // A NULL machine is no host name, like the empty string.
        "machine_get_class" => string(l.machine_get_class(&own(1).unwrap_or_default())),
        "machine_get_ifindices" => {
            let r = l.machine_get_ifindices(&own(1).unwrap_or_default());
            let r = if planted == 4 && r == Err(login::EUCLEAN) { Err(login::EINVAL) } else { r };
            line(r, |i| i.as_ref().map_or(0, Vec::len), |i| numbers("i", i))
        },
        "pid_get_string" => {
            let pid = int(2);
            let r = match w[1] {
                "session" => l.pid_get_session(pid),
                "unit" => l.pid_get_unit(pid),
                "user_unit" => l.pid_get_user_unit(pid),
                "machine_name" => l.pid_get_machine_name(pid),
                "slice" => l.pid_get_slice(pid),
                "user_slice" => l.pid_get_user_slice(pid),
                "cgroup" => l.pid_get_cgroup(pid),
                "unit_cgroup" => l.pid_get_unit_cgroup(pid),
                "user_unit_cgroup" => l.pid_get_user_unit_cgroup(pid),
                other => panic!("no field {other}"),
            };
            if w[3] == "s" { string(r) } else { line(r, |_| 0, |_| String::new()) }
        },
        "pid_get_owner_uid" => {
            let r = l.pid_get_owner_uid(int(1));
            let r = if planted == 7 && r == Err(login::ENODATA) { Err(login::ENXIO) } else { r };
            line(r, |_| 0, |u| if w[2] == "u" { format!(" u={u}") } else { String::new() })
        },
        other => panic!("no command {other}"),
    }
}

// ---- the trees ----

const UIDS: [&str; 6] = ["0", "7", "1000", "1001", "65534", "4294967294"];
const SESSIONS: [&str; 5] = ["c1", "c2", "7", "A9", "x"];
const SEATS: [&str; 4] = ["seat0", "seat1", "s-2", "seat.x"];
const MACHINES: [&str; 5] = ["foo", "bar", "a.b", "m-1", "x1"];

const NUMBERS: [&str; 26] = [
    "0", "1", "2", "7", "42", "1000", "1001", "65534", "65535", "65536", "2147483647", "2147483648", "4294967294",
    "4294967295", "4294967296", "1700000000000000", "18446744073709551615", "18446744073709551616", "007", "+5", "-1",
    "-0", "0x10", "0b11", "12abc", " 12",
];
const BOOLEANS: [&str; 14] = ["1", "0", "yes", "no", "y", "n", "true", "false", "t", "f", "on", "off", "YES", "maybe"];
const STATES: [&str; 8] = ["active", "online", "offline", "closing", "lingering", "opening", "Active", "active "];
const TEXTS: [&str; 12] =
    ["tty", "x11", "wayland", "user", "greeter", "container", "vm", "tty2", "pts/0", "gdm", "h\u{f6}st", "a b"];
const WILD: [&str; 14] =
    ["", " ", "a\\", "\\", "a\\ b", "\"", "'", "a\"b", "a'b c'd", "$x", "a;b", "#c", "\u{fffe}", "a=b"];

fn key_kind(key: &str) -> u8 {
    match key {
        "REALTIME" | "VTNR" | "LEADER" | "UID" | "ACTIVE_UID" => b'n',
        "ACTIVE" | "REMOTE" | "CAN_TTY" | "CAN_GRAPHICAL" => b'b',
        "STATE" => b's',
        "SESSIONS" | "ACTIVE_SESSIONS" | "ONLINE_SESSIONS" | "EXTRA_DEVICE_ACCESS" => b'S',
        "SEATS" | "ACTIVE_SEATS" | "ONLINE_SEATS" => b'E',
        "UIDS" => b'U',
        "NETIF" => b'N',
        _ => b't',
    }
}

fn words(rng: &mut Rng, pool: &[&str], max: usize) -> String {
    let n = rng.below(max + 1);
    let mut out = String::new();
    for i in 0..n {
        if i > 0 {
            out += rng.pick(&[" ", " ", " ", "  ", "\t"]);
        }
        out += rng.pick(pool);
    }
    out
}

fn value(rng: &mut Rng, dir: &str, key: &str) -> String {
    if key == "SEAT" && !rng.chance(4) {
        // Mostly a seat that may have a file; sometimes what only the
        // seat of the caller's own session shows, a value that is no
        // file name and is joined to the directory all the same.
        let odd = ["../sessions/c1", "../sessions/7", "/seat0", "./seat1", "seat0/", "nope", "../seats/s-2"];
        return if rng.chance(5) { rng.pick(&odd) } else { rng.pick(&SEATS) }.to_owned();
    }
    if rng.chance(9) {
        return rng.pick(&WILD).to_owned();
    }
    if rng.chance(12) {
        // A value of another kind.
        let any = [rng.pick(&NUMBERS), rng.pick(&BOOLEANS), rng.pick(&STATES), rng.pick(&TEXTS)];
        return rng.pick(&any).to_owned();
    }
    match key_kind(key) {
        b'n' => rng.pick(&NUMBERS).to_owned(),
        // ACTIVE is a flag of a session and a session of a seat.
        b'b' if !(dir == "seats" && key == "ACTIVE") => rng.pick(&BOOLEANS).to_owned(),
        b's' => rng.pick(&STATES).to_owned(),
        b'S' => words(rng, &SESSIONS, 4),
        b'E' => words(rng, &SEATS, 3),
        b'U' => {
            let pool: Vec<&str> = if rng.chance(4) { NUMBERS.to_vec() } else { UIDS.to_vec() };
            let list = words(rng, &pool, 4);
            // Sometimes with a word that cannot be read.
            if rng.chance(12) { format!("{list} x\\") } else { list }
        },
        b'N' => words(rng, &NUMBERS[..12], 4),
        _ => {
            let any = [rng.pick(&TEXTS), rng.pick(&SESSIONS), rng.pick(&SEATS)];
            rng.pick(&any).to_owned()
        },
    }
}

fn keys(dir: &str) -> &'static [&'static str] {
    match dir {
        "users" => &[
            "NAME", "STATE", "REALTIME", "DISPLAY", "SESSIONS", "ACTIVE_SESSIONS", "ONLINE_SESSIONS", "SEATS",
            "ACTIVE_SEATS", "ONLINE_SEATS",
        ],
        "sessions" => &[
            "UID", "USER", "ACTIVE", "REMOTE", "STATE", "SEAT", "TTY", "VTNR", "SERVICE", "TYPE", "CLASS", "DESKTOP",
            "DISPLAY", "REMOTE_USER", "REMOTE_HOST", "LEADER", "REALTIME", "EXTRA_DEVICE_ACCESS", "SCOPE",
        ],
        "seats" => &["IS_SEAT0", "ACTIVE", "ACTIVE_UID", "SESSIONS", "UIDS", "CAN_TTY", "CAN_GRAPHICAL"],
        _ => &["SCOPE", "CLASS", "NETIF", "ROOT"],
    }
}

/// The contents of a file of `dir`.
fn contents(rng: &mut Rng, dir: &str) -> Vec<u8> {
    let mut out = Vec::new();
    if rng.chance(10) {
        out.extend_from_slice(b"# This is private data. Do not parse.\n");
    }
    for key in keys(dir) {
        // Most keys once, some not at all, some twice.
        let times = match rng.below(10) {
            0..=1 => 0,
            2 => 2,
            _ => 1,
        };
        for _ in 0..times {
            let v = value(rng, dir, key);
            // A backslash before the end of the line continues the line,
            // so a value keeps one at its end only in single quotes.
            let form = if v.contains('\\') && rng.chance(2) { 1 } else { rng.below(24) };
            let text = match form {
                0 => format!("{key}=\"{v}\"\n"),
                1 => format!("{key}='{v}'\n"),
                2 => format!("{key}=\n"),
                3 => format!("{key}\n"),
                4 => format!("# {key}={v}\n"),
                5 => format!("export {key}={v}\n"),
                6 => format!(" {key}={v} \n"),
                7 => format!("{key} = {v}\n"),
                8 => format!("{key}={v}\\\n"),
                9 => format!("{key}={v}"),
                10 => format!("{key}={v}\r\n"),
                11 => format!("{}={v}\n", key.to_lowercase()),
                // Quotes and a blank after them.
                12 => format!("{key}=\"{v}\" \n"),
                _ => format!("{key}={v}\n"),
            };
            out.extend_from_slice(text.as_bytes());
        }
    }
    match rng.below(40) {
        // Not UTF-8, in a value and in a key.
        0 => out.extend_from_slice(b"X=\xff\n"),
        1 => {
            let at = rng.below(out.len() + 1);
            out.insert(at, 0xc0);
        },
        2 => out.extend_from_slice(b"\xfe=1\n"),
        // A NUL byte.
        3 => {
            let at = rng.below(out.len() + 1);
            out.insert(at, 0);
        },
        _ => {},
    }
    out
}

/// Fills `tree/dir`, or leaves it out.
fn fill(rng: &mut Rng, tree: &Path, dir: &str, pool: &[&str], extra: &[&str]) {
    let path = tree.join(dir);
    match rng.below(30) {
        0 => return,
        1 => {
            std::fs::write(&path, b"x").unwrap();
            return;
        },
        _ => {},
    }
    std::fs::create_dir(&path).unwrap();
    let mut names: Vec<&str> = pool.iter().copied().filter(|_| !rng.chance(3)).collect();
    names.extend(extra.iter().copied().filter(|_| rng.chance(5)));
    if rng.chance(12) {
        names.clear();
    }
    for name in names {
        let entry = path.join(name);
        match rng.below(20) {
            0 => std::fs::create_dir(&entry).unwrap(),
            1 => std::os::unix::fs::symlink("nowhere", &entry).unwrap(),
            2 => std::os::unix::fs::symlink(pool[0], &entry).unwrap(),
            3 => std::os::unix::fs::symlink("..", &entry).unwrap(),
            4 => std::fs::write(&entry, b"").unwrap(),
            _ => std::fs::write(&entry, contents(rng, dir)).unwrap(),
        }
    }
}

/// Whether the user ids of this seat are asked for: of one that lists no
/// more of them than sessions, as logind writes it. The sessions are the
/// pieces between white space; the user ids are at most as many as such
/// pieces, since a backslash can only join two.
fn uids_are_asked(tree: &Path, seat: &[u8]) -> bool {
    if login::seat_file(seat).is_err() {
        return true;
    }
    let file = std::fs::read(tree.join("seats").join(OsStr::from_bytes(seat))).map_err(|_| 5);
    let pieces = |key: &[u8]| match login::lookup(&file, key) {
        Ok(Some(v)) => v.split(|c| b" \t\n\r".contains(c)).filter(|w| !w.is_empty()).count(),
        _ => 0,
    };
    pieces(b"UIDS") <= pieces(b"SESSIONS")
}

fn commands(rng: &mut Rng, tree: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let other_uids = ["65535", "4294967295", "12345", "1"];
    for _ in 0..3 {
        let uid = if rng.chance(4) { rng.pick(&other_uids) } else { rng.pick(&UIDS) };
        out.push(format!("uid_get_state {uid} s"));
        out.push(format!("uid_get_display {uid} s"));
        out.push(format!("uid_get_login_time {uid} t"));
        for active in ["-1", "0", "1", "5"] {
            out.push(format!("uid_get_sessions {uid} {active} l"));
            out.push(format!("uid_get_seats {uid} {active} l"));
        }
        for active in ["0", "1"] {
            let seat = if rng.chance(8) { rng.pick(&["", "a/b", "..", "nope"]) } else { rng.pick(&SEATS) };
            out.push(format!("uid_is_on_seat {uid} {active} {}", arg(seat.as_bytes())));
        }
    }
    let other_sessions = ["nope", "", "a-b", "a/b", "c1 ", "\u{e9}", ".", ".."];
    for _ in 0..3 {
        let s = arg(if rng.chance(4) { rng.pick(&other_sessions) } else { rng.pick(&SESSIONS) }.as_bytes());
        out.push(format!("session_is_active {s}"));
        out.push(format!("session_is_remote {s}"));
        for field in [
            "state", "username", "seat", "tty", "service", "type", "class", "desktop", "display", "remote_user",
            "remote_host",
        ] {
            out.push(format!("session_get_string {field} {s} s"));
        }
        out.push(format!("session_get_uid {s} u"));
        out.push(format!("session_get_start_time {s} t"));
        out.push(format!("session_get_vt {s} n"));
        out.push(format!("session_get_leader {s} p"));
        out.push(format!("session_get_extra_device_access {s} l"));
    }
    let long = "s".repeat(256);
    let other_seats = ["nope", "", ".", "..", "a/b", ".hidden", "seat0~", long.as_str()];
    for _ in 0..3 {
        let name = if rng.chance(4) { rng.pick(&other_seats) } else { rng.pick(&SEATS) }.as_bytes();
        let s = arg(name);
        for want in ["su", "s", "u", "-"] {
            out.push(format!("seat_get_active {s} {want}"));
        }
        out.push(format!("seat_get_sessions {s} l"));
        out.push(format!("seat_get_sessions {s} ln"));
        out.push(format!("seat_get_sessions {s} -"));
        if uids_are_asked(tree, name) {
            out.push(format!("seat_get_sessions {s} lun"));
            out.push(format!("seat_get_sessions {s} u"));
        }
        out.push(format!("seat_can_tty {s}"));
        out.push(format!("seat_can_graphical {s}"));
        out.push(format!("seat_can_multi_session {s}"));
    }
    // The caller's own session and its seat. The user ids of the seat's
    // sessions are not asked for: see uids_are_asked().
    out.push("session_is_active -".to_owned());
    out.push("session_is_remote -".to_owned());
    for field in [
        "state", "username", "seat", "tty", "service", "type", "class", "desktop", "display", "remote_user",
        "remote_host",
    ] {
        out.push(format!("session_get_string {field} - s"));
    }
    for rest in [
        "session_get_uid - u", "session_get_start_time - t", "session_get_vt - n", "session_get_leader - p",
        "session_get_extra_device_access - l", "seat_get_active - su", "seat_get_active - s", "seat_get_active - u",
        "seat_get_active - -", "seat_get_sessions - l", "seat_get_sessions - ln", "seat_get_sessions - -",
        "seat_can_tty -", "seat_can_graphical -", "seat_can_multi_session -",
    ] {
        out.push(rest.to_owned());
    }
    for active in ["0", "1"] {
        out.push(format!("uid_is_on_seat {} {active} -", rng.pick(&UIDS)));
        out.push(format!("uid_is_on_seat 4294967295 {active} -"));
    }
    let long = "m".repeat(65);
    let other_machines =
        ["nope", "", ".host", "-a", "a-", "a..b", "a.", "a-.b", "a.-b", "a_b", "unit:x", long.as_str(), "A.b-c"];
    for _ in 0..3 {
        let m = arg(if rng.chance(3) { rng.pick(&other_machines) } else { rng.pick(&MACHINES) }.as_bytes());
        out.push(format!("machine_get_class {m} s"));
        out.push(format!("machine_get_ifindices {m} i"));
    }
    if rng.chance(3) {
        out.push("machine_get_class - s".to_owned());
        out.push("machine_get_ifindices - i".to_owned());
    }
    out.push("get_seats l".to_owned());
    out.push("get_sessions l".to_owned());
    out.push("get_uids u".to_owned());
    out.push("get_machine_names l".to_owned());
    out
}

// ---- processes ----

const PIDS: [&str; 6] = ["1", "self", "2", "3", "4", "5"];
const ROOTS: [&str; 6] = ["", "", "/sys", "/a/b", "/user.slice", "/x.slice"];
const SLICES: [&str; 12] = [
    "user.slice", "user-1000.slice", "user-0.slice", "user-65535.slice", "user-x.slice", "machine.slice",
    "system.slice", "system-foo.slice", "-.slice", "a-b.slice", "bad.slice.x", "user-1000-x.slice",
];
const UNITS: [&str; 16] = [
    "session-7.scope", "session-c1.scope", "session-.scope", "session-a b.scope", "foo.service", "bar.scope",
    "user@1000.service", "user@0.service", "user@x.service", "init.scope", "_foo.service", "_cpu.service",
    "foo.mount", "foo", "x.slice", "foo@bar.service",
];
const REST: [&str; 8] = ["sub", "a/b", "..", ".", "", "x.service", "payload ", "user.slice"];

/// A path of a control group, with the usual parts in the usual order
/// most of the time.
fn cgroup_path(rng: &mut Rng) -> String {
    let mut p = String::new();
    if !rng.chance(4) {
        p.push_str(rng.pick(&ROOTS));
    }
    if rng.chance(25) {
        p.insert_str(0, "/..");
    }
    for _ in 0..rng.below(4) {
        p.push('/');
        if rng.chance(12) {
            p.push('/');
        }
        p.push_str(rng.pick(&SLICES));
    }
    for _ in 0..rng.below(3) {
        p.push('/');
        p.push_str(rng.pick(&UNITS));
        if rng.chance(3) {
            p.push('/');
            p.push_str(rng.pick(&SLICES));
        }
    }
    for _ in 0..rng.below(3) {
        p.push('/');
        p.push_str(rng.pick(&REST));
    }
    match rng.below(12) {
        0 => p.push_str(" (deleted)"),
        1 => p.push('/'),
        2 => p.push_str(" (deleted) (deleted)"),
        3 => p = p.trim_start_matches('/').to_owned(),
        _ => {},
    }
    p
}

/// A `cgroup` file of `/proc`: the line of the unified hierarchy, mostly,
/// and lines of others.
fn cgroup_file(rng: &mut Rng, init: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let junk = ["12:pids:/x", "1:name=systemd:/user.slice", "", "0", "0:", "0:x", "00::/x", " 0::/x", "0", "0:/x"];
    let ends: [&[u8]; 4] = [b"\n", b"\n", b"\n", b"\n\n"];
    for _ in 0..rng.below(3) {
        if rng.chance(3) {
            out.extend_from_slice(rng.pick(&junk).as_bytes());
            out.extend_from_slice(rng.pick(&ends));
        }
    }
    if !rng.chance(10) {
        let path = if init {
            let mut p = rng.pick(&ROOTS).to_owned();
            match rng.below(6) {
                0 => {},
                1 => p.push_str("/init.scope/x"),
                2 => p.push('/'),
                _ => p.push_str("/init.scope"),
            }
            p
        } else {
            cgroup_path(rng)
        };
        out.extend_from_slice(if rng.chance(8) { b"0:name=x:" } else { b"0::" });
        out.extend_from_slice(path.as_bytes());
        if !rng.chance(6) {
            out.extend_from_slice(rng.pick(&ends));
        }
    }
    if rng.chance(4) {
        out.extend_from_slice(b"0::/late.service\n");
    }
    if rng.chance(40) {
        out.push(0xff);
    }
    out
}

/// Fills `tree/proc` and the links of `tree/machines` that name the
/// machine of a unit.
fn processes(rng: &mut Rng, tree: &Path) {
    let proc = tree.join("proc");
    if rng.chance(40) {
        return;
    }
    std::fs::create_dir(&proc).unwrap();
    // The root most of the files of this tree agree on.
    let root = rng.pick(&ROOTS);
    for pid in PIDS {
        let dir = proc.join(pid);
        match rng.below(if pid == "1" { 20 } else { 8 }) {
            0 => continue,
            1 => {
                std::fs::write(&dir, b"x").unwrap();
                continue;
            },
            _ => {},
        }
        std::fs::create_dir(&dir).unwrap();
        let file = dir.join("cgroup");
        match rng.below(25) {
            0 => {},
            1 => std::fs::create_dir(&file).unwrap(),
            2 => std::os::unix::fs::symlink("nowhere", &file).unwrap(),
            // The manager at the root, and the caller in a session that
            // may have a file.
            3..=16 if pid == "1" => std::fs::write(&file, format!("0::{root}/init.scope\n")).unwrap(),
            3..=14 if pid == "self" => {
                let session = rng.pick(&SESSIONS);
                let line = format!("0::{root}/user.slice/user-1000.slice/session-{session}.scope\n");
                std::fs::write(&file, line).unwrap();
                // Most of the time that session has a file that names a
                // seat, whatever else is in it.
                let own = tree.join("sessions").join(session);
                if !rng.chance(4) && tree.join("sessions").is_dir() && !own.is_dir() {
                    let _ = std::fs::remove_file(&own);
                    let mut contents = contents(rng, "sessions");
                    if contents.contains(&0) || std::str::from_utf8(&contents).is_err() {
                        contents.clear();
                    }
                    contents.extend_from_slice(format!("\nSEAT={}\n", value(rng, "sessions", "SEAT")).as_bytes());
                    std::fs::write(&own, contents).unwrap();
                }
            },
            _ => std::fs::write(&file, cgroup_file(rng, pid == "1")).unwrap(),
        }
    }
    let machines = tree.join("machines");
    if !machines.is_dir() {
        return;
    }
    for unit in UNITS {
        let link = machines.join(format!("unit:{unit}"));
        if link.symlink_metadata().is_ok() || rng.chance(3) {
            continue;
        }
        match rng.below(10) {
            0 => std::fs::write(&link, b"NAME=x\n").unwrap(),
            1 => std::fs::create_dir(&link).unwrap(),
            2 => std::os::unix::fs::symlink("", &link).unwrap_or(()),
            3 => std::os::unix::fs::symlink("../a b/\u{e9}", &link).unwrap(),
            _ => std::os::unix::fs::symlink(rng.pick(&MACHINES), &link).unwrap(),
        }
    }
}

fn process_commands(rng: &mut Rng, out: &mut Vec<String>) {
    let fields = [
        "session", "unit", "user_unit", "machine_name", "slice", "user_slice", "cgroup", "unit_cgroup",
        "user_unit_cgroup",
    ];
    let pids = ["0", "1", "2", "3", "4", "5", "99", "-1", "-2147483648", "2147483647"];
    for _ in 0..4 {
        let pid = if rng.chance(6) { rng.pick(&pids) } else { rng.pick(&pids[..6]) };
        for field in fields {
            let ret = if rng.chance(10) { "-" } else { "s" };
            out.push(format!("pid_get_string {field} {pid} {ret}"));
        }
        let ret = if rng.chance(10) { "-" } else { "u" };
        out.push(format!("pid_get_owner_uid {pid} {ret}"));
    }
}

struct Trees {
    /// Removed with everything in it when the test is over.
    top: PathBuf,
    /// Each tree and the commands for it.
    trees: Vec<(PathBuf, Vec<String>)>,
}

impl Drop for Trees {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.top);
    }
}

/// The names of exported functions, as the library has them.
macro_rules! exported {
    ($($function:ident),* $(,)?) => { [$(stringify!($function)),*] };
}

/// The monitor's functions, which the oracle program calls in a row for
/// the command `monitor` and with NULL for `monitor_null`.
const MONITOR: [&str; 6] = exported![
    sd_login_monitor_new,
    sd_login_monitor_get_fd,
    sd_login_monitor_get_events,
    sd_login_monitor_get_timeout,
    sd_login_monitor_flush,
    sd_login_monitor_unref,
];

/// Commands that make a monitor of each category, of all, and of what is
/// none, and have the program move a file into one of the tree's
/// directories, watched or not, and delete it again.
fn monitor_commands(rng: &mut Rng, out: &mut Vec<String>) {
    assert!(MONITOR.iter().all(|f| f.starts_with("sd_login_monitor_")));
    let categories = ["-", "-", "seat", "session", "uid", "machine", "seat", "session", "uid", "machine", "x", "", "Seat"];
    let dirs = ["seats", "sessions", "users", "machines", "seats", "sessions", "users", "machines", "proc", "-"];
    for _ in 0..3 {
        out.push(format!("monitor {} {}", rng.pick(&categories), rng.pick(&dirs)));
    }
    if rng.chance(10) {
        out.push("monitor_null".to_owned());
    }
}

/// The functions that take a pidfd and those that take a socket.
const BY_DESCRIPTOR: [&str; 20] = exported![
    sd_pidfd_get_session,
    sd_pidfd_get_unit,
    sd_pidfd_get_user_unit,
    sd_pidfd_get_machine_name,
    sd_pidfd_get_slice,
    sd_pidfd_get_user_slice,
    sd_pidfd_get_cgroup,
    sd_pidfd_get_unit_cgroup,
    sd_pidfd_get_user_unit_cgroup,
    sd_pidfd_get_owner_uid,
    sd_peer_get_session,
    sd_peer_get_unit,
    sd_peer_get_user_unit,
    sd_peer_get_machine_name,
    sd_peer_get_slice,
    sd_peer_get_user_slice,
    sd_peer_get_cgroup,
    sd_peer_get_unit_cgroup,
    sd_peer_get_user_unit_cgroup,
    sd_peer_get_owner_uid,
];

/// Commands that have the oracle program make a pidfd or a socket and
/// call one of those functions on it. The program shows the files of one
/// of the tree's processes for the descriptor's process. Only the
/// exported functions can be asked: a tree cannot name the process of a
/// descriptor of this test.
fn descriptor_commands(rng: &mut Rng, out: &mut Vec<String>) {
    let pidfds = ["self", "zombie", "dead", "pipe", "sock", "closed", "-1", "-7"];
    let peers = ["pair", "dgram", "zombie", "dead", "unconnected", "inet", "pipe", "closed", "-1"];
    let names = ["2", "3", "4", "5", "2", "3", "4", "5", "self", "1", "99"];
    for by in ["pidfd", "peer"] {
        for _ in 0..2 {
            let kind = match (rng.chance(2), by) {
                (true, _) => "child",
                (false, "pidfd") => rng.pick(&pidfds),
                (false, _) => rng.pick(&peers),
            };
            let name = rng.pick(&names);
            let prefix = format!("sd_{by}_get_");
            for field in BY_DESCRIPTOR.iter().filter_map(|f| f.strip_prefix(prefix.as_str())) {
                if rng.chance(3) {
                    continue;
                }
                let null = rng.chance(8);
                out.push(if field == "owner_uid" {
                    format!("{by}_get_owner_uid {kind} {name} {}", if null { "-" } else { "u" })
                } else {
                    format!("{by}_get_string {field} {kind} {name} {}", if null { "-" } else { "s" })
                });
            }
        }
    }
}

fn trees(oracle: &BusOracle, what: &str) -> Trees {
    let top = std::env::temp_dir().join(format!("sd-oxide-login-{}-{what}", std::process::id()));
    let _ = std::fs::remove_dir_all(&top);
    std::fs::create_dir_all(&top).unwrap();
    let mut rng = Rng(oracle.seed);
    let mut trees = Vec::new();
    let mut n = 0;
    while n < oracle.cases {
        let tree = top.join(trees.len().to_string());
        std::fs::create_dir(&tree).unwrap();
        fill(&mut rng, &tree, "users", &UIDS, &[".1000", "1000~", "01", "65535", "4294967295", "x", "-1", "12345", "lost+found"]);
        fill(&mut rng, &tree, "sessions", &SESSIONS, &[".c1", "c1~", "a-b", "c1.rpmsave", "c1.swp", "nope"]);
        fill(&mut rng, &tree, "seats", &SEATS, &[".hidden", "seat0~", "seat0.bak", "nope"]);
        let long = "m".repeat(65);
        let extra =
            ["unit:foo.service", "unit:x", ".host", "a_b", "-a", "a-.b", "A.b-c", "foo.dpkg-old", long.as_str()];
        fill(&mut rng, &tree, "machines", &MACHINES, &extra);
        processes(&mut rng, &tree);
        let mut commands = commands(&mut rng, &tree);
        process_commands(&mut rng, &mut commands);
        // Now and then without the pointers for the results.
        for c in &mut commands {
            let (function, out) = (c.split(' ').next().unwrap(), c.rsplit(' ').next().unwrap());
            if has_out(function) && out.len() == 1 && out != "-" && out != "=" && rng.chance(8) {
                let cut = c.len() - 1;
                c.replace_range(cut.., "-");
            }
        }
        if what == "exported" {
            descriptor_commands(&mut rng, &mut commands);
            monitor_commands(&mut rng, &mut commands);
        }
        n += commands.len();
        trees.push((tree, commands));
    }
    Trees { top, trees }
}

/// The commands for the oracle, a `root` before those of each tree, and
/// our answers to them.
fn both(trees: &Trees, planted: usize) -> (Vec<String>, Vec<String>) {
    let (mut commands, mut lines) = (Vec::new(), Vec::new());
    for (tree, list) in &trees.trees {
        commands.push(format!("root {}", arg(tree.as_os_str().as_bytes())));
        lines.push("0".to_owned());
        let login = Login::at(tree);
        for c in list {
            let words: Vec<&str> = c.split(' ').collect();
            lines.push(ours(&login, &words, planted));
            commands.push(c.clone());
        }
    }
    (commands, lines)
}

/// How often each function gave each result.
fn tally(commands: &[String], lines: &[String]) -> String {
    let mut by: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    for (c, l) in commands.iter().zip(lines) {
        let w: Vec<&str> = c.split(' ').collect();
        // The calls about the caller's own session or seat apart.
        let name = match w[0] {
            "session_get_string" => 2,
            "uid_is_on_seat" => 3,
            f if f.starts_with("session_") || f.starts_with("seat_") => 1,
            _ => 0,
        };
        let function = match w[0] {
            // By the kind of descriptor.
            "pidfd_get_string" | "peer_get_string" => format!("{} ({})", w[0], w[2]),
            "pidfd_get_owner_uid" | "peer_get_owner_uid" => format!("{} ({})", w[0], w[1]),
            // By what happened to the monitor.
            "monitor" => format!("monitor ({})", l.split(' ').filter(|p| p.starts_with("woken=")).collect::<String>()),
            _ if name > 0 && w[name] == "-" => format!("{} (own)", w[0]),
            _ => w[0].to_owned(),
        };
        let code = l.split(' ').next().unwrap();
        let result = code.strip_prefix('-').map_or("ok".to_owned(), |errno| format!("E{errno}"));
        *by.entry(function).or_default().entry(result).or_default() += 1;
    }
    by.iter()
        .filter(|(f, _)| f.as_str() != "root")
        .map(|(f, r)| format!("{f}: {}", r.iter().map(|(k, n)| format!("{k} {n}")).collect::<Vec<_>>().join(", ")))
        .collect::<Vec<_>>()
        .join("\n  ")
}

#[test]
fn matches_upstream_on_generated_trees() {
    let Some(oracle) = BusOracle::login(30000) else { return };
    let trees = trees(&oracle, "trees");
    let (commands, lines) = both(&trees, 0);
    eprintln!("{} trees; results by function:\n  {}", trees.trees.len(), tally(&commands, &lines));
    oracle.compare("sd-login, files", &commands, &lines);
}

/// The exported functions: the oracle program again, with the Rust
/// `libsystemd.so.0` in the place of v263's, so that the same C calls go
/// through the `shim!`s, their result pointers included.
#[test]
fn the_exported_functions_match_upstream() {
    let Some(oracle) = BusOracle::login(30000) else { return };
    oracle.assert_libraries();
    let trees = trees(&oracle, "exported");
    let mut commands = Vec::new();
    for (tree, list) in &trees.trees {
        commands.push(format!("root {}", arg(tree.as_os_str().as_bytes())));
        commands.extend(list.iter().cloned());
    }
    let ours = oracle.run_on_ours(&commands.iter().map(|c| format!("{c}\n")).collect::<String>());
    eprintln!("the exported functions:\n  {}", tally(&commands, &ours));
    oracle.compare("sd-login, the exported functions", &commands, &ours);
    if oracle.cases >= 30000 {
        assert_enough_succeed(&commands, &ours);
    }
}

/// Two libraries that fail alike in every call would be no difference. Of
/// this many calls one in ten has to succeed, and one at least of each of
/// the 65 functions but the monitor's; twenty monitors have to see a file
/// come and go, be emptied and be closed.
fn assert_enough_succeed(commands: &[String], ours: &[String]) {
    let mut by: BTreeMap<String, usize> = BTreeMap::new();
    let mut monitors = 0;
    for (c, l) in commands.iter().zip(ours) {
        let w: Vec<&str> = c.split(' ').collect();
        let ok = usize::from(!l.starts_with('-'));
        match w[0] {
            "root" => {},
            "monitor" => {
                let seen = "woken=1 flush=0 flushed=1 deleted=1 flush=0 flushed=1 many=1 flush=0 flushed=1 again=0 unref=11";
                monitors += usize::from(l.starts_with("0 fd=1111 ") && l.ends_with(seen));
            },
            "monitor_null" => {},
            f if f.ends_with("_get_string") => *by.entry(format!("{f} {}", w[1])).or_default() += ok,
            f => *by.entry(f.to_owned()).or_default() += ok,
        }
    }
    let never: Vec<_> = by.iter().filter(|(_, n)| **n == 0).map(|(f, _)| f).collect();
    assert!(by.len() == 65 && never.is_empty(), "{} functions were called, never with success: {never:?}", by.len());
    let ok: usize = by.values().sum();
    eprintln!("the exported functions: {ok} calls succeeded, {monitors} monitors saw a file");
    assert!(ok >= commands.len() / 10, "only {ok} of {} calls succeeded", commands.len());
    assert!(monitors >= 20, "only {monitors} monitors saw a file come and go");
}

/// The process of a pidfd and of the peer of a socket on kernels that
/// answer in different ways, which `login-oracle` stands in for: without
/// `SO_PEERPIDFD` (`SO_PEERCRED` is asked), without `PIDFD_GET_INFO` (the
/// `fdinfo` file is read), with an error that is no reason to ask
/// otherwise, and with a descriptor that names another process, or none,
/// once the files were read.
///
/// Each kernel and tree is a process of its own: the library remembers
/// that the kernel refused `PIDFD_GET_INFO` and does not ask again.
#[test]
fn descriptors_on_different_kernels() {
    let Some(oracle) = BusOracle::login(30000) else { return };
    let trees = trees(&oracle, "kernels");
    let refused = ["- -", "92 -", "- 25", "92 25", "95 22", "1 -", "- 1"];
    let again = ["-", "other", "gone", "foreign"];
    let (mut cases, mut differences) = (0, 0);
    for refused in refused {
        for again in again {
            let mut ours_all = Vec::new();
            for (tree, _) in trees.trees.iter().take(8) {
                let mut script = format!("root {}\nkernel {refused} {again}\n", arg(tree.as_os_str().as_bytes()));
                // Only descriptors that have a process, or are none: any
                // other makes the kernel refuse PIDFD_GET_INFO.
                for (by, kinds) in [
                    ("pidfd", ["closed", "child", "zombie", "dead", "self"].as_slice()),
                    ("peer", &["closed", "child", "zombie", "dead", "pair", "unconnected"]),
                ] {
                    for kind in kinds {
                        for name in ["2", "3", "self"] {
                            for field in ["session", "cgroup", "unit_cgroup"] {
                                script.push_str(&format!("{by}_get_string {field} {kind} {name} s\n"));
                            }
                            script.push_str(&format!("{by}_get_owner_uid {kind} {name} u\n"));
                        }
                    }
                }
                let (theirs, ours) = (oracle.run(&script), oracle.run_on_ours(&script));
                assert_eq!((theirs.len(), ours.len()), (script.lines().count(), script.lines().count()));
                cases += theirs.len();
                for ((command, theirs), ours) in script.lines().zip(&theirs).zip(&ours) {
                    if theirs != ours {
                        differences += 1;
                        eprintln!("kernel {refused} {again}, command: {command}\nupstream: {theirs}\nours:     {ours}");
                    }
                }
                ours_all.extend(ours.into_iter().skip(2));
            }
            let count = |what: &str| ours_all.iter().filter(|l| l.split(' ').next() == Some(what)).count();
            let (ok, changed) = (count("0"), count("-3") + count("-66"));
            eprintln!("kernel {refused} {again}: {ok} answers, {changed} ESRCH or EREMOTE, of {}", ours_all.len());
            assert!(count("-9") > 0, "no descriptor was refused as not open");
            // Every kind of kernel but the one that lets no pidfd be
            // read has answers, and none is given once the process of
            // the descriptor has changed.
            match (refused, again) {
                ("- 1", _) => assert_eq!(ok, 0),
                (_, "-") => assert!(ok >= 20, "only {ok} answers"),
                _ => assert!(ok == 0 && changed >= 20, "{ok} answers, {changed} refusals"),
            }
        }
    }
    eprintln!("sd-login, descriptors: compared {cases} cases, {differences} differences");
    assert_eq!(differences, 0);
}

/// Files about as large as upstream reads. They are holes, so one that is
/// read is `EBADMSG` for its NUL bytes, and one that is too large `E2BIG`.
#[test]
fn matches_upstream_on_large_files() {
    let Some(oracle) = BusOracle::login(30000) else { return };
    const MIB: u64 = 1024 * 1024;
    let top = std::env::temp_dir().join(format!("sd-oxide-login-{}-large", std::process::id()));
    let _ = std::fs::remove_dir_all(&top);
    std::fs::create_dir_all(top.join("sessions")).unwrap();
    // Not the very byte where it turns: that is up to malloc().
    let sizes = [MIB, 64 * MIB - 2, 64 * MIB - 1, 64 * MIB, 64 * MIB + 1, 64 * MIB + 8192, 65 * MIB, 200 * MIB];
    let mut commands = Vec::new();
    for (i, size) in sizes.iter().enumerate() {
        let name = format!("c{i}");
        std::fs::File::create(top.join("sessions").join(&name)).unwrap().set_len(*size).unwrap();
        commands.push(format!("session_get_uid {} u", arg(name.as_bytes())));
    }
    let trees = Trees { top: top.clone(), trees: vec![(top, commands)] };
    let (commands, lines) = both(&trees, 0);
    let results: Vec<&str> = lines.iter().skip(1).map(String::as_str).collect();
    assert_eq!(results, ["-74", "-74", "-74", "-74", "-74", "-7", "-7", "-7"]);
    oracle.compare("sd-login, large files", &commands, &lines);
}

/// The test of the test: each of these bugs in an answer is noticed. Some
/// are rare: with the default seed the fifth shows in none of the first
/// 5000 calls, which is what `tools/stats.sh` asks for. So this test always
/// makes at least 30000.
#[test]
fn notices_planted_bugs() {
    let Some(mut oracle) = BusOracle::login(30000) else { return };
    oracle.cases = oracle.cases.max(30000);
    let trees = trees(&oracle, "planted");
    let mut found = Vec::new();
    for planted in 1..=7 {
        let (commands, lines) = both(&trees, planted);
        found.push(oracle.count_differences(&commands, &lines));
    }
    eprintln!("planted bugs: differences per bug: {found:?}");
    assert!(found.iter().all(|n| *n > 0), "a planted bug went unnoticed: {found:?}");
}
