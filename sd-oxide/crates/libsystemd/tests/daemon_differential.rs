// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of sd-daemon: the same generated calls, in the same
//! generated environment and with the same descriptors, go into upstream's
//! `libsystemd.so.0` and into the Rust one, through
//! `tools/oracle/libsystemd-driver.c`, and any difference fails. What the
//! notification functions send is received and compared too.
//!
//! Environment: see `common/mod.rs` (`SD_ORACLE_LIBSYSTEMD`,
//! `SD_OXIDE_LIBSYSTEMD`, `SD_ORACLE_CASES`, `SD_ORACLE_SEED`,
//! `SD_ORACLE_SKIP=1`).
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, opt, Oracle, Rng};
use std::fmt::Write;

/// The name of a library function, as the driver's command. Written as an
/// identifier so that `tools/progress.py` sees which functions this test
/// reaches.
macro_rules! call {
    ($name:ident) => {
        stringify!($name)
    };
}

const NUMBERS: &[&[u8]] = &[
    b"", b"0", b"1", b"2", b"3", b"5", b"-1", b"+2", b" 2", b"2 ", b"02", b"0x2", b"0b11", b"0o3", b"2.5", b"abc", b"1e3",
    b"4294967296", b"4294967295", b"2147483647", b"2147483648", b"2147483645", b"2147483644", b"1000000",
    b"18446744073709551615", b"18446744073709551616", b"-0", b"\t3", b"3\n", b"1073741824",
    // "0b" and "0o" count only at the start, and once; what follows them may
    // have white space and a sign, and is negated as strtoul() does it.
    b"+0b11", b"-0b11", b"0b0b1", b"0B11", b"0B0b1", b"0o0b1", b"+0o3", b"0b", b"0b -1", b"0b -11", b"0b -0", b"0b +11", b"0o -3",
    b"0b -1111111111111111111111111111111111111111111111111111111111111111",
    b"0b -11111111111111111111111111111111111111111111111111111111111111111", b"0b -1111111111111111111111111111111111111111111111111111111111111101",
];

/// Sets one of the variables that hold a pid. Not in the driver's form
/// `zero`, a leading 0: that is an octal number or an error, depending on
/// the digits of the pid, which differs between the two runs.
fn gen_pid_env(rng: &mut Rng, name: &str, script: &mut String) {
    match rng.below(12) {
        0 => {}
        1 => writeln!(script, "setenv {name} {}", hex(rng.pick(NUMBERS))).unwrap(),
        2 => writeln!(script, "setenv_pid {name} {} d", rng.pick::<str>(&["1", "-1", "4194304"])).unwrap(),
        3 => writeln!(script, "setenv_pid {name} 0 {}", rng.pick::<str>(&["x", "o", "sp", "plus", "nl"])).unwrap(),
        _ => writeln!(script, "setenv_pid {name} 0 d").unwrap(),
    }
}

const NAME_PARTS: &[&[u8]] = &[
    b"a", b"b", b"foo", b"http", b":", b":", b":", b"::", b"\\", b"\\:", b"\"", b"'", b" ", b"-", b"_", b".", b"\xc3\xa4",
    b"\xff", b"\x01", b"/", b"unknown", b"stored", b"connection",
];

fn gen_listen(rng: &mut Rng, script: &mut String) {
    gen_pid_env(rng, "LISTEN_PID", script);
    match rng.below(8) {
        0 => writeln!(script, "setenv_pidfdid LISTEN_PIDFDID 0").unwrap(),
        1 => writeln!(script, "setenv_pidfdid LISTEN_PIDFDID 1").unwrap(),
        2 => writeln!(script, "setenv LISTEN_PIDFDID {}", hex(rng.pick(NUMBERS))).unwrap(),
        _ => {}
    }
    let n = rng.below(6);
    match rng.below(10) {
        0 => {}
        1 | 2 => writeln!(script, "setenv LISTEN_FDS {}", hex(rng.pick(NUMBERS))).unwrap(),
        _ => writeln!(script, "setenv LISTEN_FDS {}", hex(n.to_string().as_bytes())).unwrap(),
    }
    if !rng.chance(3) {
        let mut names = Vec::new();
        match rng.below(4) {
            // as many names as descriptors, or one off
            0 | 1 => {
                let count = (n + rng.below(3)).saturating_sub(1);
                for i in 0..count {
                    if i > 0 {
                        names.push(b':');
                    }
                    names.extend_from_slice(rng.pick(&NAME_PARTS[..3]));
                }
            }
            _ => {
                for _ in 0..rng.below(8) {
                    names.extend_from_slice(rng.pick(NAME_PARTS));
                }
            }
        }
        writeln!(script, "setenv LISTEN_FDNAMES {}", hex(&names)).unwrap();
    }
    // Descriptors from 3 on; now and then one is missing.
    for slot in 3..3 + n + rng.below(2) {
        if rng.chance(10) {
            continue;
        }
        writeln!(script, "fd {slot} {}", rng.pick::<str>(&["null", "pipe", "zero"])).unwrap();
        if rng.chance(2) {
            writeln!(script, "cloexec {slot} 1").unwrap();
        }
    }
    for _ in 0..1 + rng.below(3) {
        let unset = rng.below(2);
        if rng.chance(2) {
            writeln!(script, "{} {unset}", call!(sd_listen_fds)).unwrap();
        } else {
            writeln!(script, "{} {unset} {}", call!(sd_listen_fds_with_names), u8::from(!rng.chance(5))).unwrap();
        }
    }
}

fn gen_watchdog(rng: &mut Rng, script: &mut String) {
    gen_pid_env(rng, "WATCHDOG_PID", script);
    if !rng.chance(8) {
        writeln!(script, "setenv WATCHDOG_USEC {}", hex(rng.pick(NUMBERS))).unwrap();
    }
    for _ in 0..1 + rng.below(2) {
        writeln!(script, "{} {} {}", call!(sd_watchdog_enabled), rng.below(2), u8::from(!rng.chance(5))).unwrap();
    }
}

/// Makes a descriptor of a random kind in `slot`; what it is, for the
/// questions that follow.
fn gen_fd(rng: &mut Rng, oracle: &Oracle, case: usize, slot: usize, script: &mut String) -> (Vec<u8>, &'static str) {
    let path = |what: &str| oracle.dir.join(format!("{what}{case}")).to_str().unwrap().as_bytes().to_vec();
    let listening = rng.below(2);
    let socket_type = *rng.pick::<&str>(&[&"stream", &"dgram", &"seqpacket"]);
    match rng.below(14) {
        0 => {
            writeln!(script, "fd {slot} null").unwrap();
            (b"/dev/null".to_vec(), "special")
        }
        1 => {
            writeln!(script, "fd {slot} zero").unwrap();
            (b"/dev/zero".to_vec(), "special")
        }
        2 => {
            let p = path("file");
            writeln!(script, "fd {slot} file {}", String::from_utf8_lossy(&p)).unwrap();
            (p, "special")
        }
        3 => {
            let p = oracle.dir.to_str().unwrap().as_bytes().to_vec();
            writeln!(script, "fd {slot} dir {}", String::from_utf8_lossy(&p)).unwrap();
            (p, "special")
        }
        4 => {
            let p = path("fifo");
            writeln!(script, "fd {slot} fifo {}", String::from_utf8_lossy(&p)).unwrap();
            (p, "fifo")
        }
        5 => {
            writeln!(script, "fd {slot} pipe").unwrap();
            (Vec::new(), "fifo")
        }
        6 => {
            let name = format!("/sdo-{}-{case}", std::process::id());
            writeln!(script, "fd {slot} mq {name}").unwrap();
            (name.into_bytes(), "mq")
        }
        7 | 8 => {
            let address = match rng.below(4) {
                0 => None,
                1 => Some(format!("\0sdo-{}-{case}", std::process::id()).into_bytes()),
                _ => Some(path("socket")),
            };
            let listening = if socket_type == "dgram" || address.is_none() { 0 } else { listening };
            writeln!(script, "fd {slot} unix {socket_type} {} {listening}", opt(address.as_deref())).unwrap();
            (address.unwrap_or_default(), "unix")
        }
        9 => {
            writeln!(script, "fd {slot} pidfd").unwrap();
            (Vec::new(), "pidfd")
        }
        10 => (Vec::new(), "closed"),
        _ => {
            let family = if rng.chance(2) { 2 } else { 10 };
            let socket_type = if socket_type == "seqpacket" { "stream" } else { socket_type };
            let listening = if socket_type == "dgram" { 0 } else { listening };
            writeln!(script, "fd {slot} inet {family} {socket_type} {listening}").unwrap();
            (Vec::new(), "inet")
        }
    }
}

fn gen_is(rng: &mut Rng, oracle: &Oracle, case: usize, script: &mut String) {
    let slot = 3 + rng.below(3);
    let (name, kind) = gen_fd(rng, oracle, case, slot, script);
    let fd = if rng.chance(12) { rng.pick::<str>(&["-1", "99", "0"]).to_owned() } else { slot.to_string() };
    for _ in 0..2 + rng.below(6) {
        let socket_type = *rng.pick::<&str>(&[&"stream", &"dgram", &"seqpacket", &"0", &"-1", &"3"]);
        let listening = *rng.pick::<&str>(&[&"-1", &"0", &"1", &"2"]);
        let family = *rng.pick::<&str>(&[&"0", &"1", &"2", &"10", &"16", &"-1", &"40"]);
        // The path the descriptor has, another one, or none.
        let path = match rng.below(6) {
            0 => None,
            1 => Some(b"/dev/null".to_vec()),
            2 => Some(oracle.dir.join("missing").to_str().unwrap().as_bytes().to_vec()),
            3 => Some(Vec::new()),
            _ => Some(name.clone()),
        };
        let want = match rng.below(9) {
            0 => "fifo",
            1 => "special",
            2 => "mq",
            3 => "unix",
            4 => "inet",
            _ => kind,
        };
        match (want, rng.below(3)) {
            ("fifo", _) => writeln!(script, "{} {fd} {}", call!(sd_is_fifo), opt(path.as_deref())).unwrap(),
            ("special", _) => writeln!(script, "{} {fd} {}", call!(sd_is_special), opt(path.as_deref())).unwrap(),
            ("mq", _) => writeln!(script, "{} {fd} {}", call!(sd_is_mq), opt(path.as_deref())).unwrap(),
            ("unix", 0) | ("closed" | "pidfd", _) | ("inet", 0) => {
                writeln!(script, "{} {fd} {family} {socket_type} {listening}", call!(sd_is_socket)).unwrap()
            }
            ("unix", _) => {
                // An abstract name is given with its length; a path with 0
                // or its length, and sometimes a wrong length.
                let mut p = path.filter(|p| !p.contains(&b'\n'));
                if rng.chance(8) {
                    p = Some(vec![b'a'; 100 + rng.below(20)]);
                }
                let length = match (&p, rng.below(6)) {
                    (Some(p), 0) => rng.below(p.len() + 2).to_string(),
                    (Some(p), 1) if !p.is_empty() && p[0] != 0 => "0".to_owned(),
                    (Some(p), _) if p.first() == Some(&0) => "full".to_owned(),
                    (_, 2) => "full".to_owned(),
                    _ => "0".to_owned(),
                };
                // The driver cannot pass an embedded NUL in a hex string
                // other than as the first byte of an abstract name.
                writeln!(script, "{} {fd} {socket_type} {listening} {} {length}", call!(sd_is_socket_unix), opt(p.as_deref()))
                    .unwrap();
            }
            (_, 1) => {
                let port = *rng.pick::<&str>(&[&"0", &"self", &"self+1", &"1"]);
                writeln!(script, "{} {fd} {family} {socket_type} {listening} {port}", call!(sd_is_socket_inet)).unwrap();
            }
            _ => {
                let mode = *rng
                    .pick::<&str>(&[&"same", &"same", &"port0", &"port+1", &"addr", &"flow", &"scope", &"fam4", &"fam6", &"famunix", &"null"]);
                let length = *rng.pick::<&str>(&[&"full", &"full", &"full", &"0", &"1", &"2", &"8", &"16", &"28", &"27", &"110", &"200"]);
                let length = if mode == "null" { "0" } else { length };
                writeln!(script, "{} {fd} {socket_type} {mode} {length} {listening}", call!(sd_is_socket_sockaddr)).unwrap();
            }
        }
    }
    if kind == "mq" {
        writeln!(script, "unlink_mq {}", String::from_utf8_lossy(&name)).unwrap();
    }
}

const STATES: &[&[u8]] = &[
    b"READY=1", b"", b"STATUS=working", b"READY=1\nSTATUS=up\nMAINPID=12", b"WATCHDOG=1", b"FDSTORE=1\nFDNAME=x", b"X=\xff\xfe",
    b"STOPPING=1", b"ERRNO=2", b"BARRIER=1", b"%s%d%n", b"\n",
];

fn gen_notify(rng: &mut Rng, oracle: &Oracle, case: usize, script: &mut String) {
    let path = oracle.dir.join(format!("notify{case}")).to_str().unwrap().as_bytes().to_vec();
    let abstract_name = format!("sdo-{}-{case}", std::process::id()).into_bytes();
    let socket_type = if rng.chance(4) { *rng.pick::<&str>(&[&"stream", &"seqpacket"]) } else { "dgram" };
    // Where the receiver is, and what $NOTIFY_SOCKET says.
    let (bound, variable): (Option<Vec<u8>>, Option<Vec<u8>>) = match rng.below(16) {
        0 => (None, None),
        1 => (None, Some(Vec::new())),
        2 => (None, Some(rng.pick::<[u8]>(&[b"foo", b"@", b"/", b"unix:", b"vsock:", b"vsock:x:1", b"tcp:1", b"./rel"]).to_vec())),
        3 => (None, Some(oracle.dir.join("missing").to_str().unwrap().as_bytes().to_vec())),
        4 => (None, Some([b"/".as_slice(), &vec![b'a'; 104 + rng.below(8)]].concat())),
        5 => (None, Some([b"@".as_slice(), &vec![b'a'; 104 + rng.below(8)]].concat())),
        6 => (Some(path.clone()), Some([b"unix:".as_slice(), &path].concat())),
        7 => (
            Some([b"\0".as_slice(), &abstract_name].concat()),
            Some([b"unix:@".as_slice(), &abstract_name].concat()),
        ),
        8..=11 => (Some([b"\0".as_slice(), &abstract_name].concat()), Some([b"@".as_slice(), &abstract_name].concat())),
        _ => (Some(path.clone()), Some(path.clone())),
    };
    if let Some(bound) = &bound {
        writeln!(script, "fd 10 receiver {socket_type} {}", hex(bound)).unwrap();
    }
    if let Some(variable) = &variable {
        writeln!(script, "setenv NOTIFY_SOCKET {}", hex(variable)).unwrap();
    }
    for slot in 3..6 {
        writeln!(script, "fd {slot} {}", rng.pick::<str>(&["null", "pipe", "zero"])).unwrap();
    }
    let barrier = bound.is_some() && socket_type == "dgram" && rng.chance(4);
    if barrier {
        writeln!(script, "barrier_peer 10").unwrap();
    }
    for _ in 0..1 + rng.below(4) {
        let unset = rng.below(2);
        let state = if rng.chance(10) { None } else { Some(rng.pick(STATES).to_vec()) };
        let state = if rng.chance(20) { Some(vec![b'x'; 1 + rng.below(70000)]) } else { state };
        let state = opt(state.as_deref());
        let pid = *rng.pick::<&str>(&[&"0", &"0", &"self", &"parent", &"1", &"-1"]);
        let fds =
            *rng.pick::<&str>(&[&"3", &"3,4", &"3,4,5", &"5,3", &"null:0", &"null:2", &"3,77", &"-1", &"many:253", &"many:254", &"3,3"]);
        let form = *rng.pick::<&str>(&[&"s", &"mix", &"null"]);
        // A barrier waits for the peer to close its end; without a peer it
        // waits for the timeout, so that is kept short.
        let timeout = if barrier { *rng.pick::<&str>(&[&"5000000", &"18446744073709551615"]) } else { *rng.pick::<&str>(&[&"0", &"20000"]) };
        match rng.below(if barrier { 9 } else { 8 }) {
            0 | 1 => writeln!(script, "{} {unset} {state}", call!(sd_notify)).unwrap(),
            2 => writeln!(script, "{} {pid} {unset} {state}", call!(sd_pid_notify)).unwrap(),
            3 => writeln!(script, "{} {pid} {unset} {state} {fds}", call!(sd_pid_notify_with_fds)).unwrap(),
            4 => writeln!(script, "{} {unset} {form} {state}", call!(sd_notifyf)).unwrap(),
            5 => writeln!(script, "{} {pid} {unset} {form} {state}", call!(sd_pid_notifyf)).unwrap(),
            6 => writeln!(script, "{} {pid} {unset} {fds} {form} {state}", call!(sd_pid_notifyf_with_fds)).unwrap(),
            _ if rng.chance(2) => writeln!(script, "{} {unset} {timeout}", call!(sd_notify_barrier)).unwrap(),
            _ => writeln!(script, "{} {pid} {unset} {timeout}", call!(sd_pid_notify_barrier)).unwrap(),
        }
    }
    if bound.is_some() && !barrier {
        writeln!(script, "drain 10").unwrap();
    }
}

fn gen_misc(rng: &mut Rng, script: &mut String) {
    for _ in 0..1 + rng.below(3) {
        match rng.below(3) {
            0 => writeln!(script, "{}", call!(sd_booted)).unwrap(),
            _ => {
                let slot = 3 + rng.below(3);
                let kind = *rng.pick::<&str>(&[&"pidfd", &"pidfd", &"null", &"pipe"]);
                writeln!(script, "fd {slot} {kind}").unwrap();
                let fd = if rng.chance(6) { rng.pick::<str>(&["-1", "99"]).to_owned() } else { slot.to_string() };
                writeln!(script, "{} {fd} {}", call!(sd_pidfd_get_inode_id), u8::from(!rng.chance(4))).unwrap();
            }
        }
    }
}

fn compare(name: &str, default_cases: usize, generate: impl Fn(&mut Rng, &Oracle, usize, &mut String)) {
    let Some(oracle) = Oracle::from_env(name, default_cases) else { return };
    let mut rng = Rng(oracle.seed ^ name.len() as u64);
    let scripts: Vec<String> = (0..oracle.cases)
        .map(|case| {
            let mut script = String::new();
            generate(&mut rng, &oracle, case, &mut script);
            script
        })
        .collect();
    let differences = oracle.compare_scripts(&scripts);
    oracle.report(name, scripts.len(), &differences);
}

#[test]
fn matches_upstream_on_listen() {
    compare("daemon-listen", 3000, |rng, _, _, script| gen_listen(rng, script));
}

#[test]
fn matches_upstream_on_watchdog() {
    compare("daemon-watchdog", 1000, |rng, _, _, script| gen_watchdog(rng, script));
}

#[test]
fn matches_upstream_on_descriptors() {
    compare("daemon-is", 3000, gen_is);
}

#[test]
fn matches_upstream_on_notify() {
    compare("daemon-notify", 2000, gen_notify);
}

#[test]
fn matches_upstream_on_booted_and_pidfd() {
    compare("daemon-misc", 200, |rng, _, _, script| gen_misc(rng, script));
}
