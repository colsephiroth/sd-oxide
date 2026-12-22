// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of sd-journal's sending functions (`sd_journal_send`
//! and `journal_send`): the same calls go through upstream's
//! `libsystemd.so.0` and the Rust one, driven by
//! `tools/oracle/libsystemd-driver.c`, and any difference fails. Compared
//! are the result, `errno` after the call, the bytes of every datagram that
//! arrives, and the name, seals and whole content of a memfd that is passed
//! in the place of one. For all but `sd_journal_send()` the number of calls
//! of `malloc()` is compared too: upstream makes none.
//!
//! The functions send to a fixed path. The driver defines `sendmsg()`,
//! `connect()` and a few others in front of the C library's, and leads that
//! path to a socket in a directory of the test. So this needs no journald
//! and no privilege, and errors of the kernel can be made up.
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
use std::os::unix::ffi::OsStrExt;

/// Name of a function the driver calls, checked nowhere but readable by
/// `tools/progress.py`, which works out from these names what the test
/// reaches.
macro_rules! call {
    ($name:ident) => {
        stringify!($name)
    };
}

/// The functions behind the driver's commands.
const CALLED: [&str; 12] = [
    call!(sd_journal_sendv),
    call!(sd_journal_sendv_with_location),
    call!(sd_journal_print),
    call!(sd_journal_printv),
    call!(sd_journal_print_with_location),
    call!(sd_journal_printv_with_location),
    call!(sd_journal_send),
    call!(sd_journal_send_with_location),
    call!(sd_journal_perror),
    call!(sd_journal_perror_with_location),
    call!(sd_journal_stream_fd),
    call!(sd_journal_stream_fd_with_namespace),
];

const EAGAIN: i32 = 11;
const EMSGSIZE: i32 = 90;
const ENOBUFS: i32 = 105;

/// What a field is built from: names, separators, values, and the bytes
/// that matter for the framing and the validation.
const PARTS: &[&[u8]] = &[
    b"MESSAGE", b"PRIORITY", b"KEY", b"K2", b"SYSLOG_IDENTIFIER", b"SYSLOG_IDENTIFIE", b"A", b"", b"=", b"=", b"=", b"==",
    b"\n", b"\nx", b"x\n", b"value", b"v", b" ", b"  ", b"\t", b"trailing \t", b"\xff", b"\x01", b"\xc3\xa4", b"\x00",
    b"a=b\nc", b"=lead", b"no eq",
];

/// A field that upstream takes, as an argument of the driver.
fn good_field(rng: &mut Rng) -> String {
    let name = rng.pick(&[&b"MESSAGE"[..], b"KEY", b"A", b"SYSLOG_IDENTIFIER", b"SYSLOG_IDENTIFIERS", b"SYSLOG_IDENTIFIE", b"\xff\x01 "]);
    let mut s = hex(&[name, b"="].concat());
    for _ in 0..rng.below(4) {
        if rng.chance(8) {
            // Lengths around 256 and 65536: more than one byte of the size.
            let n = rng.pick(&[&[250usize, 12][..], &[65530, 12], &[1000, 5000]]);
            write!(s, "+r{}x{}", n[0] + rng.below(n[1]), rng.pick(&["61", "00", "0a", "3d"])).unwrap();
        } else {
            write!(s, "+{}", hex(rng.pick(PARTS))).unwrap();
        }
    }
    s
}

fn field(rng: &mut Rng) -> String {
    if !rng.chance(8) {
        return good_field(rng);
    }
    if rng.chance(8) {
        return "-".to_owned();
    }
    let mut v = Vec::new();
    for _ in 0..rng.below(4) {
        v.extend_from_slice(rng.pick(PARTS));
    }
    hex(&v)
}

/// No location, or a file, a line and a function, and the `--` after it.
/// The function is never NULL, which the macros in `sd-journal.h` cannot
/// pass.
fn location(rng: &mut Rng) -> String {
    if rng.chance(2) {
        return "--".to_owned();
    }
    let file: &[&[u8]] = &[b"CODE_FILE=main.c", b"CODE_FILE=main.c", b"CODE_FILE=", b"CODE_FILE=a\nb", b"main.c", b""];
    let line: &[&[u8]] = &[b"CODE_LINE=42", b"CODE_LINE=42", b"CODE_LINE=4\n2", b"42"];
    let null = |rng: &mut Rng, s: String| if rng.chance(20) { "-".to_owned() } else { s };
    let (f, l) = (hex(rng.pick(file)), hex(rng.pick(line)));
    let (f, l) = (null(rng, f), null(rng, l));
    let func = match rng.below(12) {
        0 => "x".to_owned(),
        1 => hex(b"a\nb"),
        2 => hex(b"a=b"),
        // The lengths at which the Rust takes another buffer.
        3 if rng.chance(4) => format!("r{}x66", rng.pick(&[&117usize, &118, &119, &502, &503, &2039, &8183, &33000, &262_134])),
        _ => hex(b"some_function"),
    };
    format!("{f} {l} {func} --")
}

fn text(rng: &mut Rng) -> String {
    match rng.below(14) {
        // Around LINE_MAX, where the message moves out of the first buffer.
        0 => format!("r{}x61+x{}", 2030 + rng.below(30), rng.pick(&["", "20", "0a", "62"])),
        1 => format!("x61+r{}x20", rng.below(5000)),
        2 => format!("r{}x0a+x62", rng.below(5000)),
        _ => hex(rng.pick(&[
            &b"hello"[..], b"with trailing  \t ", b"", b"  leading kept", b"line\nbreak", b"%s %n literal", b"\xc3\xa4", b" ", b"\n\n",
            b"\xff", b"KEY=value", b"KEY=a\nb", b"=x",
        ])),
    }
}

/// `errno` before the call.
fn errno(rng: &mut Rng) -> &'static str {
    rng.pick(&["0", "1", "2", "13", "22", "95", "131", "134", "4095", "2147483647", "-1", "-2147483648"])
}

fn prio(rng: &mut Rng) -> &'static str {
    rng.pick(&["0", "1", "2", "3", "4", "5", "6", "7", "7", "8", "9", "-1", "2147483647", "-2147483648"])
}

/// A format of the driver's list, with a number and a string for it.
fn form(rng: &mut Rng) -> String {
    if rng.chance(30) {
        return "-".to_owned();
    }
    let d = rng.pick(&["0", "1", "-1", "42", "300", "-70000", "2147483647", "-2147483648"]);
    format!("{} {d} {}", rng.below(15), text(rng))
}

/// One random call.
fn gen(rng: &mut Rng, s: &mut String) {
    if rng.chance(12) {
        // Of the message, then of the memfd.
        let e = |rng: &mut Rng| *rng.pick(&[&0, &1, &2, &4, &EAGAIN, &EMSGSIZE, &EMSGSIZE, &ENOBUFS, &104, &111]);
        writeln!(s, "journal_fail {} {}", e(rng), e(rng)).unwrap();
    }
    let nomem = rng.chance(20);
    if nomem {
        writeln!(s, "journal_nomem 1").unwrap();
    }
    match rng.below(12) {
        0..=3 => {
            let n = if rng.chance(6) { 5 + rng.below(35) } else { rng.below(6) };
            write!(s, "journal_sendv {}", location(rng)).unwrap();
            // With many fields one that is refused would leave nothing to see.
            let good = n > 6 && !rng.chance(4);
            for _ in 0..n {
                write!(s, " {}", if good { good_field(rng) } else { field(rng) }).unwrap();
            }
            s.push('\n');
        },
        4 | 5 => writeln!(s, "journal_print {} {} {} {}", prio(rng), errno(rng), location(rng), form(rng)).unwrap(),
        6 | 7 => {
            // Most texts are no fields; those that are given are.
            writeln!(s, "journal_send {} {} {}", errno(rng), location(rng), form(rng)).unwrap();
        },
        8 | 9 => {
            let message = if rng.chance(6) { "-".to_owned() } else { text(rng) };
            writeln!(s, "journal_perror {} {} {message}", errno(rng), location(rng)).unwrap();
        },
        10 => {
            let id = if rng.chance(6) { "-".to_owned() } else { text(rng) };
            if rng.chance(3) {
                writeln!(s, "journal_stream {id} {} {}", prio(rng), rng.below(3)).unwrap();
            } else {
                writeln!(s, "journal_stream_ns {} {id} {} {}", namespace(rng), prio(rng), rng.below(3)).unwrap();
            }
        },
        _ => {
            let name: &[&[u8]] = &[b"driver", b"driver", b"", b"with space", b"quo'te", b"back\\slash", b"glob*", b"\xff", b"\xc3\xa4", b"a\nb", b"a=b", b"\x7f", b"(sd-pam)"];
            writeln!(s, "progname {}", hex(rng.pick(name))).unwrap();
        },
    }
    if nomem {
        writeln!(s, "journal_nomem 0").unwrap();
    }
}

fn namespace(rng: &mut Rng) -> String {
    match rng.below(10) {
        0 => "-".to_owned(),
        // Around sun_path, and around the longest name allowed.
        1 => format!("r{}x61", 70 + rng.below(20)),
        2 => format!("r{}x61", 218 + rng.below(8)),
        3 => format!("r{}x61", 250 + rng.below(10)),
        _ => hex(rng.pick(&[
            &b"foo"[..], b"foo", b"a-b_c.d", b"bad/slash", b"with space", b"", b".", b"..", b"@inst", b"a:b", b"a\\x20b", b"\xc3\xa4", b"a\nb", b"*",
        ])),
    }
}

/// A script starts by telling the driver where the socket is.
fn script(oracle: &Oracle) -> String {
    format!("journal_dir {}\n", opt(Some(oracle.dir.as_os_str().as_bytes())))
}

fn compare(oracle: &Oracle, what: &str, script: &str) {
    let (cases, differences) = oracle.compare_commands(script);
    oracle.report(what, cases, &differences);
}

#[test]
fn generated_calls() {
    let Some(oracle) = Oracle::from_env("journal", 20000) else { return };
    eprintln!("calling {}", CALLED.join(", "));
    let mut rng = Rng(oracle.seed);
    let mut s = script(&oracle);
    for _ in 0..oracle.cases {
        gen(&mut rng, &mut s);
    }
    compare(&oracle, "journal-send", &s);
}

/// Every length and number at which something changes, each with what the
/// kernel can answer.
#[test]
fn limits_and_failures() {
    let Some(oracle) = Oracle::from_env("journal-limits", 0) else { return };
    let mut s = script(&oracle);

    // The first message opens the socket; the next ones need no new one,
    // even when the process can open nothing any more. A memfd they need.
    writeln!(s, "journal_nofile 1\njournal_sendv -- x413d62\njournal_nofile 0").unwrap();
    writeln!(s, "journal_sendv -- x413d62\njournal_nofile 1\njournal_sendv -- x413d62").unwrap();
    writeln!(s, "journal_fail {EMSGSIZE}\njournal_sendv -- x413d62\njournal_sendv_many 511 x413d62 1").unwrap();
    writeln!(s, "journal_stream x61 3 0\njournal_nofile 0").unwrap();

    // The number of pieces the kernel takes is 1024: fields of two and of
    // five, with the program's name and without it; and the numbers of
    // fields at which the Rust takes other arrays.
    for (field, around) in [("x413d62", 512usize), ("x413d0a", 204)] {
        for n in around - 5..around + 6 {
            writeln!(s, "journal_sendv_many {n} {field} 1").unwrap();
        }
    }
    for n in 502..516 {
        writeln!(s, "journal_sendv_many {n} {} 1", hex(b"SYSLOG_IDENTIFIER=x")).unwrap();
    }
    for n in [1, 2, 3, 5, 6, 8, 9, 13, 14, 16, 17, 30, 33, 61, 62, 64, 65, 126, 129, 253, 254, 256, 257, 1024, 1025, 3000] {
        writeln!(s, "journal_sendv_many {n} x413d62 2\njournal_sendv_many {n} x413d0a 1\njournal_sendv_many {n} x6262 1").unwrap();
    }
    for n in [0, 1, -1, i32::MIN, i32::MAX] {
        writeln!(s, "journal_sendv_null {n}").unwrap();
    }
    writeln!(s, "journal_sendv_many 0 x413d62 1").unwrap();

    // Too large for a datagram, whatever the socket's buffer is: a memfd.
    let large = 17 * 1024 * 1024;
    writeln!(s, "journal_sendv -- x413d+r{large}x62").unwrap();
    writeln!(s, "journal_sendv x46494c453d66 x4c494e453d31 x66 -- x413d62 x423d+r{large}x620a x433d64").unwrap();
    writeln!(s, "journal_send 5 -- 0 1 x413d+r{large}x62").unwrap();

    // Each answer to the message, and to the memfd in its place.
    for e in 1..134 {
        writeln!(s, "journal_fail {e}\njournal_sendv -- x413d62 x433d640a65").unwrap();
        writeln!(s, "journal_fail {EMSGSIZE} {e}\njournal_print 3 {e} -- 0 1 x6869").unwrap();
        writeln!(s, "journal_perror {e} -- x6869").unwrap();
    }
    // A stream takes the header in parts.
    for n in [1, 2, 3, 4, 8, 14] {
        writeln!(s, "journal_short {n}\njournal_stream x616263 4 1\njournal_short {n}\njournal_stream x 4 1").unwrap();
    }

    // Without memory: sd_journal_send() needs some, the others do not.
    writeln!(s, "journal_nomem 1").unwrap();
    for location in ["--", "x46494c453d66 x4c494e453d31 x66 --", "x46494c453d66 x4c494e453d31 r9000x66 --"] {
        writeln!(s, "journal_sendv {location} x413d62\njournal_print 3 12 {location} 0 1 x61\njournal_print 3 12 {location} 2 1 x61").unwrap();
        writeln!(s, "journal_print 3 12 {location} 0 1 r100000x61\njournal_perror 12 {location} x6869\njournal_perror 99999 {location} -").unwrap();
        writeln!(s, "journal_send 12 {location} 0 1 x413d61\njournal_send 12 {location} -").unwrap();
    }
    for n in [100, 512, 2048, 8192, 32768, 131072, 500000] {
        writeln!(s, "journal_perror 12 -- r{n}x61").unwrap();
    }
    writeln!(s, "journal_stream r9000x61 3 0\njournal_stream_ns r222x61 x61 3 0\njournal_nomem 0").unwrap();

    // The longest formatted message.
    for n in [2038, 2039, 2040, 2047, 2048, 2049, 1048566, 1048567, 1048568, 1048569, 2000000] {
        for location in ["--", "x46494c453d66 x4c494e453d31 x66 --"] {
            writeln!(s, "journal_print 6 3 {location} 0 1 r{n}x61").unwrap();
            writeln!(s, "journal_print 6 3 {location} 0 1 r{n}x20").unwrap();
        }
    }

    // Nobody is there.
    writeln!(s, "journal_away 1").unwrap();
    writeln!(s, "journal_sendv -- x413d62\njournal_sendv -- x413d+r{large}x62\njournal_sendv_many 511 x413d62 1").unwrap();
    writeln!(s, "journal_print 3 7 -- 0 1 x61\njournal_perror 9 -- x61\njournal_stream x61 3 0\njournal_stream_ns r222x61 x61 3 0").unwrap();
    writeln!(s, "journal_away 0").unwrap();

    compare(&oracle, "journal-send limits", &s);
}

/// Every single byte in a namespace's name, in the program's, in a field's
/// name and in its value.
#[test]
fn every_byte() {
    let Some(oracle) = Oracle::from_env("journal-bytes", 0) else { return };
    let mut s = script(&oracle);
    for b in 1..=255u8 {
        writeln!(s, "journal_stream_ns x61{b:02x}62 x{b:02x} 3 0").unwrap();
        writeln!(s, "progname x61{b:02x}62\njournal_sendv -- x41{b:02x}423d43 x413d42{b:02x}43").unwrap();
        writeln!(s, "journal_print 3 0 -- 0 1 x61{b:02x}").unwrap();
    }
    compare(&oracle, "journal-send bytes", &s);
}

/// `$LOG_NAMESPACE` against each namespace asked for.
#[test]
fn log_namespace() {
    let Some(oracle) = Oracle::from_env("journal-namespace", 0) else { return };
    let mut s = script(&oracle);
    for env in ["-", "x", "x666f6f", "x666f", "x2f"] {
        match env {
            "-" => writeln!(s, "unsetenv LOG_NAMESPACE").unwrap(),
            _ => writeln!(s, "setenv LOG_NAMESPACE {env}").unwrap(),
        }
        writeln!(s, "journal_stream x61 3 0").unwrap();
        for name in ["-", "x", "x666f6f", "x666f", "x2f"] {
            for prio in [3, 8] {
                writeln!(s, "journal_stream_ns {name} x61 {prio} 1").unwrap();
            }
        }
    }
    compare(&oracle, "journal-send namespaces", &s);
}
