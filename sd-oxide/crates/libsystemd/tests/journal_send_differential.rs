// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of sd-journal's sending functions (`sd_journal_send`,
//! `journal_send`): the same generated calls go through upstream's
//! `libsystemd.so.0` and the Rust one, driven by
//! `tools/oracle/libsystemd-driver.c`, and any difference fails. What each
//! call sends is received on a socket the driver binds at the fixed journal
//! path inside a private mount namespace (so nothing of the host is touched
//! and no journald is needed); the bytes of each datagram, and the seals and
//! whole content of a descriptor passed when a message is too large for the
//! socket, are printed and compared.
//!
//! The namespace needs `CAP_SYS_ADMIN`; where it is unavailable the driver
//! reports the journal commands as unsupported and this test is skipped.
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

/// The names of the functions reached, as identifiers, so `tools/progress.py`
/// sees the test covers them.
macro_rules! call {
    ($name:ident) => {
        stringify!($name)
    };
}

/// Pieces a journal field is built from: keys, separators, values, and the
/// bytes that make the framing and the validation interesting.
const PARTS: &[&[u8]] = &[
    b"MESSAGE", b"PRIORITY", b"KEY", b"K2", b"SYSLOG_IDENTIFIER", b"SYSLOG_IDENTIFIE", b"A", b"",
    b"=", b"=", b"=", b"==", b"\n", b"\nx", b"x\n", b"value", b"v", b" ", b"  ", b"\t", b"trailing \t",
    b"\xff", b"\x01", b"\xc3\xa4", b"\x00", b"a=b\nc", b"=lead", b"no eq",
];

/// A field's bytes: a few parts joined, now and then a long run.
fn field(rng: &mut Rng) -> Vec<u8> {
    if rng.chance(30) {
        // A long value, to reach the framed 64-bit length and the memfd.
        let n = rng.below(40) * 4096;
        let mut v = b"MESSAGE=".to_vec();
        v.resize(8 + n, b'a');
        if rng.chance(2) {
            v.push(b'\n');
            v.push(b'z');
        }
        return v;
    }
    let mut v = Vec::new();
    for _ in 0..1 + rng.below(4) {
        v.extend_from_slice(rng.pick(PARTS));
    }
    v
}

/// One random sending command.
fn gen(rng: &mut Rng, s: &mut String) {
    match rng.below(10) {
        0 | 1 | 2 => {
            let _ = call!(sd_journal_sendv);
            let loc = rng.chance(4);
            write!(s, "journal_sendv{}", if loc { "_loc" } else { "" }).unwrap();
            if loc {
                let _ = call!(sd_journal_sendv_with_location);
                write!(s, " {} {} {}", loc_arg(rng), loc_arg(rng), loc_arg(rng)).unwrap();
            }
            for _ in 0..1 + rng.below(6) {
                write!(s, " {}", hex(&field(rng))).unwrap();
            }
            s.push('\n');
        }
        3 | 4 => {
            let loc = rng.chance(4);
            let _ = (call!(sd_journal_print), call!(sd_journal_printv));
            write!(s, "journal_print{} {}", if loc { "_loc" } else { "" }, prio(rng)).unwrap();
            if loc {
                let _ = (call!(sd_journal_print_with_location), call!(sd_journal_printv_with_location));
                write!(s, " {} {} {}", loc_arg(rng), loc_arg(rng), loc_arg(rng)).unwrap();
            }
            writeln!(s, " {}", opt(msg(rng).as_deref())).unwrap();
        }
        5 | 6 => {
            let loc = rng.chance(4);
            let _ = (call!(sd_journal_send), call!(sd_journal_send_with_location));
            write!(s, "journal_send{}", if loc { "_loc" } else { "" }).unwrap();
            if loc {
                write!(s, " {} {} {}", loc_arg(rng), loc_arg(rng), loc_arg(rng)).unwrap();
            }
            for _ in 0..rng.below(5) {
                write!(s, " {}", hex(&field(rng))).unwrap();
            }
            s.push('\n');
        }
        7 | 8 => {
            let loc = rng.chance(4);
            let _ = (call!(sd_journal_perror), call!(sd_journal_perror_with_location));
            write!(s, "journal_perror{}", if loc { "_loc" } else { "" }).unwrap();
            if loc {
                write!(s, " {} {} {}", loc_arg(rng), loc_arg(rng), loc_arg(rng)).unwrap();
            }
            writeln!(s, " {} {}", errno(rng), opt(msg(rng).as_deref())).unwrap();
        }
        _ => {
            let ns = rng.chance(3);
            let _ = (call!(sd_journal_stream_fd), call!(sd_journal_stream_fd_with_namespace));
            write!(s, "journal_stream{}", if ns { "_ns" } else { "" }).unwrap();
            if ns {
                write!(s, " {}", opt(namespace(rng).as_deref())).unwrap();
            }
            writeln!(s, " {} {} {}", opt(msg(rng).as_deref()), prio(rng), rng.below(2)).unwrap();
        }
    }
}

fn prio(rng: &mut Rng) -> &'static str {
    rng.pick(&["0", "1", "3", "6", "7", "8", "9", "-1"])
}

fn errno(rng: &mut Rng) -> &'static str {
    rng.pick(&["0", "1", "2", "13", "22", "95", "131", "4095", "-1"])
}

fn loc_arg(rng: &mut Rng) -> String {
    let v: &[u8] = rng.pick(&[
        &b"CODE_FILE=main.c"[..],
        &b"CODE_LINE=42"[..],
        &b"func_name"[..],
        &b"a=b"[..],
        &b""[..],
        &b"with\nnewline"[..],
    ]);
    // Never NULL: the real callers pass non-NULL file/line/func (the macros
    // in sd-journal.h), and upstream dereferences them without a check.
    hex(v)
}

fn msg(rng: &mut Rng) -> Option<Vec<u8>> {
    if rng.chance(6) {
        return None;
    }
    let v: &[u8] = rng.pick(&[
        &b"hello"[..],
        &b"with trailing  \t "[..],
        &b""[..],
        &b"  leading kept"[..],
        &b"line\nbreak"[..],
        &b"%s literal"[..],
        &b"\xc3\xa4"[..],
    ]);
    Some(v.to_vec())
}

fn namespace(rng: &mut Rng) -> Option<Vec<u8>> {
    let v: &[u8] = rng.pick(&[
        &b"foo"[..],
        &b"a-b_c.d"[..],
        &b"bad/slash"[..],
        &b"with space"[..],
        &b""[..],
        &b"."[..],
        &b"@inst"[..],
    ]);
    Some(v.to_vec())
}

#[test]
fn matches_upstream() {
    let Some(oracle) = Oracle::from_env("journal-send", 3000) else { return };
    let (_, ours) = oracle.run("journal_probe\n");
    if ours.contains("unsupported") {
        eprintln!("journal_send_differential: the mount namespace is unavailable here, skipping");
        return;
    }
    let mut rng = Rng(oracle.seed);
    let mut script = String::new();
    for _ in 0..oracle.cases {
        gen(&mut rng, &mut script);
    }
    let (cases, differences) = oracle.compare_commands(&script);
    oracle.report("journal-send", cases, &differences);
}

/// A message too large for the socket takes the memfd path: the descriptor
/// of a sealed memfd is passed instead. Here the content and the seals that
/// reach the socket are compared; the size is above the socket's buffer so
/// both libraries fall back the same way.
#[test]
fn memfd_fallback() {
    let Some(oracle) = Oracle::from_env("journal-send-memfd", 0) else { return };
    let (_, ours) = oracle.run("journal_probe\n");
    if ours.contains("unsupported") {
        eprintln!("journal_send_differential::memfd_fallback: namespace unavailable, skipping");
        return;
    }
    let big = 6 * 1024 * 1024;
    let mut script = String::new();
    // A plain value, a value with a newline (framed), and two fields.
    let plain = {
        let mut v = b"MESSAGE=".to_vec();
        v.resize(8 + big, b'a');
        v
    };
    let framed = {
        let mut v = b"MESSAGE=head\ntail".to_vec();
        v.resize(v.len() + big, b'b');
        v
    };
    writeln!(script, "journal_sendv {}", hex(&plain)).unwrap();
    writeln!(script, "journal_sendv {}", hex(&framed)).unwrap();
    writeln!(script, "journal_sendv {} {}", hex(b"SYSLOG_IDENTIFIER=x"), hex(&plain)).unwrap();
    let (cases, differences) = oracle.compare_commands(&script);
    oracle.report("journal-send memfd", cases, &differences);
}
