// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of `sd_journal_get_catalog_for_message_id()`: a
//! message-catalog database that v263's `journalctl --update-catalog`
//! compiles from generated sources is looked up, id by id, in upstream's
//! `libsystemd.so.0` and in the Rust one through
//! `tools/oracle/libsystemd-driver.c`; any difference fails.
//!
//! The database lives at the fixed `CATALOG_DATABASE` path, so the driver
//! writes it there inside a private mount namespace (the `catalog_db`
//! command) before the lookups.
//!
//! Only the `C`/`POSIX` locales are installed here, so the lookups land on
//! the untranslated path; both libraries call the same
//! `setlocale(LC_MESSAGES, NULL)`, so they agree whatever the locale is,
//! and the translated and base-language branches are covered by the unit
//! tests in `crates/libsystemd/src/catalog.rs`.
//!
//! Environment: see `common/mod.rs` (`SD_ORACLE_LIBSYSTEMD` — whose
//! directory must also hold `journalctl` —, `SD_OXIDE_LIBSYSTEMD`,
//! `SD_ORACLE_CASES`, `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`).
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, Oracle, Rng};
use std::collections::HashSet;
use std::path::PathBuf;

/// The driver command is the library function's name, written as an
/// identifier so `tools/progress.py` sees the test reaches it.
macro_rules! call {
    ($name:ident) => {
        stringify!($name)
    };
}

/// An id as the driver wants it: `x` and the sixteen bytes in hex.
fn id_arg(id: &[u8; 16]) -> String {
    hex(id)
}

/// The 32 lowercase hex digits of an id, for a `.catalog` marker line.
fn id_hex(id: &[u8; 16]) -> String {
    let mut s = String::new();
    for b in id {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// A generated catalog entry: its id, its language (empty for the
/// untranslated entry), and the body text that is stored for it.
struct Entry {
    id: [u8; 16],
    language: &'static str,
    body: Vec<u8>,
}

fn body(rng: &mut Rng, tag: usize) -> Vec<u8> {
    let lines = 1 + rng.below(4);
    let mut s = format!("Subject: catalog entry {tag}\nDefined-By: sd-oxide test\n\n");
    for i in 0..lines {
        // Vary the length so string offsets in the store differ.
        let n = rng.below(40);
        s.push_str(&format!("line {i}: "));
        for _ in 0..n {
            s.push((b'a' + (rng.below(26) as u8)) as char);
        }
        s.push('\n');
    }
    s.into_bytes()
}

/// Build the generated entries: most untranslated, some with a `de`
/// sibling under the same id, and some that exist only under `de` (a
/// lookup in the `C` locale must miss those, in both libraries).
fn entries(rng: &mut Rng, n: usize) -> Vec<Entry> {
    let mut seen = HashSet::new();
    let mut fresh = |rng: &mut Rng| loop {
        let id = rng.bytes::<16>();
        if seen.insert(id) {
            return id;
        }
    };
    let mut out = Vec::new();
    for tag in 0..n {
        let id = fresh(rng);
        match rng.below(10) {
            0..=6 => out.push(Entry { id, language: "", body: body(rng, tag) }),
            7 | 8 => {
                out.push(Entry { id, language: "", body: body(rng, tag) });
                out.push(Entry { id, language: "de", body: body(rng, tag) });
            }
            _ => out.push(Entry { id, language: "de", body: body(rng, tag) }),
        }
    }
    out
}

fn write_catalog(path: &std::path::Path, entries: &[Entry]) {
    let mut text = String::new();
    for e in entries {
        if e.language.is_empty() {
            text.push_str(&format!("-- {}\n", id_hex(&e.id)));
        } else {
            text.push_str(&format!("-- {} {}\n", id_hex(&e.id), e.language));
        }
        text.push_str(std::str::from_utf8(&e.body).unwrap());
        text.push('\n');
    }
    std::fs::write(path, text).unwrap();
}

#[test]
fn matches_upstream() {
    let Some(oracle) = Oracle::from_env("catalog", 2000) else {
        return;
    };
    // journalctl, the catalog compiler, sits next to the oracle library.
    let oracle_dir = PathBuf::from(std::env::var_os("SD_ORACLE_LIBSYSTEMD").unwrap());
    let journalctl = oracle_dir.join("journalctl");
    if !journalctl.exists() {
        eprintln!("no journalctl at {}, not testing the catalog", journalctl.display());
        return;
    }

    let mut rng = Rng(oracle.seed ^ 0x0ca7_a106);
    let n = oracle.cases.clamp(16, 400);
    let entries = entries(&mut rng, n);

    // Compile the entries into a database with v263's journalctl.
    let root = oracle.dir.join("root");
    let catalog_dir = root.join("usr/lib/systemd/catalog");
    std::fs::create_dir_all(&catalog_dir).unwrap();
    write_catalog(&catalog_dir.join("00-sdo.catalog"), &entries);
    let out = std::process::Command::new(&journalctl)
        .arg("--update-catalog")
        .arg(format!("--root={}", root.display()))
        .output()
        .expect("run journalctl --update-catalog");
    assert!(
        out.status.success(),
        "journalctl --update-catalog failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let db = std::fs::read(root.join("var/lib/systemd/catalog/database")).expect("read compiled database");

    // The script: install the database, then look every id up, plus
    // misses, a NULL return pointer, and the two extreme ids.
    let mut script = format!("catalog_db {}\n", hex(&db));
    let known: Vec<[u8; 16]> = {
        let mut v = Vec::new();
        let mut seen = HashSet::new();
        for e in &entries {
            if seen.insert(e.id) {
                v.push(e.id);
            }
        }
        v
    };
    let get = call!(sd_journal_get_catalog_for_message_id);
    for id in &known {
        script.push_str(&format!("{get} {} 1\n", id_arg(id)));
    }
    // Misses: random ids that are almost certainly not in the database.
    for _ in 0..known.len() {
        let miss = rng.bytes::<16>();
        script.push_str(&format!("{get} {} 1\n", id_arg(&miss)));
    }
    // The NULL return pointer: -EINVAL in both.
    script.push_str(&format!("{get} {} 0\n", id_arg(&known[0])));
    // The extremes, which stress the binary search's ends.
    script.push_str(&format!("{get} {} 1\n", id_arg(&[0x00; 16])));
    script.push_str(&format!("{get} {} 1\n", id_arg(&[0xff; 16])));

    let (cases, differences) = oracle.compare_commands(&script);
    oracle.report("catalog", cases, &differences);
}
