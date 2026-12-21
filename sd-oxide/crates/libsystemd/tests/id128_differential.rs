// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of sd-id128: the same generated calls go into
//! upstream's `libsystemd.so.0` and into the Rust one, through
//! `tools/oracle/libsystemd-driver.c`, and any difference fails.
//!
//! Environment: see `common/mod.rs` (`SD_ORACLE_LIBSYSTEMD`,
//! `SD_OXIDE_LIBSYSTEMD`, `SD_ORACLE_CASES`, `SD_ORACLE_SEED`,
//! `SD_ORACLE_SKIP=1`).
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, opt, Oracle, Rng};

/// The name of a library function, as the driver's command. Written as an
/// identifier so that `tools/progress.py` sees which functions this test
/// reaches.
macro_rules! call {
    ($name:ident) => {
        stringify!($name)
    };
}

fn plain(id: &[u8; 16], rng: &mut Rng) -> Vec<u8> {
    let upper = rng.chance(4);
    let mixed = rng.chance(6);
    let mut s = Vec::new();
    for b in id {
        for nibble in [b >> 4, b & 15] {
            let c = b"0123456789abcdef"[nibble as usize];
            s.push(if upper || (mixed && rng.chance(2)) { c.to_ascii_uppercase() } else { c });
        }
    }
    s
}

fn uuid(id: &[u8; 16], rng: &mut Rng) -> Vec<u8> {
    let mut s = plain(id, rng);
    for at in [8, 13, 18, 23] {
        s.insert(at, b'-');
    }
    s
}

/// A string for the parser: valid in one of the three forms, or nearly.
fn gen_string(rng: &mut Rng, id: &[u8; 16]) -> Option<Vec<u8>> {
    let mut s = match rng.below(12) {
        0 => return None,
        1 => Vec::new(),
        2..=4 => plain(id, rng),
        5..=7 => uuid(id, rng),
        8 => [b"urn:uuid:".as_slice(), &uuid(id, rng)].concat(),
        9 => [rng.pick::<[u8]>(&[b"urn:uuid:", b"URN:UUID:", b"urn:uuid", b"urn:", b"uuid:", b" "]), &plain(id, rng)[..]]
            .concat(),
        10 => {
            // dashes in other places
            let mut s = plain(id, rng);
            for _ in 0..rng.below(5) {
                let at = rng.below(s.len() + 1);
                s.insert(at, b'-');
            }
            s
        }
        _ => (0..rng.below(48)).map(|_| 1 + rng.below(255) as u8).collect(),
    };
    // One small change in a third of the strings.
    if rng.chance(3) && !s.is_empty() {
        let at = rng.below(s.len());
        match rng.below(6) {
            0 => {
                s.remove(at);
            }
            1 => s.insert(at, *rng.pick::<u8>(&[&b'0', &b'f', &b'g', &b'-', &b' ', &b'F', &b'x', &0xc3])),
            2 => s[at] = *rng.pick::<u8>(&[&b'g', &b'G', &b'-', &b'/', &b':', &b'@', &b'`', &b' ', &0x80, &b'a', &b'A']),
            3 => s.truncate(at),
            4 => s.push(*rng.pick::<u8>(&[&b'0', &b'\n', &b' ', &b'-'])),
            _ => s.extend_from_slice(&plain(id, rng)[..rng.below(8)]),
        }
    }
    Some(s)
}

fn gen_id(rng: &mut Rng) -> [u8; 16] {
    match rng.below(10) {
        0 => [0; 16],
        1 => [0xff; 16],
        _ => rng.bytes(),
    }
}

#[test]
fn matches_upstream_on_generated_calls() {
    let Some(oracle) = Oracle::from_env("id128", 20000) else { return };
    let mut rng = Rng(oracle.seed);
    let mut script = String::new();
    for _ in 0..oracle.cases {
        let id = gen_id(&mut rng);
        let buf = u8::from(!rng.chance(12));
        let line = match rng.below(10) {
            0 => format!("{} {} {buf}", call!(sd_id128_to_string), hex(&id)),
            1 => format!("{} {} {buf}", call!(sd_id128_to_uuid_string), hex(&id)),
            2..=5 => format!("{} {} {buf}", call!(sd_id128_from_string), opt(gen_string(&mut rng, &id).as_deref())),
            6 | 7 => {
                let other = if rng.chance(2) { id } else { gen_id(&mut rng) };
                format!("{} {} {}", call!(sd_id128_string_equal), opt(gen_string(&mut rng, &id).as_deref()), hex(&other))
            }
            _ => format!("{} {} {} {buf}", call!(sd_id128_get_app_specific), hex(&id), hex(&gen_id(&mut rng))),
        };
        script.push_str(&line);
        script.push('\n');
    }
    let (cases, differences) = oracle.compare_commands(&script);
    oracle.report("id128 calls", cases, &differences);
}

/// The functions that read the machine, the boot and the invocation ID keep
/// what they read for the rest of the process, so each case is a process.
#[test]
fn matches_upstream_on_generated_environments() {
    let Some(oracle) = Oracle::from_env("id128-env", 600) else { return };
    let mut rng = Rng(oracle.seed ^ 0x1d128);
    let mut scripts = Vec::new();
    for _ in 0..oracle.cases {
        let mut script = String::new();
        let id = gen_id(&mut rng);
        if !rng.chance(4) {
            // $INVOCATION_ID, as the service manager sets it, or not quite.
            let value = gen_string(&mut rng, &id).unwrap_or_default();
            if !value.contains(&0) {
                script.push_str(&format!("setenv INVOCATION_ID {}\n", hex(&value)));
            }
        }
        for _ in 0..1 + rng.below(6) {
            let app = hex(&gen_id(&mut rng));
            let ret = u8::from(!rng.chance(8));
            let line = match rng.below(8) {
                0 => format!("{} {ret}", call!(sd_id128_get_machine)),
                1 => format!("{} {ret}", call!(sd_id128_get_boot)),
                2 => format!("{} {ret}", call!(sd_id128_get_invocation)),
                3 => format!("{} {app} {ret}", call!(sd_id128_get_machine_app_specific)),
                4 => format!("{} {app} {ret}", call!(sd_id128_get_boot_app_specific)),
                5 => format!("{} {app} {ret}", call!(sd_id128_get_invocation_app_specific)),
                6 => format!("{} {ret}", call!(sd_id128_randomize)),
                _ => "unsetenv INVOCATION_ID".to_owned(),
            };
            script.push_str(&line);
            script.push('\n');
        }
        scripts.push(script);
    }
    let differences = oracle.compare_scripts(&scripts);
    oracle.report("id128 environments", scripts.len(), &differences);
}
