// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the sd-bus functions that look at a string or a
//! type code: signatures, the names of D-Bus and the type predicates.
//! Generated and mutated strings go into systemd v263's functions through
//! `tools/oracle/bus-oracle.c` and into the Rust, here in the test, and
//! every difference fails. The exported `sd_bus_*_is_valid()` are called
//! through their entry points.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory with
//! tests; without it the test is skipped), `SD_ORACLE_CASES`,
//! `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, BusOracle, Rng};
use sd_libsystemd::cabi::OptStr;
use sd_libsystemd::sd_bus::{
    sd_bus_interface_name_is_valid, sd_bus_member_name_is_valid, sd_bus_object_path_is_valid, sd_bus_service_name_is_valid,
};
use sd_verified::{bus_names, bus_signature};
use std::ffi::CString;

const BASIC: &[u8] = b"ybnqiuxtdsogh";
const ALPHABET: &[u8] = b"ybnqiuxtdsoghavvaa(){}(){}re*?@&^m \x01\xff";

fn gen_single(rng: &mut Rng, depth: usize, allow_dict: bool, out: &mut Vec<u8>) {
    let kind = if depth == 0 { 0 } else { rng.below(10) };
    match kind {
        0..=4 => out.push(if rng.chance(8) { b'v' } else { BASIC[rng.below(BASIC.len())] }),
        5 | 6 => {
            out.push(b'a');
            gen_single(rng, depth - 1, true, out);
        }
        7 | 8 => {
            out.push(b'(');
            for _ in 0..1 + rng.below(4) {
                gen_single(rng, depth - 1, false, out);
            }
            out.push(b')');
        }
        _ => {
            if allow_dict {
                out.push(b'{');
                out.push(BASIC[rng.below(BASIC.len())]);
                gen_single(rng, depth - 1, false, out);
                out.push(b'}');
            } else {
                out.push(b'i');
            }
        }
    }
}

fn gen_signature(rng: &mut Rng) -> Vec<u8> {
    let mut s = Vec::new();
    match rng.below(20) {
        // nesting around the limits
        0 => {
            let n = 29 + rng.below(6);
            let open = *rng.pick::<u8>(&[&b'a', &b'(', &b'(']);
            s.resize(n, open);
            if rng.chance(2) {
                let m = 29 + rng.below(6);
                s.resize(n + m, if open == b'a' { b'(' } else { b'a' });
            }
            s.push(BASIC[rng.below(BASIC.len())]);
            for i in (0..s.len() - 1).rev() {
                if s[i] == b'(' {
                    s.push(b')');
                }
            }
        }
        // length around the limit
        1 => {
            for _ in 0..250 + rng.below(9) {
                s.push(BASIC[rng.below(BASIC.len())]);
            }
        }
        2 => {
            // dict entries in and out of arrays
            if rng.chance(2) {
                s.push(b'a');
            }
            s.push(b'{');
            for _ in 0..rng.below(4) {
                let allow = rng.chance(3);
                gen_single(rng, 2, allow, &mut s);
            }
            s.push(b'}');
        }
        _ => {
            for _ in 0..rng.below(6) {
                let (depth, allow) = (1 + rng.below(5), rng.chance(3));
                gen_single(rng, depth, allow, &mut s);
            }
        }
    }
    // mutations
    for _ in 0..[0, 0, 0, 1, 1, 2, 3][rng.below(7)] {
        let c = ALPHABET[rng.below(ALPHABET.len())];
        match rng.below(4) {
            0 if !s.is_empty() => {
                let at = rng.below(s.len());
                s.remove(at);
            }
            1 if !s.is_empty() => {
                let at = rng.below(s.len());
                s[at] = c;
            }
            2 if s.len() >= 2 => {
                let (a, b) = (rng.below(s.len()), rng.below(s.len()));
                s.swap(a, b);
            }
            _ => {
                let at = rng.below(s.len() + 1);
                s.insert(at, c);
            }
        }
    }
    s
}

fn sig_line(s: Option<&[u8]>, planted: usize) -> String {
    let Some(s) = s else {
        return "sig single=0,0 pair=0 valid=0,0 len=-22:4242".to_owned();
    };
    let b = u8::from;
    let mut valid = [bus_signature::is_valid(s, false), bus_signature::is_valid(s, true)];
    match planted {
        // a dict entry only as the element of an array, as the D-Bus
        // specification has it
        1 if s.first() == Some(&b'{') => valid[1] = false,
        // the length limit off by one
        2 if s.len() == 255 => valid = [false, false],
        // the nesting limit off by one
        3 if s.windows(32).any(|w| w == [b'('; 32]) => valid = [false, false],
        _ => {}
    }
    let len = match bus_signature::element_length(s) {
        Some(l) => format!("0:{l}"),
        None => "-22:4242".to_owned(),
    };
    format!(
        "sig single={},{} pair={} valid={},{} len={len}",
        b(bus_signature::is_single(s, false)),
        b(bus_signature::is_single(s, true)),
        b(bus_signature::is_pair(s)),
        b(valid[0]),
        b(valid[1]),
    )
}

const NAME_PARTS: &[&[u8]] = &[
    b"a", b"b1", b"_", b"Foo", b"1", b"9z", b"-", b"org", b"freedesktop", b"DBus", b"x-y", b"\xc3\xa4", b" ", b"A_b_9", b"0",
    b"zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
];
const SEPARATORS: &[&[u8]] = &[b".", b".", b".", b"/", b"/", b"/", b"..", b"//", b":", b"", b"./"];

fn gen_name(rng: &mut Rng) -> Vec<u8> {
    let mut s = Vec::new();
    match rng.below(24) {
        // lengths around 255
        0 => {
            s.extend_from_slice(rng.pick::<[u8]>(&[b"a.", b":1.", b"", b"/"]));
            let n = 250 + rng.below(9);
            while s.len() < n {
                s.push(*rng.pick::<u8>(&[&b'a', &b'Z', &b'_', &b'7']));
            }
        }
        // paths around 65536 bytes
        1 => {
            let n = 65533 + rng.below(6);
            while s.len() < n {
                s.push(if s.len() % 100 == 0 { b'/' } else { b'p' });
            }
        }
        _ => {
            let sep = rng.pick::<[u8]>(SEPARATORS);
            if rng.chance(3) {
                s.extend_from_slice(rng.pick::<[u8]>(&[b":", b"/", b".", b"/"]));
            }
            for i in 0..rng.below(6) {
                if i > 0 {
                    s.extend_from_slice(if rng.chance(6) { rng.pick::<[u8]>(SEPARATORS) } else { sep });
                }
                s.extend_from_slice(rng.pick::<[u8]>(NAME_PARTS));
            }
            if rng.chance(8) {
                s.extend_from_slice(sep);
            }
        }
    }
    s
}

fn name_line(s: Option<&[u8]>, planted: usize) -> String {
    let Some(s) = s else {
        // The internal functions take NULL as invalid; the exported ones
        // refuse it.
        let n = OptStr::from_cstr(None);
        return format!(
            "name path=0 iface=0 service=0 member=0 pub={},{},{},{}",
            sd_bus_object_path_is_valid(n),
            sd_bus_interface_name_is_valid(OptStr::from_cstr(None)),
            sd_bus_service_name_is_valid(OptStr::from_cstr(None)),
            sd_bus_member_name_is_valid(OptStr::from_cstr(None)),
        );
    };
    let c = CString::new(s).unwrap();
    let arg = || OptStr::from_cstr(Some(&c));
    let b = u8::from;
    let mut member = bus_names::member_name_is_valid(s);
    let mut path = bus_names::object_path_is_valid(s);
    match planted {
        // "may not begin with a digit", as the D-Bus specification has it
        4 if s.first().is_some_and(u8::is_ascii_digit) => member = false,
        // "The path may be of any length"
        5 if s.len() > 65536 && s.len() < 65540 => path = true,
        _ => {}
    }
    format!(
        "name path={} iface={} service={} member={} pub={},{},{},{}",
        b(path),
        b(bus_names::interface_name_is_valid(s)),
        b(bus_names::service_name_is_valid(s)),
        b(member),
        sd_bus_object_path_is_valid(arg()),
        sd_bus_interface_name_is_valid(arg()),
        sd_bus_service_name_is_valid(arg()),
        sd_bus_member_name_is_valid(arg()),
    )
}

fn type_line(c: u8) -> String {
    let b = i32::from;
    let n = |o: Option<usize>| o.map_or(-22, |v| v as i32);
    format!(
        "type {} {} {} {} {} {}",
        b(bus_signature::is_valid_type(c)),
        b(bus_signature::is_basic(c)),
        b(bus_signature::is_trivial(c)),
        b(bus_signature::is_container(c)),
        n(bus_signature::alignment(c)),
        n(bus_signature::size(c)),
    )
}

/// The commands and our answers; `planted` is a bug to put into ours.
fn cases(oracle: &BusOracle, planted: usize) -> (Vec<String>, Vec<String>, Vec<String>, Vec<String>) {
    let mut rng = Rng(oracle.seed ^ 0xb05_516);
    let (mut sig_commands, mut sig_ours) = (vec!["sig -".to_owned()], vec![sig_line(None, planted)]);
    for _ in 0..oracle.cases {
        let s = gen_signature(&mut rng);
        if s.contains(&0) {
            continue;
        }
        sig_commands.push(format!("sig {}", hex(&s)));
        sig_ours.push(sig_line(Some(&s), planted));
    }
    let (mut name_commands, mut name_ours) = (vec!["name -".to_owned()], vec![name_line(None, planted)]);
    for _ in 0..oracle.cases {
        let s = gen_name(&mut rng);
        name_commands.push(format!("name {}", hex(&s)));
        name_ours.push(name_line(Some(&s), planted));
    }
    (sig_commands, sig_ours, name_commands, name_ours)
}

#[test]
fn matches_upstream_on_generated_signatures_names_and_types() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let (sig_commands, sig_ours, name_commands, name_ours) = cases(&oracle, 0);
    let valid = sig_ours.iter().filter(|l| l.contains("valid=0,1") || l.contains("valid=1,1")).count();
    eprintln!("signatures: {valid} of {} valid", sig_ours.len());
    assert!(valid > sig_ours.len() / 5 && valid < sig_ours.len() * 4 / 5);
    oracle.compare("bus signatures", &sig_commands, &sig_ours);
    let valid = name_ours.iter().filter(|l| l.contains("=1")).count();
    eprintln!("names: {valid} of {} valid as some kind of name", name_ours.len());
    assert!(valid > name_ours.len() / 5 && valid < name_ours.len() * 4 / 5);
    oracle.compare("bus names", &name_commands, &name_ours);
    let commands: Vec<String> = (0..=255u8).map(|c| format!("type {c}")).collect();
    let ours: Vec<String> = (0..=255u8).map(type_line).collect();
    oracle.compare("bus types", &commands, &ours);
}

/// The test of the test: each of these bugs, some of them rules of the
/// D-Bus specification that v263 does not follow, is noticed.
#[test]
fn notices_planted_bugs() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut found = Vec::new();
    for planted in 1..=5 {
        let (sig_commands, sig_ours, name_commands, name_ours) = cases(&oracle, planted);
        let n = oracle.count_differences(&sig_commands, &sig_ours) + oracle.count_differences(&name_commands, &name_ours);
        found.push(n);
    }
    eprintln!("planted bugs: differences per bug: {found:?}");
    assert!(found.iter().all(|n| *n > 0), "a planted bug went unnoticed: {found:?}");
}
