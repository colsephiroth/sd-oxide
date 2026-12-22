// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the JSON text layer (`sd_verified::json`):
//! generated and mutated texts go into systemd v263's `sd_json_parse()`
//! through `tools/oracle/json-oracle.c`, and what it parsed back out
//! through `sd_json_variant_format()` with seven sets of flags; the Rust
//! does the same here in the test, and every difference fails. Compared
//! are the return value, the line and column of where reading stopped,
//! and every byte of the formatted text.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory with
//! tests; without it the test is skipped), `SD_ORACLE_CASES`,
//! `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, BusOracle, Rng};
use sd_verified::json::{self, Variant};

/// The flags the oracle formats with, in its order.
const FORMATS: &[u32] = &[
    0,
    json::FORMAT_NEWLINE,
    json::FORMAT_PRETTY,
    json::FORMAT_SSE,
    json::FORMAT_SEQ,
    json::FORMAT_PRETTY | json::FORMAT_NEWLINE | json::FORMAT_SSE | json::FORMAT_SEQ,
    json::FORMAT_OFF | json::FORMAT_PRETTY,
];

/// What the oracle prints for `parse FLAGS TEXT`, from the Rust.
fn parse_line(flags: u32, text: Option<&[u8]>) -> String {
    let parsed = match text {
        Some(t) => json::parse(t, flags),
        // sd_json_parse(NULL)
        None => json::Parsed { result: Err(json::ENODATA), position: None },
    };
    let (line, column) = parsed.position.unwrap_or((4242, 4242));
    let mut out = match &parsed.result {
        Ok(_) => format!("parse r=0 line={line} col={column}"),
        Err(e) => format!("parse r=-{e} line={line} col={column}"),
    };
    if let Ok(v) = &parsed.result {
        for f in FORMATS {
            match json::format(v, *f) {
                Ok(t) => out.push_str(&format!(" {f}={}:{}", t.len(), &hex(&t)[1..])),
                Err(e) => out.push_str(&format!(" {f}=-{e}:")),
            }
        }
    }
    out
}

const WORDS: &[&str] = &[
    "", "a", "key", "b", "k1", "é", "日本", "\u{1f600}", "a b", "x/y", "tab\there", "q\"uote", "back\\slash", "\u{7f}", "\u{fffd}", "\u{80}",
    "\u{7ff}", "\u{800}", "\u{ffff}", "\u{10000}", "\u{10ffff}", "\u{fdd0}", "long long long long long long long long", "A", "aa", "ab",
];

fn gen_string(rng: &mut Rng, out: &mut Vec<u8>) {
    out.push(b'"');
    for _ in 0..rng.below(4) {
        match rng.below(30) {
            0 => out.extend_from_slice(rng.pick(&["\\n", "\\t", "\\r", "\\b", "\\f", "\\\"", "\\\\", "\\/"]).as_bytes()),
            1 => out.extend_from_slice(
                rng.pick(&[
                    "\\u0041", "\\u00e9", "\\u00E9", "\\u20ac", "\\u0001", "\\u001f", "\\u007f", "\\u0080", "\\u07ff", "\\u0800", "\\ufffd",
                    "\\ud7ff", "\\ue000", "\\ufdd0", "\\ufdef", "\\ufffe", "\\uffff", "\\u0000", "\\uFFFF", "\\ud83d\\ude00", "\\udbff\\udfff",
                    "\\ud800\\udc00", "\\ud83f\\udffe", "\\ud83f\\udfff", "\\ud800", "\\udc00", "\\ud800\\u0041", "\\ud800x", "\\ud800\\ud800",
                    "\\udc00\\ud800", "\\udc00\\udc00", "\\udfff\\udc01", "\\u12", "\\u12g4", "\\u", "\\x41", "\\a", "\\'", "\\0", "\\U0041", "\\ud83d\\uDE00", "\\uD83D\\ude00",
                    "\\ud800\\n", "\\ud800\\",
                ])
                .as_bytes(),
            ),
            2 => out.extend_from_slice(rng.pick::<[u8]>(&[
                b"\xc3", b"\xff", b"\xc0\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82", b"\x80", b"\xef\xbf\xbe", b"\xef\xbf\xbf",
                b"\xef\xb7\x90", b"\xf0\x9f\xbf\xbf", b"\xf8\x88\x80\x80\x80", b"\x01", b"\x1f", b"\n", b"\t", b"\x7f", b"\xe0\x80\x80",
                b"\xf0\x80\x80\x80", b"\xc2\x80", b"\xdf\xbf",
            ])),
            _ => out.extend_from_slice(rng.pick(WORDS).as_bytes()),
        }
    }
    out.push(b'"');
}

const NUMBERS: &[&str] = &[
    "0", "-0", "1", "-1", "7", "42", "123456789", "9223372036854775807", "9223372036854775808", "-9223372036854775808",
    "-9223372036854775809", "18446744073709551615", "18446744073709551616", "18446744073709551610", "18446744073709551620",
    "-9223372036854775800", "-9223372036854775810", "99999999999999999999", "-99999999999999999999", "1844674407370955161",
    "1844674407370955162", "-922337203685477580", "-922337203685477581", "100000000000000000000000000000", "0.0", "-0.0", "0.5", "1.5",
    "-1.5", "3.14159", "2.5e3", "1e0", "1E5", "1e+5", "1e-5", "1.0e10", "0e0", "0E-0", "1e22", "1e23", "1e-22", "1e-23", "1e308", "1e309",
    "-1e309", "1e-308", "1e-309", "1e-324", "1e-400", "1e999999999999", "1e-999999999999", "1e2147483647", "1e2147483648", "0.1", "0.2",
    "0.3", "1.7976931348623157e308", "2.2250738585072014e-308", "4.9e-324", "5e-324", "2.3283064365386962890625e-10", "0.000030517578125",
    "0.00000000023283064365386962890625", "1.1102230246251565404236316680908203125e-16", "9007199254740993", "9007199254740993.0",
    "123456789012345678901234567890.123456789", "0.123456789012345678901234567890", "1.000000000000000000001", "4.35", "2.675", "1e15",
    "1e16", "123e-2", "12345678901234567890e-10", "0.5e1", "5e-1", "1.5e-1", "33333333333333333333.333333333333333333", "6.02214076e23",
    "1.602176634e-19", "0.1e1", "100e-2", "0.00001", "1024", "65536", "4294967296", "0.015625",
];

const BAD_NUMBERS: &[&str] = &[
    "01", "-", "-a", "1.", ".5", "1e", "1e+", "1e-", "+1", "1.e5", "0x10", "1_000", "--1", "1.5.5", "1e5e5", "-01", "00", "1,5", "Infinity", "NaN",
    "-Infinity", "0.", "-.5", "1ee5", "1e+-5",
];

fn gen_value(rng: &mut Rng, depth: usize, out: &mut Vec<u8>) {
    let kind = if depth == 0 { rng.below(7) } else { rng.below(11) };
    match kind {
        0 | 1 => out.extend_from_slice(rng.pick(NUMBERS).as_bytes()),
        2 => {
            // A number of its own.
            if rng.chance(2) {
                out.push(b'-');
            }
            out.extend_from_slice(format!("{}", rng.next() >> rng.below(64)).as_bytes());
            if rng.chance(2) {
                out.extend_from_slice(format!(".{}", rng.next() >> rng.below(64)).as_bytes());
            }
            if rng.chance(3) {
                out.extend_from_slice(format!("e{}{}", rng.pick(&["", "-", "+"]), rng.below(340)).as_bytes());
            }
        }
        3 | 4 => gen_string(rng, out),
        5 => out.extend_from_slice(rng.pick(&["true", "false", "null"]).as_bytes()),
        6 => out.extend_from_slice(
            rng.pick(&["[]", "{}", "[ ]", "{ }", "[[]]", "[{}]", "True", "nul", "nulll", "truefalse", "tru", "FALSE", "undefined", "'a'"]).as_bytes(),
        ),
        7 | 8 => {
            out.push(b'[');
            let n = rng.below(5);
            for i in 0..n {
                if i > 0 {
                    gen_space(rng, out);
                    out.push(b',');
                }
                gen_space(rng, out);
                gen_value(rng, depth - 1, out);
            }
            if rng.chance(25) {
                out.push(b',');
            }
            gen_space(rng, out);
            out.push(b']');
        }
        _ => {
            out.push(b'{');
            let n = rng.below(5);
            for i in 0..n {
                if i > 0 {
                    gen_space(rng, out);
                    out.push(b',');
                }
                gen_space(rng, out);
                if rng.chance(3) {
                    // Few names, so that some come twice.
                    out.extend_from_slice(rng.pick(&["\"a\"", "\"b\"", "\"\"", "\"a\\u0062\"", "\"ab\"", "\"\\u0061\""]).as_bytes());
                } else {
                    gen_string(rng, out);
                }
                gen_space(rng, out);
                out.push(b':');
                gen_space(rng, out);
                gen_value(rng, depth - 1, out);
            }
            if rng.chance(25) {
                out.push(b',');
            }
            gen_space(rng, out);
            out.push(b'}');
        }
    }
}

fn gen_space(rng: &mut Rng, out: &mut Vec<u8>) {
    if rng.chance(3) {
        for _ in 0..1 + rng.below(3) {
            out.extend_from_slice(rng.pick::<[u8]>(&[b" ", b"\n", b"\t", b"\r", b"  ", b"\r\n", b"\n\n", b"\x0b", b"\x0c", b"\xc2\xa0"]));
        }
    }
}

/// One text: a value, most of the time, and then perhaps damaged.
fn gen_text(rng: &mut Rng) -> Vec<u8> {
    let mut t = Vec::new();
    match rng.below(40) {
        // Nesting around the limit of 2048, now and then: the pretty text
        // of such a value is megabytes of tabs.
        0 if rng.chance(8) => {
            let n = *rng.pick::<usize>(&[&1, &100, &2046, &2047, &2048, &2049, &2050, &3000]);
            let (open, close) = *rng.pick::<(&[u8], &[u8])>(&[&(b"[", b"]"), &(b"{\"a\":", b"}"), &(b"[{\"k\":", b"}]")]);
            for _ in 0..n {
                t.extend_from_slice(open);
            }
            t.extend_from_slice(rng.pick::<[u8]>(&[b"1", b"[]", b"{}", b"null", b"", b"\"x\""]));
            let closes = if rng.chance(4) { n - rng.below(2.min(n) + 1) } else { n };
            for _ in 0..closes {
                t.extend_from_slice(close);
            }
            return t;
        }
        1 => {
            t.extend_from_slice(rng.pick(BAD_NUMBERS).as_bytes());
            return t;
        }
        // A power of two, written out: ties when its digits are rounded.
        2 => {
            let e = rng.below(140) as i32 - 70;
            t.extend_from_slice(format!("{:e}", 2f64.powi(e) * (1 + rng.below(3)) as f64).as_bytes());
            if rng.chance(3) {
                t.extend_from_slice(b"0");
            }
            return t;
        }
        3 => {
            t.extend_from_slice(format!("{}", f64::from_bits(rng.next())).as_bytes());
            return t;
        }
        // Many keys, in order or not.
        4 => {
            t.push(b'{');
            let n = rng.below(40);
            let rising = rng.chance(2);
            for i in 0..n {
                if i > 0 {
                    t.push(b',');
                }
                let k = if rising { i } else { rng.below(60) };
                t.extend_from_slice(format!("\"k{k:02}\":{i}").as_bytes());
            }
            t.push(b'}');
            return t;
        }
        _ => {}
    }
    gen_space(rng, &mut t);
    gen_value(rng, 4, &mut t);
    gen_space(rng, &mut t);
    // Damage, to one text in five.
    match rng.below(25) {
        0 if !t.is_empty() => {
            let n = rng.below(t.len());
            t.truncate(n);
        }
        1 if !t.is_empty() => {
            let i = rng.below(t.len());
            t[i] = *rng.pick::<u8>(&[&b'"', &b'\\', &b',', &b':', &b'[', &b']', &b'{', &b'}', &b' ', &b'\n', &b'1', &b'x', &0x80, &0xff, &0]);
        }
        2 if !t.is_empty() => {
            let i = rng.below(t.len());
            t.remove(i);
        }
        3 => {
            let i = rng.below(t.len() + 1);
            let extra: &[u8] = rng.pick::<[u8]>(&[b",", b":", b"]", b"}", b"[", b"{", b"\"", b"1", b" 2", b"null", b"\n", b"\\", b"-", b".", b"e"]);
            t.splice(i..i, extra.iter().copied());
        }
        4 => t.extend_from_slice(rng.pick::<[u8]>(&[b"x", b" 1", b",", b"]", b"\n\n\nq", b" \t ", b"{}", b"\"", b"//c", b"\x00[1"])),
        _ => {}
    }
    t
}

fn cases(oracle: &BusOracle) -> (Vec<String>, Vec<String>) {
    let mut rng = Rng(oracle.seed);
    let mut commands = vec!["parse 0 -".to_owned(), "parse 0 x".to_owned(), "parse 6 x20".to_owned()];
    let mut ours = vec![parse_line(0, None), parse_line(0, Some(b"")), parse_line(6, Some(b" "))];
    for n in NUMBERS.iter().chain(BAD_NUMBERS) {
        commands.push(format!("parse 0 {}", hex(n.as_bytes())));
        ours.push(parse_line(0, Some(n.as_bytes())));
    }
    for _ in 0..oracle.cases {
        let text = gen_text(&mut rng);
        // SENSITIVE is 1, MUST_BE_OBJECT 2, MUST_BE_ARRAY 4; the first is
        // not asked for, since nothing here censors.
        let flags = if rng.chance(4) { *rng.pick::<u32>(&[&2, &4, &6]) } else { 0 };
        commands.push(format!("parse {flags} {}", hex(&text)));
        ours.push(parse_line(flags, Some(&text)));
    }
    (commands, ours)
}

#[test]
fn matches_upstream_on_generated_texts() {
    let Some(oracle) = BusOracle::json_from_env(30000) else { return };
    let (commands, ours) = cases(&oracle);
    let values = ours.iter().filter(|l| l.starts_with("parse r=0 ")).count();
    let count = |e: i32| ours.iter().filter(|l| l.starts_with(&format!("parse r=-{e} "))).count();
    eprintln!(
        "json: {} texts, {values} values, EINVAL {}, ENOTUNIQ {}, EUCLEAN {}, ELNRNG {}, ENODATA {}",
        ours.len(),
        count(json::EINVAL),
        count(json::ENOTUNIQ),
        count(json::EUCLEAN),
        count(json::ELNRNG),
        count(json::ENODATA)
    );
    assert!(values > ours.len() / 5 && values < ours.len() * 4 / 5);
    for e in [json::EINVAL, json::ENOTUNIQ, json::EUCLEAN, json::ELNRNG, json::ENODATA] {
        assert!(count(e) > 0, "no text fails with errno {e}");
    }
    oracle.compare("json texts", &commands, &ours);
}

/// Whether two values are the same, but for the last bits of a real.
fn same(a: &Variant, b: &Variant) -> bool {
    match (a, b) {
        (Variant::Real(x), Variant::Real(y)) => (x - y).abs() <= x.abs() * 1e-13,
        // "-0" is an integer, and written as "0", which is unsigned.
        (Variant::Integer(0), Variant::Unsigned(0)) | (Variant::Unsigned(0), Variant::Integer(0)) => true,
        (Variant::Array(x), Variant::Array(y)) | (Variant::Object(x), Variant::Object(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q))
        }
        _ => a == b,
    }
}

/// A value read back from its own text is the same value: `format()` and
/// `parse()` agree with each other, not only with upstream. A real comes
/// back a few units in the last place off, as it does in v263, whose
/// parser does not round to the nearest `double`: `0.3` is written as
/// `2.999999999999999888978e-01`, and that is read as
/// `3.000000000000000444089e-01` (`docs/upstream-issues.md`, entry 32).
/// A string with a DEL in it does not come back at all.
#[test]
fn formatted_text_parses_to_the_same_value() {
    let mut rng = Rng(0x15_0a_7e);
    let mut values = 0;
    for _ in 0..20000 {
        let text = gen_text(&mut rng);
        let Ok(v) = json::parse(&text, 0).result else { continue };
        values += 1;
        for flags in [0, json::FORMAT_PRETTY] {
            let written = json::format(&v, flags).unwrap();
            if written.contains(&0x7f) {
                // Written raw and refused when read, in v263 too (entry 33).
                assert_eq!(json::parse(&written, 0).result, Err(json::EINVAL));
                continue;
            }
            let again = json::parse(&written, 0).result.unwrap();
            assert!(same(&again, &v), "{}: {v:?} came back as {again:?}", String::from_utf8_lossy(&text));
        }
        if let Variant::Real(d) = v {
            assert!(d.is_finite());
        }
    }
    assert!(values > 5000);
}
