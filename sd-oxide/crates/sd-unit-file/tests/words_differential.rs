// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for word splitting: generated values go through
//! upstream's `extract_first_word()` and `extract_first_word_and_warn()`,
//! linked from a systemd v263 build (`tools/oracle/extract-word-oracle.c`),
//! and through ours. Each case is split call by call until the input runs
//! out or a call fails; the words, the errors and the cursor after every
//! call must match.
//!
//! Environment:
//! - `SD_ORACLE_EXTRACT`: the oracle binary, built with
//!   `tools/oracle/build-extract-word-oracle.sh`. The test is skipped when
//!   it is unset.
//! - `SD_ORACLE_CASES`: cases (default 20000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{report, Rng};
use sd_unit_file::words::{extract_first_word, extract_first_word_and_warn, ExtractFlags};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

/// Calls per case, as in the oracle.
const MAX_CALLS: usize = 64;

struct Case {
    and_warn: bool,
    flags: u16,
    separators: Option<&'static [u8]>,
    input: Vec<u8>,
}

fn hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".to_owned();
    }
    b.iter().fold(String::new(), |mut s, c| {
        let _ = write!(s, "{c:02x}");
        s
    })
}

impl Case {
    fn line(&self) -> String {
        format!(
            "{} {} {} {}\n",
            if self.and_warn { 'A' } else { 'P' },
            self.flags,
            self.separators.map_or_else(|| "-".to_owned(), hex),
            hex(&self.input)
        )
    }

    /// Our answer, in the oracle's output format.
    fn ours(&self) -> Vec<String> {
        let flags = ExtractFlags::from_bits_truncate(self.flags);
        let mut p: Option<&[u8]> = Some(&self.input);
        let rest = |p: Option<&[u8]>| p.map_or_else(|| "N".to_owned(), |r| (self.input.len() - r.len()).to_string());
        let mut out = Vec::new();
        for _ in 0..MAX_CALLS {
            let r = if self.and_warn {
                extract_first_word_and_warn(&mut p, self.separators, flags).map(|(w, _)| w)
            } else {
                extract_first_word(&mut p, self.separators, flags)
            };
            match r {
                Err(_) => {
                    out.push(format!("E {}", rest(p)));
                    break;
                }
                Ok(None) => {
                    out.push(format!("D {}", rest(p)));
                    break;
                }
                Ok(Some(w)) => out.push(format!("W {} {}", hex(&w), rest(p))),
            }
        }
        out
    }
}

const SEPARATORS: &[Option<&[u8]>] =
    &[None, None, None, Some(b":"), Some(b": \t\n\r"), Some(b","), Some(b"="), Some(b" "), Some(b"\\")];

/// Flags upstream's unit file parsing uses (src/core/load-fragment.c),
/// picked more often than random combinations.
const COMMON_FLAGS: &[u16] = &[
    0,
    1 << 5,                   // UNQUOTE
    (1 << 5) | (1 << 7),      // UNQUOTE|RETAIN_ESCAPE
    1 << 6,                   // DONT_COALESCE_SEPARATORS
    (1 << 1) | (1 << 5),      // CUNESCAPE|UNQUOTE
    1 << 7,                   // RETAIN_ESCAPE
    (1 << 1) | (1 << 3),      // CUNESCAPE|UNESCAPE_SEPARATORS
    (1 << 5) | 1,             // UNQUOTE|RELAX
    (1 << 1) | (1 << 2),      // CUNESCAPE|UNESCAPE_RELAX
];

const PIECES: &[&[u8]] = &[
    b"foo", b"bar", b"a", b"=", b"KEY=val", b" ", b" ", b"  ", b"\t", b"\n", b"\r", b":", b"::", b",", b"'", b"'",
    b"\"", b"\"", b"\\", b"\\", b"\\\\", b"\\n", b"\\t", b"\\s", b"\\a", b"\\x41", b"\\xff", b"\\x00", b"\\x4",
    b"\\xZZ", b"\\101", b"\\377", b"\\400", b"\\000", b"\\u00e4", b"\\uFFFE", b"\\uD800", b"\\u0000",
    b"\\U0001F600", b"\\U0000FFFE", b"\\U00110000", b"\\U0000D800", b"\\q", b"\\'", b"\\\"", b"\\:", b"\\ ",
    b"\xc3\xa4", b"\xf0\x9f\x98\x80", b"\xff", b"\x01", b"$VAR", b"%i",
];

fn gen_case(rng: &mut Rng) -> Case {
    let flags = loop {
        let f = if rng.below(2) == 0 {
            COMMON_FLAGS[rng.below(COMMON_FLAGS.len())]
        } else {
            (rng.next() & 0x1ff) as u16
        };
        // KEEP_QUOTE and UNQUOTE together trip an assertion upstream.
        if f & (3 << 4) != 3 << 4 {
            break f;
        }
    };
    let mut input = Vec::new();
    if rng.below(10) == 0 {
        for _ in 0..rng.below(30) {
            input.push(1 + rng.below(255) as u8);
        }
    } else {
        for _ in 0..rng.below(12) {
            input.extend_from_slice(rng.pick(PIECES));
        }
    }
    input.retain(|&b| b != 0);
    Case { and_warn: rng.below(4) == 0, flags, separators: SEPARATORS[rng.below(SEPARATORS.len())], input }
}

#[test]
fn matches_upstream_extract_first_word() {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against extract_first_word()");
        return;
    }
    let Some(bin) = std::env::var_os("SD_ORACLE_EXTRACT") else {
        eprintln!("SD_ORACLE_EXTRACT not set, not comparing against extract_first_word()");
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(20000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    eprintln!("oracle: {}", bin.to_string_lossy());

    let mut rng = Rng(seed | 1);
    let work: Vec<Case> = (0..cases).map(|_| gen_case(&mut rng)).collect();
    let input: String = work.iter().map(Case::line).collect();

    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", bin.to_string_lossy()));
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(out.status.success(), "oracle failed: {:?}", out.status);

    let text = String::from_utf8(out.stdout).unwrap();
    let mut theirs: Vec<Vec<String>> = vec![Vec::new()];
    for line in text.lines() {
        if line == "." {
            theirs.push(Vec::new());
        } else {
            theirs.last_mut().unwrap().push(line.to_owned());
        }
    }
    theirs.pop();
    assert_eq!(theirs.len(), work.len(), "oracle answered a different number of cases");

    let (mut words, mut errors) = (0usize, 0usize);
    let mut failures = Vec::new();
    for (case, theirs) in work.iter().zip(&theirs) {
        words += theirs.iter().filter(|l| l.starts_with('W')).count();
        errors += theirs.iter().filter(|l| l.starts_with('E')).count();
        let ours = case.ours();
        if &ours != theirs {
            failures.push(format!(
                "{}    upstream: {theirs:?}\n    ours:     {ours:?}",
                case.line().replace(' ', "  ")
            ));
        }
    }
    eprintln!("upstream gave {words} words and {errors} errors");
    report("cases", work.len(), &failures, "upstream extract_first_word()");
}
