// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the parser and reader of D-Bus messages
//! (`bus_message`). Each message goes through systemd v263's
//! `bus_message_from_malloc()` and its reading functions
//! (`tools/oracle/bus-oracle.c`, command `parse`) and through the Rust,
//! here in the test, and both print the same line: the error, or the
//! header as parsed and everything five passes over the body give. Every
//! difference fails.
//!
//! The messages: generated ones of random signatures in both byte
//! orders, with header fields of every kind including unknown ones; the
//! same with one to three mutations (bytes flipped and replaced, lengths
//! set to boundary values, truncation, extension, the byte order flag
//! turned); and the 20 files of upstream's fuzz corpus
//! `test/fuzz/fuzz-bus-message/`, as they are and mutated.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory with
//! tests; without it the test is skipped), `SD_ORACLE_CASES`,
//! `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, BusOracle, Rng};
use sd_libsystemd::bus_message::{parse, Basic, Message, ReadArgs};
use sd_verified::bus_signature;
use std::fmt::Write as _;
use std::path::PathBuf;

// ---- our side of the line ----

fn opt_hex(out: &mut String, label: &str, s: Option<&[u8]>) {
    match s {
        Some(s) => write!(out, " {label}={}", hex(s)).unwrap(),
        None => write!(out, " {label}=-").unwrap(),
    }
}

fn code<T>(r: &Result<T, i32>, ok: impl Fn(&T) -> i32) -> i32 {
    match r {
        Ok(v) => ok(v),
        Err(e) => -e,
    }
}

fn state(m: &Message, out: &mut String, planted: usize) {
    let (a, b) = (m.at_end(false), if planted == 3 { m.at_end(false) } else { m.at_end(true) });
    write!(out, " r={} n={} e={},{}", m.rindex, m.depth(), u8::from(a), u8::from(b)).unwrap();
}

fn dump(m: &mut Message, out: &mut String, planted: usize) -> Result<(), ()> {
    loop {
        let (t, contents) = match m.peek_type() {
            Err(e) => {
                write!(out, " !P{}", -e).unwrap();
                return Err(());
            }
            Ok(None) => return Ok(()),
            Ok(Some(v)) => v,
        };
        if matches!(t, b'a' | b'v' | b'r' | b'e') {
            write!(out, " {}{}[", t as char, contents.as_deref().map_or("-".to_owned(), hex)).unwrap();
            match m.enter_container(t, contents.as_deref()) {
                Ok(true) => {}
                r => {
                    write!(out, " !E{}", code(&r, |_| 0)).unwrap();
                    return Err(());
                }
            }
            dump(m, out, planted)?;
            if let Err(e) = m.exit_container() {
                write!(out, " !X{}", -e).unwrap();
                return Err(());
            }
            out.push_str(" ]");
        } else {
            // What the value was on the wire, for the planted bug.
            let raw = m.body_bytes().get(m.rindex.next_multiple_of(4)..).and_then(|b| b.get(..4)).map(<[u8]>::to_vec);
            match m.read_basic(t) {
                Ok(Some(v)) => {
                    if planted == 1 && t == b'b' && raw.is_some_and(|r| r.iter().map(|b| *b as u32).sum::<u32>() > 1) {
                        // "Only 0 and 1 are valid values", says the
                        // specification.
                        out.push_str(" !B-74");
                        return Err(());
                    }
                    if planted == 4 && matches!(v, Basic::Fd(j) if j as usize + 1 == m.n_fds) {
                        out.push_str(" !B-74");
                        return Err(());
                    }
                    write!(out, " {}:", t as char).unwrap();
                    match v {
                        Basic::Byte(x) => write!(out, "{x}"),
                        Basic::Bool(x) => write!(out, "{}", u8::from(x)),
                        Basic::U16(x) => write!(out, "{x}"),
                        Basic::U32(x) | Basic::Fd(x) => write!(out, "{x}"),
                        Basic::U64(x) => write!(out, "{x:x}"),
                        Basic::Str(sp) => write!(out, "{}", hex(m.body_span(sp))),
                    }
                    .unwrap();
                }
                r => {
                    write!(out, " !B{}", code(&r, |_| 0)).unwrap();
                    return Err(());
                }
            }
        }
    }
}

/// The line `bus-oracle parse` prints for this message. `planted` is a
/// bug to put into ours.
fn ours(blob: &[u8], n_fds: usize, ctrunc: bool, planted: usize) -> String {
    if planted == 2 && blob.get(3) == Some(&2) {
        // "Major protocol version": 1, says the specification.
        return "E-74".to_owned();
    }
    let mut m = match parse(blob.to_vec(), n_fds, ctrunc) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    if planted == 5 && m.error_message.is_some() {
        m.error_message = None;
        m.rewind(true);
    }
    let mut out = String::new();
    write!(
        out,
        "ok k={} f={} v={} e={} serial={} reply={}",
        m.kind,
        m.flags,
        m.version,
        if m.big { 'B' } else { 'l' },
        m.serial,
        m.reply_serial
    )
    .unwrap();
    opt_hex(&mut out, "path", m.header_span(m.path));
    opt_hex(&mut out, "iface", m.header_span(m.interface));
    opt_hex(&mut out, "member", m.header_span(m.member));
    opt_hex(&mut out, "errname", m.header_span(m.error_name));
    opt_hex(&mut out, "dest", m.header_span(m.destination));
    opt_hex(&mut out, "sender", m.header_span(m.sender));
    opt_hex(&mut out, "errmsg", m.error_message.map(|sp| m.body_span(sp)));
    opt_hex(&mut out, "sig", m.has_signature.then(|| m.signature(true)));
    write!(out, " fields={} body={}", m.fields_size, m.body_size).unwrap();
    state(&m, &mut out, planted);

    out.push_str(" |");
    let _ = dump(&mut m, &mut out, planted);
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    let _ = dump(&mut m, &mut out, planted);
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    for _ in 0..1000 {
        let r = code(&m.skip(None), |b| i32::from(*b));
        write!(out, " s{r}").unwrap();
        if r <= 0 {
            break;
        }
    }
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    let all = m.signature(true).to_vec();
    write!(out, " S{}", code(&m.skip(Some(&all)), |b| i32::from(*b))).unwrap();
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    for _ in 0..1000 {
        let t = match m.peek_type() {
            Ok(Some((t, _))) => t,
            r => {
                write!(out, " p{}", code(&r, |_| 0)).unwrap();
                break;
            }
        };
        if !matches!(t, b'a' | b'v' | b'r' | b'e') {
            let r = code(&m.skip(None), |b| i32::from(*b));
            write!(out, " s{r}").unwrap();
            if r <= 0 {
                break;
            }
            continue;
        }
        let r = code(&m.enter_container(0, None), |b| i32::from(*b));
        write!(out, " a{r}").unwrap();
        if r <= 0 {
            break;
        }
        let r = code(&m.skip(None), |b| i32::from(*b));
        write!(out, " s{r}:{}", m.rindex).unwrap();
        let r = m.rewind(false);
        write!(out, " w{}:{}", u8::from(r), m.rindex).unwrap();
        for j in 0..1000 {
            let r = code(&m.skip(None), |b| i32::from(*b));
            if r <= 0 {
                write!(out, " s{j}:{r}").unwrap();
                break;
            }
        }
        let r = code(&m.exit_container(), |()| 1);
        write!(out, " x{r}").unwrap();
        if r < 0 {
            break;
        }
    }
    state(&m, &mut out, planted);
    out
}

// ---- messages ----

const BASIC: &[u8] = b"ybnqiuxtdsogh";
const STRINGS: &[&[u8]] = &[b"", b"a", b"hello", b"gr\xc3\xbc\xc3\x9f", b"\xe2\x82\xac", b"a\xffb", b"with\0nul", b"0123456789abcdef"];
const PATHS: &[&[u8]] = &[b"/", b"/a", b"/org/freedesktop/DBus", b"/a/b_c/d1", b"//", b"/a/", b"a", b"", b"/org/freedesktop/DBus/Local"];
const INTERFACES: &[&[u8]] = &[b"a.b", b"org.freedesktop.DBus", b"x.y.z9", b"a", b"a..b", b".a.b", b"a.1b", b"org.freedesktop.DBus.Local"];
const MEMBERS: &[&[u8]] = &[b"m", b"GetAll", b"_x1", b"1a", b"a.b", b"", b"a-b"];
const SERVICES: &[&[u8]] = &[b":1.42", b"a.b", b"org.freedesktop.DBus", b"a-b.c", b":1", b"a", b"org.freedesktop.DBus.Local", b":a.b"];
const SIGNATURES: &[&[u8]] = &[b"", b"s", b"a{sv}", b"(ii)", b"{ss}", b"a", b"(", b"ai(s)v", b"z"];

struct Writer {
    out: Vec<u8>,
    big: bool,
    n_fds: u32,
    /// One in this many values is written wrongly.
    sloppy: usize,
}

impl Writer {
    fn align(&mut self, a: usize) {
        while self.out.len() % a != 0 {
            self.out.push(0);
        }
    }

    fn u16(&mut self, v: u16) {
        self.align(2);
        self.out.extend_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn u32(&mut self, v: u32) {
        self.align(4);
        self.out.extend_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn u64(&mut self, v: u64) {
        self.align(8);
        self.out.extend_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn set_u32(&mut self, at: usize, v: u32) {
        self.out[at..at + 4].copy_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn string(&mut self, s: &[u8]) {
        self.u32(s.len() as u32);
        self.out.extend_from_slice(s);
        self.out.push(0);
    }

    fn signature(&mut self, s: &[u8]) {
        self.out.push(s.len() as u8);
        self.out.extend_from_slice(s);
        self.out.push(0);
    }

    /// Values for each type of `sig`.
    fn values(&mut self, rng: &mut Rng, sig: &[u8]) {
        if !bus_signature::is_valid(sig, true) {
            // Nothing can be read by such a signature; some bytes.
            self.out.extend_from_slice(&rng.bytes::<3>());
            return;
        }
        let mut i = 0;
        while i < sig.len() {
            let l = bus_signature::element_length(&sig[i..]).unwrap_or(1);
            self.value(rng, &sig[i..i + l]);
            i += l;
        }
    }

    /// A value of the single type `t`.
    fn value(&mut self, rng: &mut Rng, t: &[u8]) {
        let sloppy = rng.chance(self.sloppy);
        match t[0] {
            b'y' => self.out.push(rng.next() as u8),
            b'b' => {
                let v = if sloppy { *rng.pick::<u32>(&[&2, &256, &0xffff_ffff]) } else { rng.below(2) as u32 };
                self.u32(v);
            }
            b'n' | b'q' => self.u16(rng.next() as u16),
            b'i' | b'u' => self.u32(rng.next() as u32),
            b'x' | b't' | b'd' => self.u64(rng.next()),
            b'h' => {
                let v = if sloppy || self.n_fds == 0 { self.n_fds + rng.below(2) as u32 } else { rng.below(self.n_fds as usize) as u32 };
                self.u32(v);
            }
            b's' => self.string(if sloppy { rng.pick::<[u8]>(STRINGS) } else { rng.pick::<[u8]>(&STRINGS[..5]) }),
            b'o' => self.string(if sloppy { rng.pick::<[u8]>(PATHS) } else { rng.pick::<[u8]>(&PATHS[..4]) }),
            b'g' => self.signature(if sloppy { rng.pick::<[u8]>(SIGNATURES) } else { rng.pick::<[u8]>(&SIGNATURES[..5]) }),
            b'a' => {
                self.u32(0);
                let at = self.out.len() - 4;
                self.align(bus_signature::alignment(t[1]).unwrap_or(1));
                let start = self.out.len();
                for _ in 0..[0, 0, 1, 1, 2, 3, 5][rng.below(7)] {
                    self.value(rng, &t[1..]);
                }
                let mut len = (self.out.len() - start) as u32;
                if sloppy {
                    len = len.wrapping_add(*rng.pick::<u32>(&[&1, &4, &0xffff_ffff, &0x0400_0001, &8]));
                }
                self.set_u32(at, len);
            }
            b'v' => {
                let mut inner = Vec::new();
                if sloppy {
                    inner.extend_from_slice(rng.pick::<[u8]>(SIGNATURES));
                } else {
                    gen_single(rng, 2, false, &mut inner);
                }
                self.signature(&inner);
                self.values(rng, &inner);
            }
            b'(' | b'{' => {
                self.align(8);
                self.values(rng, &t[1..t.len() - 1]);
            }
            _ => self.out.push(rng.next() as u8),
        }
    }
}

fn gen_single(rng: &mut Rng, depth: usize, allow_dict: bool, out: &mut Vec<u8>) {
    let kind = if depth == 0 { 0 } else { rng.below(11) };
    match kind {
        0..=4 => out.push(BASIC[rng.below(BASIC.len())]),
        5 => out.push(b'v'),
        6 | 7 => {
            out.push(b'a');
            gen_single(rng, depth - 1, true, out);
        }
        8 | 9 => {
            out.push(b'(');
            for _ in 0..1 + rng.below(3) {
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
                out.push(b'd');
            }
        }
    }
}

struct Case {
    blob: Vec<u8>,
    n_fds: usize,
    ctrunc: bool,
}

fn gen_message(rng: &mut Rng) -> Case {
    let big = rng.chance(2);
    let n_fds = if rng.chance(3) { rng.below(4) } else { 0 };
    let sloppy = *rng.pick::<usize>(&[&1_000_000, &1_000_000, &1_000_000, &40, &8]);
    let odd = rng.chance(12);

    let mut signature = Vec::new();
    for _ in 0..rng.below(5) {
        let depth = 1 + rng.below(4);
        gen_single(rng, depth, false, &mut signature);
    }
    if odd && rng.chance(3) {
        signature = rng.pick::<[u8]>(SIGNATURES).to_vec();
    }
    let kind = if odd && rng.chance(3) { *rng.pick::<u8>(&[&0, &5, &200]) } else { 1 + rng.below(4) as u8 };
    if kind == 3 && rng.chance(2) {
        signature.insert(0, b's');
    }
    let mut body = Writer { out: Vec::new(), big, n_fds: n_fds as u32, sloppy };
    body.values(rng, &signature);
    let body = body.out;

    // The header fields, in a random order: those the type needs, some
    // others, and now and then one too many, one missing or one of a
    // kind nobody knows.
    let mut codes: Vec<u8> = match kind {
        1 => vec![1, 3],
        2 => vec![5],
        3 => vec![5, 4],
        4 => vec![1, 2, 3],
        _ => vec![],
    };
    for c in [1u8, 2, 3, 6, 7] {
        if !codes.contains(&c) && rng.chance(3) {
            codes.push(c);
        }
    }
    if !signature.is_empty() || rng.chance(4) {
        codes.push(8);
    }
    if n_fds > 0 || rng.chance(10) {
        codes.push(9);
    }
    for _ in 0..[0, 0, 0, 1, 2][rng.below(5)] {
        codes.push(10 + rng.below(246) as u8);
    }
    if odd {
        match rng.below(4) {
            0 if !codes.is_empty() => {
                let at = rng.below(codes.len());
                codes.remove(at);
            }
            1 if !codes.is_empty() => {
                let c = codes[rng.below(codes.len())];
                codes.push(c);
            }
            2 => codes.push(rng.below(10) as u8),
            _ => codes.push(rng.next() as u8),
        }
    }
    for i in (1..codes.len()).rev() {
        codes.swap(i, rng.below(i + 1));
    }

    let mut f = Writer { out: Vec::new(), big, n_fds: n_fds as u32, sloppy };
    for c in codes {
        f.align(8);
        f.out.push(c);
        let wrong = rng.chance(if sloppy < 100 { 12 } else { 200 });
        let (sig, strings): (&[u8], &[&[u8]]) = match c {
            1 => (b"o", PATHS),
            2 | 4 => (b"s", INTERFACES),
            3 => (b"s", MEMBERS),
            6 | 7 => (b"s", SERVICES),
            5 | 9 => (b"u", &[]),
            8 => (b"g", &[]),
            _ => (b"", &[]),
        };
        if wrong && c <= 9 {
            let s = rng.pick::<[u8]>(&[b"s", b"o", b"u", b"g", b"", b"ss", b"v"]);
            f.signature(s);
            f.values(rng, s);
        } else if !strings.is_empty() {
            f.signature(sig);
            let good = match c {
                1 => 4,
                2 | 4 => 3,
                3 => 4,
                _ => 4,
            };
            f.string(if wrong || sloppy < 100 && rng.chance(8) { rng.pick::<[u8]>(strings) } else { rng.pick::<[u8]>(&strings[..good]) });
        } else if c == 5 {
            f.signature(sig);
            f.u32(if wrong { 0 } else { 1 + rng.below(1000) as u32 });
        } else if c == 9 {
            f.signature(sig);
            f.u32(if wrong { rng.below(6) as u32 } else { n_fds as u32 });
        } else if c == 8 {
            f.signature(sig);
            f.signature(&signature);
        } else {
            // Not a known field: a value of any signature, at times one
            // that is no single type, with dict entries or sloppy.
            let mut s = Vec::new();
            match rng.below(6) {
                0 => s.extend_from_slice(rng.pick::<[u8]>(SIGNATURES)),
                1 => {
                    for _ in 0..rng.below(4) {
                        gen_single(rng, 2, true, &mut s);
                    }
                }
                2 => s.extend_from_slice(b"a{sv}"),
                _ => gen_single(rng, 3, false, &mut s),
            }
            f.signature(&s);
            f.sloppy = if rng.chance(4) { 6 } else { sloppy };
            if bus_signature::is_valid(&s, true) {
                f.values(rng, &s);
            }
            f.sloppy = sloppy;
        }
    }
    let fields = f.out;

    let mut m = Writer { out: Vec::new(), big, n_fds: 0, sloppy };
    m.out.extend_from_slice(&[if big { b'B' } else { b'l' }, kind, rng.below(8) as u8, if odd && rng.chance(2) { rng.below(4) as u8 } else { 1 }]);
    m.u32(body.len() as u32);
    m.u32(if odd && rng.chance(6) { 0 } else { 1 + rng.below(100_000) as u32 });
    m.u32(fields.len() as u32);
    m.out.extend_from_slice(&fields);
    m.align(8);
    m.out.extend_from_slice(&body);
    let ctrunc = rng.chance(if n_fds > 0 { 12 } else { 60 });
    let came = if rng.chance(if ctrunc { 2 } else { 25 }) { rng.below(5) } else { n_fds };
    Case { blob: m.out, n_fds: came, ctrunc }
}

fn mutate(rng: &mut Rng, blob: &mut Vec<u8>) {
    for _ in 0..[1, 1, 1, 2, 3][rng.below(5)] {
        if blob.is_empty() {
            blob.push(rng.next() as u8);
            continue;
        }
        // Half of them towards the end, where the body is.
        let at = if rng.chance(2) { blob.len() - 1 - rng.below(blob.len().div_ceil(3)) } else { rng.below(blob.len()) };
        match [0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 5, 5, 6, 7, 8, 9][rng.below(17)] {
            0 => blob[at] ^= 1 << rng.below(8),
            1 => blob[at] = rng.next() as u8,
            2 => blob[at] = *rng.pick::<u8>(&[&0, &1, &0xff, &b'a', &b'v', &b'(', &b'{', &b's', &b'g']),
            3 => blob.truncate(at),
            4 => {
                for _ in 0..1 + rng.below(9) {
                    blob.push(if rng.chance(2) { 0 } else { rng.next() as u8 });
                }
            }
            5 | 6 => {
                // A 32-bit value on a boundary: a length, most likely.
                let at = at & !3;
                if at + 4 <= blob.len() {
                    let big = blob[0] == b'B';
                    let old = if big { u32::from_be_bytes(blob[at..at + 4].try_into().unwrap()) } else { u32::from_le_bytes(blob[at..at + 4].try_into().unwrap()) };
                    let new = match rng.below(8) {
                        0 => 0,
                        1 => old.wrapping_add(1),
                        2 => old.wrapping_sub(1),
                        3 => old.wrapping_add(4),
                        4 => old.wrapping_add(8),
                        5 => 0xffff_ffff,
                        6 => 0x0400_0000 + rng.below(2) as u32,
                        _ => old.wrapping_sub(8),
                    };
                    blob[at..at + 4].copy_from_slice(&if big { new.to_be_bytes() } else { new.to_le_bytes() });
                }
            }
            7 => blob[0] = *rng.pick::<u8>(&[&b'l', &b'B', &b'b', &0]),
            8 => {
                blob.remove(at);
            }
            _ => blob.insert(at, if rng.chance(2) { 0 } else { rng.next() as u8 }),
        }
    }
}

fn corpus() -> Vec<Vec<u8>> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../test/fuzz/fuzz-bus-message");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())).map(|e| e.unwrap().path()).collect();
    files.sort();
    files.iter().map(|f| std::fs::read(f).unwrap()).collect()
}

fn command(c: &Case) -> String {
    format!("parse {} {} {}", hex(&c.blob), c.n_fds, u8::from(c.ctrunc))
}

/// What a line says happened, for the statistics.
fn tally(lines: &[String]) -> String {
    let rejected = lines.iter().filter(|l| l.starts_with('E')).count();
    let clean = lines.iter().filter(|l| l.starts_with("ok") && !l.contains(" !")).count();
    format!("{rejected} refused, {clean} read to the end, {} with an error while reading", lines.len() - rejected - clean)
}

fn generated(oracle: &BusOracle, mutated: bool) -> Vec<Case> {
    let mut rng = Rng(oracle.seed ^ if mutated { 0xb055_0002 } else { 0xb055_0001 });
    (0..oracle.cases)
        .map(|_| {
            let mut c = gen_message(&mut rng);
            if mutated {
                // Mostly from messages that are accepted as they are.
                for _ in 0..3 {
                    if parse(c.blob.clone(), c.n_fds, c.ctrunc).is_ok() {
                        break;
                    }
                    c = gen_message(&mut rng);
                }
                mutate(&mut rng, &mut c.blob);
            }
            c
        })
        .collect()
}

fn from_corpus(oracle: &BusOracle) -> (Vec<Case>, Vec<Case>) {
    let files = corpus();
    assert_eq!(files.len(), 20, "upstream's fuzz corpus has 20 files");
    let mut rng = Rng(oracle.seed ^ 0xb055_0003);
    let mut mutated = Vec::new();
    for f in &files {
        for _ in 0..(oracle.cases / 20).clamp(1, 400) {
            let mut blob = f.clone();
            mutate(&mut rng, &mut blob);
            mutated.push(Case { blob, n_fds: 0, ctrunc: false });
        }
    }
    (files.into_iter().map(|blob| Case { blob, n_fds: 0, ctrunc: false }).collect(), mutated)
}

fn compare(oracle: &BusOracle, what: &str, cases: &[Case]) {
    let commands: Vec<String> = cases.iter().map(command).collect();
    let lines: Vec<String> = cases.iter().map(|c| ours(&c.blob, c.n_fds, c.ctrunc, 0)).collect();
    eprintln!("{what}: {}", tally(&lines));
    oracle.compare(what, &commands, &lines);
}

#[test]
fn matches_upstream_on_generated_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let cases = generated(&oracle, false);
    let big = cases.iter().filter(|c| c.blob.first() == Some(&b'B')).count();
    eprintln!("generated messages: {big} of {} big endian", cases.len());
    compare(&oracle, "bus messages, generated", &cases);
}

#[test]
fn matches_upstream_on_mutated_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    compare(&oracle, "bus messages, mutated", &generated(&oracle, true));
}

#[test]
fn matches_upstream_on_its_fuzz_corpus() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let (files, mutated) = from_corpus(&oracle);
    compare(&oracle, "bus messages, fuzz corpus", &files);
    compare(&oracle, "bus messages, fuzz corpus mutated", &mutated);
}

/// The test of the test: each of these bugs, two of them rules of the
/// D-Bus specification that v263 does not follow, is noticed.
#[test]
fn notices_planted_bugs() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let cases = generated(&oracle, false);
    let commands: Vec<String> = cases.iter().map(command).collect();
    let mut found = Vec::new();
    for planted in 1..=5 {
        let lines: Vec<String> = cases.iter().map(|c| ours(&c.blob, c.n_fds, c.ctrunc, planted)).collect();
        found.push(oracle.count_differences(&commands, &lines));
    }
    eprintln!("planted bugs: differences per bug: {found:?}");
    assert!(found.iter().all(|n| *n > 0), "a planted bug went unnoticed: {found:?}");
}

// ---- reading by a type string (issue #324) ----
//
// A message is built with a known signature while its read plan is
// recorded (the number of elements of each array and the contents of each
// variant, in the order the reader meets them); the message is read by
// that signature with `sd_bus_message_read()` on 263 (through the oracle's
// `read` command, which builds the va_list with libffi) and with ours, and
// the values extracted, the return code and the final read position are
// compared. `read_array`, `read_strv`, `verify_type` and the `get_arg`
// functions have their own commands and comparisons. 0 differences.

/// A little- or big-endian method call to `/a`, member `m`, with this
/// signature and body (as the library's own tests build one).
fn call(signature: &[u8], body: &[u8], big: bool) -> Vec<u8> {
    let mut w = Writer { out: Vec::new(), big, n_fds: 0, sloppy: usize::MAX };
    // Fields: path, member, signature.
    w.out.extend_from_slice(&[1, 1, b'o', 0]);
    w.string(b"/a");
    w.align(8);
    w.out.extend_from_slice(&[3, 1, b's', 0]);
    w.string(b"m");
    w.align(8);
    w.out.push(8);
    w.out.extend_from_slice(&[1, b'g', 0, signature.len() as u8]);
    w.out.extend_from_slice(signature);
    w.out.push(0);
    let fields = w.out;
    let mut m = Writer { out: Vec::new(), big, n_fds: 0, sloppy: usize::MAX };
    m.out.extend_from_slice(&[if big { b'B' } else { b'l' }, 1, 0, 1]);
    m.u32(body.len() as u32);
    m.u32(1);
    m.u32(fields.len() as u32);
    m.out.extend_from_slice(&fields);
    m.align(8);
    m.out.extend_from_slice(body);
    m.out
}

/// A random single complete type without a file descriptor (`h`), so no
/// descriptors have to be set up.
fn gen_rsingle(rng: &mut Rng, depth: usize, allow_dict: bool, out: &mut Vec<u8>) {
    const RBASIC: &[u8] = b"ybnqiuxtdsog";
    let kind = if depth == 0 { 0 } else { rng.below(11) };
    match kind {
        0..=4 => out.push(RBASIC[rng.below(RBASIC.len())]),
        5 => out.push(b'v'),
        6 | 7 => {
            out.push(b'a');
            gen_rsingle(rng, depth - 1, true, out);
        }
        8 | 9 => {
            out.push(b'(');
            for _ in 0..1 + rng.below(3) {
                gen_rsingle(rng, depth - 1, false, out);
            }
            out.push(b')');
        }
        _ => {
            if allow_dict {
                out.push(b'{');
                out.push(RBASIC[rng.below(RBASIC.len())]);
                gen_rsingle(rng, depth - 1, false, out);
                out.push(b'}');
            } else {
                out.push(b'd');
            }
        }
    }
}

const RSTRINGS: &[&[u8]] = &[b"", b"a", b"hello", b"\xe2\x82\xac"];
const RPATHS: &[&[u8]] = &[b"/", b"/a", b"/a/b_c/d1"];
const RSIGS: &[&[u8]] = &[b"", b"s", b"u", b"ai", b"(ii)", b"a{sv}"];

/// Writes a valid body for a signature while recording the read plan.
struct Plan {
    w: Writer,
    counts: Vec<u32>,
    variants: Vec<Vec<u8>>,
}

impl Plan {
    fn values(&mut self, rng: &mut Rng, sig: &[u8]) {
        let mut i = 0;
        while i < sig.len() {
            let l = bus_signature::element_length(&sig[i..]).unwrap();
            self.value(rng, &sig[i..i + l]);
            i += l;
        }
    }

    fn value(&mut self, rng: &mut Rng, t: &[u8]) {
        match t[0] {
            b'y' => self.w.out.push(rng.next() as u8),
            b'b' => self.w.u32(rng.below(2) as u32),
            b'n' | b'q' => self.w.u16(rng.next() as u16),
            b'i' | b'u' => self.w.u32(rng.next() as u32),
            b'x' | b't' | b'd' => self.w.u64(rng.next()),
            b's' => self.w.string(rng.pick::<[u8]>(RSTRINGS)),
            b'o' => self.w.string(rng.pick::<[u8]>(RPATHS)),
            b'g' => self.w.signature(rng.pick::<[u8]>(RSIGS)),
            b'a' => {
                let count = [0u32, 0, 1, 1, 2, 3][rng.below(6)];
                self.counts.push(count);
                self.w.u32(0);
                let at = self.w.out.len() - 4;
                self.w.align(bus_signature::alignment(t[1]).unwrap_or(1));
                let start = self.w.out.len();
                for _ in 0..count {
                    self.value(rng, &t[1..]);
                }
                let len = (self.w.out.len() - start) as u32;
                self.w.set_u32(at, len);
            }
            b'v' => {
                let mut inner = Vec::new();
                gen_rsingle(rng, 2, false, &mut inner);
                self.variants.push(inner.clone());
                self.w.signature(&inner);
                self.values(rng, &inner);
            }
            b'(' => {
                self.w.align(8);
                self.values(rng, &t[1..t.len() - 1]);
            }
            b'{' => {
                self.w.align(8);
                self.values(rng, &t[1..t.len() - 1]);
            }
            _ => unreachable!("{:?}", core::str::from_utf8(t)),
        }
    }
}

struct ReadCase {
    blob: Vec<u8>,
    sig: Vec<u8>,
    counts: Vec<u32>,
    variants: Vec<Vec<u8>>,
}

fn gen_read_case(rng: &mut Rng) -> ReadCase {
    let big = rng.chance(2);
    let mut sig = Vec::new();
    for _ in 0..rng.below(5) {
        let depth = 1 + rng.below(3);
        gen_rsingle(rng, depth, false, &mut sig);
    }
    let mut p = Plan { w: Writer { out: Vec::new(), big, n_fds: 0, sloppy: usize::MAX }, counts: Vec::new(), variants: Vec::new() };
    p.values(rng, &sig);
    let blob = call(&sig, &p.w.out, big);
    ReadCase { blob, sig, counts: p.counts, variants: p.variants }
}

fn is_basic_type(t: u8) -> bool {
    matches!(t, b'y' | b'b' | b'n' | b'q' | b'i' | b'u' | b'x' | b't' | b'd' | b's' | b'o' | b'g' | b'h')
}

/// The basic type of each value a read by `types` with this plan extracts,
/// in order; mirrors the oracle's `sim()` and the reader's walk.
fn arg_types(types: &[u8], counts: &[u32], variants: &[Vec<u8>]) -> Vec<u8> {
    fn walk(sig: &[u8], counts: &[u32], ci: &mut usize, variants: &[Vec<u8>], vi: &mut usize, chars: &mut Vec<u8>) {
        let mut pos = 0;
        while pos < sig.len() {
            let t = sig[pos];
            if is_basic_type(t) {
                chars.push(t);
                pos += 1;
            } else if t == b'a' {
                let k = bus_signature::element_length(&sig[pos + 1..]).unwrap();
                let cnt = counts[*ci];
                *ci += 1;
                for _ in 0..cnt {
                    walk(&sig[pos + 1..pos + 1 + k], counts, ci, variants, vi, chars);
                }
                pos += 1 + k;
            } else if t == b'v' {
                let s = variants[*vi].clone();
                *vi += 1;
                walk(&s, counts, ci, variants, vi, chars);
                pos += 1;
            } else if t == b'(' || t == b'{' {
                let k = bus_signature::element_length(&sig[pos..]).unwrap();
                walk(&sig[pos + 1..pos + k - 1], counts, ci, variants, vi, chars);
                pos += k;
            } else {
                break;
            }
        }
    }
    let mut chars = Vec::new();
    let (mut ci, mut vi) = (0, 0);
    walk(types, counts, &mut ci, variants, &mut vi, &mut chars);
    chars
}

fn rstate(m: &Message, out: &mut String) {
    write!(out, " r={} n={} e={},{}", m.rindex, m.depth(), u8::from(m.at_end(false)), u8::from(m.at_end(true))).unwrap();
}

/// The `read` command for a message read by `types` with this plan.
fn read_command(blob: &[u8], types: &[u8], counts: &[u32], variants: &[Vec<u8>]) -> String {
    let mut s = format!("read {} 0 0 {} {}", hex(blob), hex(types), counts.len());
    for c in counts {
        write!(s, " {c}").unwrap();
    }
    write!(s, " {}", variants.len()).unwrap();
    for v in variants {
        write!(s, " {}", hex(v)).unwrap();
    }
    s
}

/// Our line for the `read` command.
fn ours_read(blob: &[u8], types: &[u8], counts: &[u32], variants: &[Vec<u8>]) -> String {
    let mut m = match parse(blob.to_vec(), 0, false) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    m.rewind(true);
    let mut args = ReadArgs::new(counts.to_vec(), variants.to_vec());
    let mut out = Vec::new();
    let r = m.readv(types, &mut args, &mut out);
    let rc = code(&r, |v| *v);
    let mut s = format!("read r={rc}");
    if rc == 1 {
        let chars = arg_types(types, counts, variants);
        assert_eq!(chars.len(), out.len(), "the walk and the reader disagree on how many values");
        for (t, v) in chars.iter().zip(&out) {
            write!(s, " {}:", *t as char).unwrap();
            match (*t, v) {
                (b'y', Basic::Byte(x)) => write!(s, "{x}"),
                (b'b', Basic::Bool(x)) => write!(s, "{}", u8::from(*x)),
                (b'n' | b'q', Basic::U16(x)) => write!(s, "{x}"),
                (b'i' | b'u', Basic::U32(x)) => write!(s, "{x}"),
                (b'h', Basic::Fd(x)) => write!(s, "{x}"),
                (b'x' | b't' | b'd', Basic::U64(x)) => write!(s, "{x:x}"),
                (b's' | b'o' | b'g', Basic::Str(sp)) => write!(s, "{}", hex(m.body_span(*sp))),
                _ => write!(s, "?"),
            }
            .unwrap();
        }
    }
    rstate(&m, &mut s);
    s
}

#[test]
fn matches_upstream_on_reads_by_a_type_string() {
    let Some(oracle) = BusOracle::from_env(8000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0010);
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    for _ in 0..oracle.cases {
        let c = gen_read_case(&mut rng);
        // The whole message, read by its own signature.
        commands.push(read_command(&c.blob, &c.sig, &c.counts, &c.variants));
        ours.push(ours_read(&c.blob, &c.sig, &c.counts, &c.variants));
        // One basic type too many: the read runs off the end (ENXIO).
        // (A basic consumes no count or variant, so the plan still walks.)
        let mut extra = c.sig.clone();
        extra.push(b"ybnqiuxtds"[rng.below(10)]);
        commands.push(read_command(&c.blob, &extra, &c.counts, &c.variants));
        ours.push(ours_read(&c.blob, &extra, &c.counts, &c.variants));
        // A basic type that does not match the one on the wire: the read
        // stops there with ENXIO. The type string stays the same shape, so
        // the plan is still consistent with it.
        if let Some(pos) = c.sig.iter().position(|t| matches!(t, b'y' | b'b' | b'n' | b'q' | b'i' | b'u' | b'x' | b't' | b'd' | b's' | b'o' | b'g')) {
            let mut wrong = c.sig.clone();
            wrong[pos] = if wrong[pos] == b'u' { b's' } else { b'u' };
            commands.push(read_command(&c.blob, &wrong, &c.counts, &c.variants));
            ours.push(ours_read(&c.blob, &wrong, &c.counts, &c.variants));
        }
        // An empty type string reads nothing.
        if rng.chance(4) {
            commands.push(read_command(&c.blob, b"", &[], &[]));
            ours.push(ours_read(&c.blob, b"", &[], &[]));
        }
    }
    eprintln!("reads by a type string: {} commands", commands.len());
    oracle.compare("reads by a type string", &commands, &ours);
}

// ---- read_array, read_strv, verify_type, get_arg ----

const TRIVIAL: &[u8] = b"ybnqiuxtd";

fn ours_readarray(blob: &[u8], t: u8) -> String {
    let mut m = match parse(blob.to_vec(), 0, false) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    m.rewind(true);
    let r = m.read_array(t);
    let rc = code(&r, |v| if v.is_some() { 1 } else { 0 });
    let mut s = format!("readarray r={rc}");
    if let Ok(Some((sp, sz))) = &r {
        write!(s, " sz={sz} {}", if *sz == 0 { "-".to_owned() } else { hex(m.body_span(*sp)) }).unwrap();
    }
    rstate(&m, &mut s);
    s
}

fn ours_readstrv(blob: &[u8]) -> String {
    let mut m = match parse(blob.to_vec(), 0, false) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    m.rewind(true);
    let r = m.read_strv();
    let rc = code(&r, |v| if v.is_some() { 1 } else { 0 });
    let mut s = format!("readstrv r={rc}");
    if let Ok(Some(v)) = &r {
        for sp in v {
            write!(s, " {}", hex(m.body_span(*sp))).unwrap();
        }
    }
    rstate(&m, &mut s);
    s
}

fn ours_verify(blob: &[u8], t: u8, contents: Option<&[u8]>) -> String {
    let mut m = match parse(blob.to_vec(), 0, false) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    m.rewind(true);
    format!("verify r={}", code(&m.verify_type(t, contents), |v| *v))
}

fn ours_arg(blob: &[u8], i: usize, strv: bool) -> String {
    let mut m = match parse(blob.to_vec(), 0, false) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    let mut s;
    if strv {
        let r = m.get_arg_strv(i);
        s = format!("arg r={}", code(&r, |v| if v.is_some() { 1 } else { 0 }));
        if let Ok(Some(v)) = &r {
            for sp in v {
                write!(s, " {}", hex(m.body_span(*sp))).unwrap();
            }
        }
    } else {
        let r = m.get_arg(i);
        s = format!("arg r={}", code(&r, |v| if v.is_some() { 1 } else { 0 }));
        if let Ok(Some(sp)) = &r {
            write!(s, " {}", hex(m.body_span(*sp))).unwrap();
        }
    }
    s
}

#[test]
fn matches_upstream_on_read_array_strv_verify_arg() {
    let Some(oracle) = BusOracle::from_env(8000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0011);
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    for _ in 0..oracle.cases {
        let c = gen_read_case(&mut rng);

        // read_array of every trivial type, plus a container type (EINVAL)
        // and, for a big-endian message, EOPNOTSUPP.
        for &t in TRIVIAL.iter().chain(b"asv") {
            commands.push(format!("readarray {} 0 0 {}", hex(&c.blob), t as char));
            ours.push(ours_readarray(&c.blob, t));
        }

        // read_strv and the first argument.
        commands.push(format!("readstrv {} 0 0", hex(&c.blob)));
        ours.push(ours_readstrv(&c.blob));
        for i in [0usize, 1, 2] {
            commands.push(format!("arg {} 0 0 {i} s", hex(&c.blob)));
            ours.push(ours_arg(&c.blob, i, false));
            commands.push(format!("arg {} 0 0 {i} v", hex(&c.blob)));
            ours.push(ours_arg(&c.blob, i, true));
        }

        // verify_type with the first type, a mismatch, a container with
        // contents, and the invalid-argument combinations.
        let first = c.sig.first().copied().unwrap_or(0);
        for (t, contents) in [
            (first, None),
            (b'u', None),
            (b'a', Some(&b"s"[..])),
            (0u8, None),
            (b'y', Some(&b"s"[..])),
            (b'z', None),
        ] {
            let ct = contents.map_or("-".to_owned(), hex);
            let tt = if t == 0 { "-".to_owned() } else { (t as char).to_string() };
            commands.push(format!("verify {} 0 0 {tt} {ct}", hex(&c.blob)));
            ours.push(ours_verify(&c.blob, t, contents));
        }
    }

    // A few arrays of a single trivial type, where read_array does its work.
    for _ in 0..oracle.cases / 4 {
        let big = rng.chance(2);
        let t = TRIVIAL[rng.below(TRIVIAL.len())];
        let sig = [b'a', t];
        let mut p = Plan { w: Writer { out: Vec::new(), big, n_fds: 0, sloppy: usize::MAX }, counts: Vec::new(), variants: Vec::new() };
        p.values(&mut rng, &sig);
        let blob = call(&sig, &p.w.out, big);
        commands.push(format!("readarray {} 0 0 {}", hex(&blob), t as char));
        ours.push(ours_readarray(&blob, t));
        commands.push(format!("readstrv {} 0 0", hex(&blob)));
        ours.push(ours_readstrv(&blob));
    }

    // Arrays of strings, for read_strv and get_arg_strv.
    for _ in 0..oracle.cases / 4 {
        let big = rng.chance(2);
        let elem = *rng.pick::<u8>(&[&b's', &b'o', &b'g']);
        let sig = [b'a', elem];
        let mut p = Plan { w: Writer { out: Vec::new(), big, n_fds: 0, sloppy: usize::MAX }, counts: Vec::new(), variants: Vec::new() };
        p.values(&mut rng, &sig);
        let blob = call(&sig, &p.w.out, big);
        commands.push(format!("readstrv {} 0 0", hex(&blob)));
        ours.push(ours_readstrv(&blob));
        commands.push(format!("arg {} 0 0 0 v", hex(&blob)));
        ours.push(ours_arg(&blob, 0, true));
    }

    eprintln!("read_array/strv/verify/arg: {} commands", commands.len());
    oracle.compare("read_array/strv/verify/arg", &commands, &ours);
}
