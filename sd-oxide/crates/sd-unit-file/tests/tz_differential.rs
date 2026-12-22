// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the port of glibc's local time
//! (`sd_verified::tz`, `sd_unit_file::localtime`) against the C library
//! itself: `tzset()`, `localtime_r()`, `gmtime_r()`, `mktime()` and
//! `timegm()`, called through `tools/oracle/time-oracle.c`.
//!
//! The C library keeps state between calls, so a case is a session: one
//! process, one sequence of calls, and every answer of it compared,
//! `tzname[]` after each call included. Zones are the files of
//! `/usr/share/zoneinfo`, POSIX `TZ` strings with and without rules,
//! strings that are neither, and generated zone files (versions 1 and 2,
//! with leap seconds, with and without a `TZ` string at the end, and some
//! damaged: cut short, with a bit changed, with an abbreviation that runs
//! on into what follows, with counts below zero in the first header).
//! Times
//! lie around the zone's transitions, around the changes of its rules,
//! and anywhere; the fields given to `mktime()` are those of such a time,
//! moved, and with every `tm_isdst`.
//!
//! A session ends early where glibc's behaviour is undefined
//! ([`Undefined`]); what is counted as compared are the calls before that,
//! and the sessions that ended so are printed by cause.
//!
//! Environment:
//! - `SD_ORACLE_TIME`: the oracle binary, built with
//!   `tools/oracle/build-time-oracle.sh`. When it is unset the test builds
//!   one from the v263 build `SD_ORACLE_LIBSYSTEMD` names, and is skipped
//!   when that is unset too.
//! - `SD_ORACLE_CASES`: sessions (default 3000), of 40 calls each.
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{built_oracle, Rng};
use sd_unit_file::localtime::Clock;
use sd_verified::civil::Tm;
use sd_verified::tz::{LocalTm, Undefined};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

fn hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".to_owned();
    }
    b.iter().fold(String::new(), |mut s, c| {
        let _ = write!(s, "{c:02x}");
        s
    })
}

#[derive(Clone, Debug)]
enum Call {
    Tzset(Option<Vec<u8>>),
    Localtime(i64),
    Gmtime(i64),
    Mktime([i32; 7]),
    Timegm([i32; 7]),
}

/// What a test may plant in our answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bug {
    /// `mktime()` starts from offset 0 every time.
    ForgetOffset,
    /// `tm_isdst` of the request is taken as -1.
    IgnoreIsdst,
    /// The `TZ` string at the end of a zone file is not used.
    NoFooter,
    /// `tzname[]` is not changed by `localtime_r()`.
    StaleTzname,
    /// Leap seconds are not applied.
    NoLeaps,
}

impl Call {
    fn line(&self) -> String {
        match self {
            Call::Tzset(None) => "Z !\n".to_owned(),
            Call::Tzset(Some(z)) => format!("Z {}\n", hex(z)),
            Call::Localtime(t) => format!("L {t}\n"),
            Call::Gmtime(t) => format!("G {t}\n"),
            Call::Mktime(f) => format!("M {} {} {} {} {} {} {}\n", f[0], f[1], f[2], f[3], f[4], f[5], f[6]),
            Call::Timegm(f) => format!("K {} {} {} {} {} {} {}\n", f[0], f[1], f[2], f[3], f[4], f[5], f[6]),
        }
    }
}

fn names(c: &Clock) -> String {
    format!(" {} {}", hex(&c.tz.tzname0), hex(&c.tz.tzname1))
}

fn fields(l: &LocalTm) -> String {
    let t = &l.tm;
    format!(
        " {} {} {} {} {} {} {} {} {} {} {}",
        t.year,
        t.mon,
        t.mday,
        t.hour,
        t.min,
        t.sec,
        t.wday,
        l.yday,
        t.isdst,
        l.gmtoff,
        hex(&l.zone)
    )
}

fn tm_of(f: &[i32; 7]) -> Tm {
    Tm { year: f[0], mon: f[1], mday: f[2], hour: f[3], min: f[4], sec: f[5], wday: 0, isdst: f[6] }
}

/// Our answer to a call, in the oracle's format.
fn answer(c: &mut Clock, call: &Call, bug: Option<Bug>) -> String {
    let before = (c.tz.tzname0.clone(), c.tz.tzname1.clone());
    let saved_leaps = if bug == Some(Bug::NoLeaps) { Some(std::mem::take(&mut c.tz.leaps)) } else { None };
    let saved_spec = if bug == Some(Bug::NoFooter) { Some(c.tz.tzspec.take()) } else { None };
    if bug == Some(Bug::ForgetOffset) {
        c.tz.localtime_offset = 0;
    }
    let out = match call {
        Call::Tzset(z) => {
            if let Some(l) = saved_leaps.clone() {
                c.tz.leaps = l;
            }
            if let Some(s) = saved_spec.clone() {
                c.tz.tzspec = s;
            }
            c.setenv_tzset(z.as_deref());
            return format!("ok{}", names(c));
        }
        Call::Localtime(t) => match c.localtime(*t) {
            Some(l) => format!("ok{}", fields(&l)),
            None => return "null".to_owned(),
        },
        Call::Gmtime(t) => match c.gmtime(*t) {
            Some(l) => format!("ok{}", fields(&l)),
            None => return "null".to_owned(),
        },
        Call::Mktime(f) => {
            let mut tm = tm_of(f);
            if bug == Some(Bug::IgnoreIsdst) {
                tm.isdst = -1;
            }
            match c.mktime(&tm) {
                Some((t, l)) => format!("ok {t}{}", fields(&l)),
                None => return format!("err {}", f[6]),
            }
        }
        Call::Timegm(f) => match c.timegm(&tm_of(f)) {
            Some((t, l)) => format!("ok {t}{}", fields(&l)),
            None => return "err 0".to_owned(),
        },
    };
    if let Some(l) = saved_leaps {
        c.tz.leaps = l;
    }
    if let Some(s) = saved_spec {
        c.tz.tzspec = s;
    }
    if bug == Some(Bug::StaleTzname) {
        c.tz.tzname0 = before.0;
        c.tz.tzname1 = before.1;
    }
    format!("{out}{}", names(c))
}

// ---------------------------------------------------------------------------
// Zones

fn walk(dir: &Path, prefix: &str, out: &mut Vec<String>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let name = e.file_name().to_string_lossy().into_owned();
        let rel = if prefix.is_empty() { name.clone() } else { format!("{prefix}/{name}") };
        let Ok(ft) = e.metadata() else { continue };
        if ft.is_dir() {
            walk(&e.path(), &rel, out);
        } else {
            out.push(rel);
        }
    }
}

fn be32(v: i32, out: &mut Vec<u8>) {
    out.extend_from_slice(&v.to_be_bytes());
}

/// A zone file: version 1, or version 2 with the same data again in 64
/// bits and a `TZ` string. `damaged` is for damage glibc puts up with.
fn zone_file(rng: &mut Rng, with_leaps: bool, damaged: bool) -> Vec<u8> {
    let ntypes = 1 + rng.below(4);
    let nabbr = 1 + rng.below(3);
    let mut chars = Vec::new();
    let mut abbr_at = Vec::new();
    for i in 0..nabbr {
        abbr_at.push(chars.len() as u8);
        let n = if rng.below(8) == 0 { 0 } else { 3 + rng.below(3) };
        for k in 0..n {
            chars.push(b'A' + ((i * 7 + k * 3 + rng.below(3)) % 26) as u8);
        }
        chars.push(0);
    }
    if damaged && rng.below(3) == 0 {
        // No NUL at the end of the last abbreviation.
        chars.pop();
    } else if damaged && rng.below(2) == 0 {
        // An index right behind the abbreviations, which glibc takes.
        let last = abbr_at.len() - 1;
        abbr_at[last] = chars.len() as u8;
    }
    let types: Vec<(i32, u8, u8)> = (0..ntypes)
        .map(|_| {
            let off = match rng.below(6) {
                0 => 0,
                1 => 3600 * (rng.below(27) as i32 - 13),
                2 => 900 * (rng.below(100) as i32 - 50),
                3 => rng.below(200_000) as i32 - 100_000,
                _ => 1800 * (rng.below(48) as i32 - 24),
            };
            (off, (rng.below(3) == 0) as u8, abbr_at[rng.below(nabbr)])
        })
        .collect();
    let ntrans = match rng.below(5) {
        0 => 0,
        1 => 1,
        2 => 2 + rng.below(4),
        _ => 5 + rng.below(60),
    };
    let mut t: i64 = match rng.below(3) {
        0 => -2_000_000_000 + rng.below(1_000_000_000) as i64,
        1 => rng.below(1_000_000_000) as i64,
        _ => -100_000_000 + rng.below(200_000_000) as i64,
    };
    let mut trans: Vec<(i64, u8)> = Vec::new();
    for _ in 0..ntrans {
        trans.push((t, rng.below(ntypes) as u8));
        t += match rng.below(5) {
            0 => 1 + rng.below(7200) as i64,
            1 => 601_200,
            2 => 15_778_476 + rng.below(100) as i64 - 50,
            _ => 1_000_000 + rng.below(40_000_000) as i64,
        };
    }
    let mut leaps: Vec<(i64, i32)> = Vec::new();
    if with_leaps {
        let mut lt = trans.first().map_or(0, |x| x.0) + rng.below(50_000_000) as i64;
        let mut corr = 0;
        for _ in 0..1 + rng.below(5) {
            corr += if rng.below(6) == 0 { -1 } else { 1 };
            leaps.push((lt + i64::from(corr.max(0)) - 1, corr));
            lt += 10_000_000 + rng.below(60_000_000) as i64;
        }
    }
    let nisstd = if rng.below(2) == 0 { 0 } else { ntypes };
    let nisgmt = if rng.below(2) == 0 { 0 } else { ntypes };
    let v2 = rng.below(5) != 0;
    let block = |wide: bool, version: u8, rng: &mut Rng| {
        let mut o = Vec::new();
        o.extend_from_slice(b"TZif");
        o.push(version);
        o.extend_from_slice(&[0; 15]);
        be32(nisgmt as i32, &mut o);
        be32(nisstd as i32, &mut o);
        be32(leaps.len() as i32, &mut o);
        be32(trans.len() as i32, &mut o);
        be32(ntypes as i32, &mut o);
        be32(chars.len() as i32, &mut o);
        for (t, _) in &trans {
            if wide {
                o.extend_from_slice(&t.to_be_bytes());
            } else {
                be32(*t as i32, &mut o);
            }
        }
        for (_, i) in &trans {
            o.push(*i);
        }
        for (off, dst, idx) in &types {
            be32(*off, &mut o);
            o.push(*dst);
            o.push(*idx);
        }
        o.extend_from_slice(&chars);
        for (t, c) in &leaps {
            if wide {
                o.extend_from_slice(&t.to_be_bytes());
            } else {
                be32(*t as i32, &mut o);
            }
            be32(*c, &mut o);
        }
        for _ in 0..nisstd {
            o.push(rng.below(2) as u8);
        }
        for _ in 0..nisgmt {
            o.push(rng.below(2) as u8);
        }
        o
    };
    let mut f = block(false, if v2 { b'2' } else { 0 }, rng);
    if damaged && rng.below(2) == 0 {
        // The first header of version 2 says only how much to skip: one
        // count far below zero, and another that makes up for it, most
        // of the time.
        let (at, size) = *rng.pick(&[&(28usize, 8i32), &(32, 5), &(36, 6)]);
        let k = 1 + rng.below(1000) as i32;
        let add = |f: &mut Vec<u8>, at: usize, d: i32| {
            let v = i32::from_be_bytes([f[at], f[at + 1], f[at + 2], f[at + 3]]) + d;
            f[at..at + 4].copy_from_slice(&v.to_be_bytes());
        };
        add(&mut f, at, -k);
        add(&mut f, 40, k * size - if rng.below(8) == 0 { rng.below(200) as i32 } else { 0 });
    }
    if v2 {
        f.extend(block(true, b'2', rng));
        f.push(b'\n');
        if rng.below(4) != 0 {
            f.extend(posix_string(rng, false));
        }
        f.push(b'\n');
    }
    match rng.below(30) {
        0 => f.truncate(rng.below(f.len())),
        1 => {
            let i = rng.below(f.len());
            f[i] ^= 1 << rng.below(8);
        }
        _ => {}
    }
    f
}

fn posix_name(rng: &mut Rng) -> Vec<u8> {
    let mut n = Vec::new();
    if rng.below(4) == 0 {
        n.push(b'<');
        for _ in 0..3 + rng.below(3) {
            n.push(*rng.pick(&[&b'+', &b'-', &b'0', &b'5', &b'a', &b'Z', &b'q']));
        }
        n.push(b'>');
    } else {
        for _ in 0..3 + rng.below(3) {
            n.push(b'A' + rng.below(26) as u8);
        }
    }
    n
}

fn posix_offset(rng: &mut Rng) -> String {
    let sign = *rng.pick(&[&"", &"", &"-", &"+"]);
    match rng.below(6) {
        0 => format!("{sign}{}", rng.below(25)),
        1 => format!("{sign}{}:{:02}", rng.below(15), 15 * rng.below(4)),
        2 => format!("{sign}{}:{}:{}", rng.below(30), rng.below(70), rng.below(70)),
        3 => format!("{sign}{:02}", rng.below(13)),
        _ => format!("{sign}{}", rng.below(13)),
    }
}

fn posix_rule(rng: &mut Rng) -> String {
    let mut r = match rng.below(8) {
        0 => format!("J{}", 1 + rng.below(365)),
        1 => format!("{}", rng.below(366)),
        _ => format!("M{}.{}.{}", 1 + rng.below(12), 1 + rng.below(5), rng.below(7)),
    };
    match rng.below(5) {
        0 => {
            let _ = write!(r, "/{}", rng.below(27));
        }
        1 => {
            let _ = write!(r, "/{}:{:02}:{:02}", rng.below(24), rng.below(60), rng.below(60));
        }
        2 => {
            let _ = write!(r, "/-{}", rng.below(170));
        }
        _ => {}
    }
    r
}

/// A POSIX `TZ` string. One for the end of a zone file has rules
/// whenever it names daylight saving time.
fn posix_string(rng: &mut Rng, may_lack_rules: bool) -> Vec<u8> {
    let mut s = posix_name(rng);
    s.extend(posix_offset(rng).bytes());
    if rng.below(4) == 0 {
        return s;
    }
    s.extend(posix_name(rng));
    if rng.below(3) == 0 {
        s.extend(posix_offset(rng).bytes());
    }
    if may_lack_rules && rng.below(4) == 0 {
        if rng.below(4) == 0 {
            s.push(b',');
        }
        return s;
    }
    s.push(b',');
    s.extend(posix_rule(rng).bytes());
    s.push(b',');
    s.extend(posix_rule(rng).bytes());
    s
}

struct Zones {
    system: Vec<String>,
    files: Vec<String>,
}

fn zone(rng: &mut Rng, zones: &Zones) -> Option<Vec<u8>> {
    match rng.below(20) {
        0 => None,
        1 => Some(Vec::new()),
        2 => Some(rng.pick(&[&b":"[..], b"UTC", b":UTC", b"Universal", b"/etc/localtime", b"nonsense", b"X", b"EST5EDT", b"<+03>-3", b"/usr/share/zoneinfo", b"posixrules", b"UTC0", b"GMT+5", b"Etc/GMT+5"]).to_vec()),
        3..=5 => Some(posix_string(rng, true)),
        6 => {
            // a string with something wrong in it
            let mut s = posix_string(rng, true);
            let extra = *rng.pick(&[&&b"M13.1.0"[..], &&b",M3.6.0,M10.1.0"[..], &&b"/"[..], &&b" 5"[..], &&b",J0"[..], &&b",400"[..], &&b"-"[..], &&b",M3"[..], &&b":"[..]]);
            let at = rng.below(s.len() + 1);
            s.splice(at..at, extra.iter().copied());
            Some(s)
        }
        7..=11 if !zones.files.is_empty() => Some(zones.files[rng.below(zones.files.len())].clone().into_bytes()),
        _ => {
            let z = &zones.system[rng.below(zones.system.len())];
            Some(if rng.below(6) == 0 { format!(":{z}") } else { z.clone() }.into_bytes())
        }
    }
}

/// A time worth asking about in the zone that is loaded.
fn time(rng: &mut Rng, c: &Clock) -> i64 {
    let mut c = c.clone();
    let _ = c.state();
    let c = &c;
    let near = |rng: &mut Rng, t: i64| match rng.below(4) {
        0 => t + rng.below(5) as i64 - 2,
        1 => t + rng.below(14_401) as i64 - 7_200,
        2 => t + rng.below(200_001) as i64 - 100_000,
        _ => t + rng.below(40_000_001) as i64 - 20_000_000,
    };
    let z = &c.tz;
    match rng.below(12) {
        0..=3 if z.use_tzfile && !z.transitions.is_empty() => {
            let t = z.transitions[rng.below(z.transitions.len())];
            near(rng, t)
        }
        4 if z.use_tzfile && !z.transitions.is_empty() => {
            // past the last transition: the TZ string of the file
            let last = z.transitions[z.transitions.len() - 1];
            last + rng.below(3_000_000_000) as i64
        }
        5 if z.use_tzfile && !z.leaps.is_empty() => {
            let t = z.leaps[rng.below(z.leaps.len())].transition;
            t + rng.below(7) as i64 - 3
        }
        6 | 7 => {
            // the changes of a rule fall into March to November
            let year = 1971 + rng.below(130) as i64;
            let t = (year - 1970) * 31_556_952 + rng.below(31_556_952) as i64;
            if z.rule0.computed_for > 0 && rng.below(2) == 0 {
                let change = if rng.below(2) == 0 { z.rule0.change } else { z.rule1.change };
                near(rng, change)
            } else {
                t
            }
        }
        8 if rng.below(8) == 0 => *rng.pick(&[&i64::MAX, &i64::MIN, &67_767_976_233_532_799, &67_767_976_233_532_800, &-67_768_040_609_740_800, &-67_768_040_609_740_801]),
        8 => *rng.pick(&[&0, &-1, &1, &253_402_300_799, &2_147_483_647, &-2_147_483_648, &185_000_000_000_000, &-185_000_000_000_000]),
        9 if rng.below(8) == 0 => (rng.next() as i64) >> rng.below(40),
        // up to the year 5 800 000 or so
        9 => (rng.next() as i64) % 183_000_000_000_000,
        _ => rng.below(4_102_444_800) as i64 - 300_000_000,
    }
}

fn session(rng: &mut Rng, zones: &Zones, calls: usize) -> (Option<Vec<u8>>, Vec<Call>) {
    let first = zone(rng, zones);
    // Generating needs the zone that is loaded, so follow along.
    let mut c = Clock::new(first.as_deref(), None);
    let mut out = Vec::new();
    for _ in 0..calls {
        let call = match rng.below(20) {
            0 => Call::Tzset(zone(rng, zones)),
            1 => Call::Tzset(c.env().map(<[u8]>::to_vec)),
            2..=6 => Call::Localtime(time(rng, &c)),
            7 => Call::Gmtime(time(rng, &c)),
            8 => {
                let t = time(rng, &c);
                let f = match c.clone().gmtime(t) {
                    Some(l) => [l.tm.year, l.tm.mon, l.tm.mday, l.tm.hour, l.tm.min, l.tm.sec, rng.below(3) as i32 - 1],
                    None => [i32::MAX, 11, 31, 23, 59, 59, 0],
                };
                Call::Timegm(f)
            }
            _ => {
                let t = time(rng, &c);
                let mut f = match c.clone().localtime(t) {
                    Some(l) => [l.tm.year, l.tm.mon, l.tm.mday, l.tm.hour, l.tm.min, l.tm.sec, l.tm.isdst],
                    None => [*rng.pick(&[&i32::MAX, &i32::MIN, &2_147_481_747, &5_000_000, &-5_000_000]), 0, 1, 0, 0, 0, -1],
                };
                f[6] = match rng.below(8) {
                    0 => 0,
                    1 => 1,
                    2 => *rng.pick(&[&2, &-2, &i32::MAX, &i32::MIN]),
                    3 => f[6],
                    _ => -1,
                };
                match rng.below(10) {
                    0 => f[3] += rng.below(5) as i32 - 2,
                    1 => f[4] += rng.below(241) as i32 - 120,
                    2 => f[5] += rng.below(7201) as i32 - 3600,
                    3 => f[1] += rng.below(49) as i32 - 24,
                    4 => f[2] += rng.below(801) as i32 - 400,
                    5 => {
                        let k = rng.below(6);
                        f[k] = *rng.pick(&[&-1, &0, &60, &1_000_000, &-1_000_000, &-1, &0, &60, &i32::MAX, &i32::MIN]);
                    }
                    6 => f[5] = 60,
                    _ => {}
                }
                Call::Mktime(f)
            }
        };
        let _ = answer(&mut c, &call, None);
        out.push(call);
    }
    (first, out)
}

fn run_oracle(bin: &str, first: &Option<Vec<u8>>, calls: &[Call]) -> Vec<String> {
    use std::os::unix::ffi::OsStrExt;
    let mut cmd = Command::new(bin);
    cmd.env_remove("TZ").env_remove("TZDIR").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
    if let Some(z) = first {
        cmd.env("TZ", std::ffi::OsStr::from_bytes(z));
    }
    let mut child = cmd.spawn().unwrap_or_else(|e| panic!("cannot run oracle {bin}: {e}"));
    let input: String = calls.iter().map(Call::line).collect();
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    String::from_utf8_lossy(&out.stdout).lines().map(str::to_owned).collect()
}

/// The first call of the session whose answer differs, if any, how many
/// calls were compared, and what ended the session early, if anything did.
fn compare(bin: &str, first: &Option<Vec<u8>>, calls: &[Call], bug: Option<Bug>) -> (Option<String>, usize, Option<Undefined>) {
    let theirs = run_oracle(bin, first, calls);
    let mut c = Clock::new(first.as_deref(), None);
    for (i, call) in calls.iter().enumerate() {
        let ours = answer(&mut c, call, bug);
        if c.unsupported().is_some() {
            return (None, i, c.unsupported());
        }
        let Some(want) = theirs.get(i) else {
            return (Some(format!("TZ={first:?} call {i} {call:?}: the oracle stopped; ours {ours}")), i, None);
        };
        if *want != ours {
            let history: Vec<String> = calls[..i].iter().rev().take(4).rev().map(|c| c.line().trim().to_owned()).collect();
            return (
                Some(format!(
                    "TZ={:?} call {i} {}\n  upstream: {want}\n  ours:     {ours}\n  before: {history:?}",
                    first.as_ref().map(|z| String::from_utf8_lossy(z).into_owned()),
                    call.line().trim()
                )),
                i,
                None,
            );
        }
    }
    (None, calls.len(), None)
}

fn setup(seed: u64) -> Option<(String, Zones, std::path::PathBuf)> {
    let bin = built_oracle("time-oracle", "SD_ORACLE_TIME")?.to_string_lossy().into_owned();
    let mut system = Vec::new();
    walk(Path::new("/usr/share/zoneinfo"), "", &mut system);
    system.retain(|z| !z.ends_with(".tab") && !z.ends_with(".list") && !z.ends_with(".zi") && !z.contains("leap"));
    system.sort();
    assert!(system.len() > 100, "no time zone files in /usr/share/zoneinfo");
    let dir = std::env::temp_dir().join(format!("sd-oxide-tz-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut rng = Rng(seed ^ 0x7a6f_6e65);
    let mut files = Vec::new();
    for i in 0..360 {
        let p = dir.join(format!("zone{i}"));
        std::fs::write(&p, zone_file(&mut rng, i % 3 == 0, i >= 300)).unwrap();
        files.push(p.to_string_lossy().into_owned());
    }
    Some((bin, Zones { system, files }, dir))
}

#[test]
fn local_time_matches_glibc() {
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
    let Some((bin, zones, dir)) = setup(seed) else { return };
    let mut rng = Rng(seed);
    let sessions: Vec<(Option<Vec<u8>>, Vec<Call>)> = (0..cases).map(|_| session(&mut rng, &zones, 40)).collect();
    let results: Vec<(Option<String>, usize, Option<Undefined>)> = {
        let work: Vec<usize> = (0..sessions.len()).collect();
        let r = std::sync::Mutex::new(vec![(None, 0, None); sessions.len()]);
        common::parallel(&work, |&i| {
            let res = compare(&bin, &sessions[i].0, &sessions[i].1, None);
            r.lock().unwrap()[i] = res;
            None
        });
        r.into_inner().unwrap()
    };
    let _ = std::fs::remove_dir_all(&dir);
    let calls: usize = results.iter().map(|r| r.1).sum();
    let mut causes: BTreeMap<String, usize> = BTreeMap::new();
    for cause in results.iter().filter_map(|r| r.2) {
        *causes.entry(format!("{cause:?}")).or_default() += 1;
    }
    let undefined: usize = causes.values().sum();
    let causes: Vec<String> = causes.iter().map(|(cause, n)| format!("{cause} {n}")).collect();
    let failures: Vec<String> = results.into_iter().filter_map(|r| r.0).collect();
    eprintln!("local time: {cases} sessions, {undefined} of them cut short at a state glibc leaves undefined ({})", causes.join(", "));
    common::report("cases", calls, &failures, "glibc");
}

#[test]
fn planted_bugs_are_noticed() {
    let seed = 0x0b0c_5eed;
    let Some((bin, zones, dir)) = setup(seed) else { return };
    let mut rng = Rng(seed);
    let sessions: Vec<(Option<Vec<u8>>, Vec<Call>)> = (0..1500).map(|_| session(&mut rng, &zones, 40)).collect();
    let mut summary = Vec::new();
    for bug in [Bug::ForgetOffset, Bug::IgnoreIsdst, Bug::NoFooter, Bug::StaleTzname, Bug::NoLeaps] {
        let work: Vec<usize> = (0..sessions.len()).collect();
        let found = common::parallel(&work, |&i| compare(&bin, &sessions[i].0, &sessions[i].1, Some(bug)).0);
        assert!(!found.is_empty(), "the planted bug {bug:?} was not noticed");
        summary.push(format!("{bug:?} {}", found.len()));
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!("planted bugs: sessions that differ per bug: {}", summary.join(", "));
}
