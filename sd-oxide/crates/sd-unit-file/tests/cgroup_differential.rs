// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the cgroup path helpers: generated names, paths
//! and specifications go through the string functions of upstream's
//! `src/basic/cgroup-util.c`, linked from a systemd v263 build
//! (`tools/oracle/cgroup-oracle.c`), and through `sd_unit_file::cgroup`.
//! Return values and every string given back must match.
//!
//! `planted_bugs_are_noticed` runs the comparison with our result changed
//! in one way at a time, and fails unless each change shows up.
//!
//! Environment:
//! - `SD_ORACLE_CGROUP`: the oracle binary, built with
//!   `tools/oracle/build-cgroup-oracle.sh`. The test is skipped when it is
//!   unset.
//! - `SD_ORACLE_CASES`: cases (default 200000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{report, Rng};
use sd_unit_file::cgroup;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

/// A string argument; `None` is `NULL`.
type Arg = Option<Vec<u8>>;

struct Case {
    cmd: char,
    a: Arg,
    b: Arg,
    /// The table of `t` and `T`.
    kind: char,
    num: u32,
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

fn arg(a: &Arg) -> String {
    a.as_deref().map_or_else(|| "N".to_owned(), hex)
}

/// A bug to put into our answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Bug {
    /// Names are not escaped.
    NoEscape,
    /// The functions for a user manager's paths answer as those for the
    /// system manager's.
    UserAsSystem,
    /// No subgroup behind a unit.
    NoSubgroup,
    /// `-EINVAL` where `-ENXIO` is due.
    Errno,
    /// A path is never below the root.
    NoShift,
    /// The mask of the controller before.
    MaskShift,
    /// The reserved user IDs pass.
    Uid,
    /// A session ID may hold anything.
    Session,
}

const BUGS: &[Bug] = &[
    Bug::NoEscape,
    Bug::UserAsSystem,
    Bug::NoSubgroup,
    Bug::Errno,
    Bug::NoShift,
    Bug::MaskShift,
    Bug::Uid,
    Bug::Session,
];

fn one(r: Result<Vec<u8>, i32>) -> String {
    match r {
        Ok(s) => format!("0 {}", hex(&s)),
        Err(e) => format!("-{e}"),
    }
}

fn full(r: Result<cgroup::UnitFull, i32>, bug: Option<Bug>) -> String {
    match r {
        Ok(f) => {
            let sub = if bug == Some(Bug::NoSubgroup) { None } else { f.subgroup };
            format!("0 {} {}", hex(&f.unit), arg(&sub))
        }
        Err(e) => format!("-{e}"),
    }
}

fn index(r: Option<usize>) -> String {
    r.map_or_else(|| "-22".to_owned(), |i| i.to_string())
}

impl Case {
    fn line(&self) -> String {
        match self.cmd {
            'M' => format!("M {}\n", self.num),
            't' => format!("t {} {}\n", self.kind, self.num),
            'T' => format!("T {} {}\n", self.kind, arg(&self.a)),
            'g' | 'h' => format!("{} {} {}\n", self.cmd, arg(&self.a), arg(&self.b)),
            c => format!("{c} {}\n", arg(&self.a)),
        }
    }

    /// Our answer, in the oracle's output format.
    fn ours(&self, bug: Option<Bug>) -> String {
        let a = self.a.as_deref().unwrap_or_default();
        let b = self.b.as_deref().unwrap_or_default();
        let user = bug != Some(Bug::UserAsSystem);
        let out = match self.cmd {
            'e' => one(cgroup::escape(a)),
            'n' => u8::from(cgroup::needs_escape(a)).to_string(),
            'u' => cgroup::unescape(a).to_string(),
            's' => one(cgroup::slice_to_path(a)),
            'g' => one(Ok(cgroup::get_path(a, b))),
            'c' => match cgroup::split_spec(a) {
                Ok(s) => format!("0 {} {}", arg(&s.controller), arg(&s.path)),
                Err(e) => format!("-{e}"),
            },
            'h' => format!("0 {}", if bug == Some(Bug::NoShift) { 0 } else { cgroup::shift_path(a, b) }),
            'd' => one(cgroup::path_decode_unit(a)),
            'U' => full(cgroup::path_get_unit_full(a), bug),
            'V' if user => full(cgroup::path_get_user_unit_full(a), bug),
            'V' => full(cgroup::path_get_unit_full(a), bug),
            'q' => one(cgroup::path_get_unit_full(a).map(|f| f.unit)),
            'Q' if user => one(cgroup::path_get_user_unit_full(a).map(|f| f.unit)),
            'Q' => one(cgroup::path_get_unit_full(a).map(|f| f.unit)),
            'p' => one(cgroup::path_get_unit_path(a)),
            'P' if user => one(cgroup::path_get_user_unit_path(a)),
            'P' => one(cgroup::path_get_unit_path(a)),
            'r' => u8::from(cgroup::path_is_user_scope(a)).to_string(),
            'S' => match cgroup::path_get_session(a) {
                Err(6) if bug == Some(Bug::Session) => match cgroup::path_get_unit_full(a) {
                    Ok(f) if f.unit.starts_with(b"session-") && f.unit.ends_with(b".scope") => {
                        format!("0 {}", hex(&f.unit[8..f.unit.len() - 6]))
                    }
                    _ => "-6".to_owned(),
                },
                r => one(r),
            },
            'o' => match cgroup::path_get_owner_uid(a) {
                Ok(uid) => format!("0 {uid}"),
                Err(6) if bug == Some(Bug::Uid) => match cgroup::path_get_slice(a) {
                    Ok(s) if s == b"user-65535.slice" => "0 65535".to_owned(),
                    Ok(s) if s == b"user-4294967295.slice" => "0 4294967295".to_owned(),
                    _ => "-6".to_owned(),
                },
                Err(e) => format!("-{e}"),
            },
            'l' => one(cgroup::path_get_slice(a)),
            'L' if user => one(cgroup::path_get_user_slice(a)),
            'L' => one(cgroup::path_get_slice(a)),
            'm' => match cgroup::mask_from_string(a) {
                Ok(m) => format!("0 {}", if bug == Some(Bug::MaskShift) { m >> 1 } else { m }),
                Err(e) => format!("-{e}"),
            },
            'M' => format!("0 {}", arg(&cgroup::mask_to_string(self.num))),
            'i' => u8::from(cgroup::session_id_valid(a)).to_string(),
            'k' => u8::from(cgroup::capsule_name_is_valid(a)).to_string(),
            't' => {
                let i = self.num as usize;
                let s = match self.kind {
                    'c' => cgroup::controller_to_string(i),
                    'i' => cgroup::io_limit_type_to_string(i),
                    'o' => cgroup::managed_oom_mode_to_string(i),
                    _ => cgroup::managed_oom_preference_to_string(i),
                };
                format!("0 {}", arg(&s))
            }
            'T' => index(match self.kind {
                'c' => cgroup::controller_from_string(a),
                'i' => cgroup::io_limit_type_from_string(a),
                'o' => cgroup::managed_oom_mode_from_string(a),
                _ => cgroup::managed_oom_preference_from_string(a),
            }),
            c => panic!("no command {c}"),
        };
        match bug {
            Some(Bug::NoEscape) if matches!(self.cmd, 'e' | 's') && out.starts_with("0 ") => {
                // Take the escaping `_` off every component.
                match self.cmd {
                    'e' => one(cgroup::escape(a).map(|v| v[cgroup::unescape(&v)..].to_vec())),
                    _ => one(cgroup::slice_to_path(a).map(|v| {
                        v.split(|&c| c == b'/').map(|c| &c[cgroup::unescape(c)..]).collect::<Vec<_>>().join(&b'/')
                    })),
                }
            }
            Some(Bug::Errno) if out == "-6" => "-22".to_owned(),
            _ => out,
        }
    }
}

const CONTROLLERS: &[&[u8]] = &[
    b"cpu",
    b"cpuacct",
    b"cpuset",
    b"io",
    b"blkio",
    b"memory",
    b"devices",
    b"pids",
    b"bpf-firewall",
    b"bpf-devices",
    b"bpf-foreign",
    b"bpf-socket-bind",
    b"bpf-restrict-network-interfaces",
    b"bpf-bind-network-interface",
];

const SLICES: &[&[u8]] = &[
    b"user.slice",
    b"user-1000.slice",
    b"user-0.slice",
    b"user-65535.slice",
    b"user-65534.slice",
    b"user-4294967295.slice",
    b"user-4294967294.slice",
    b"user-4294967296.slice",
    b"user-01.slice",
    b"user-.slice",
    b"user-x.slice",
    b"user-1000-a.slice",
    b"system.slice",
    b"system-getty.slice",
    b"app.slice",
    b"machine.slice",
    b"_cpu.slice",
    b"_user-7.slice",
    b"__x.slice",
    b"a-b.slice",
    b"x.slice",
    b"-.slice",
    b"a@b.slice",
    b"a@.slice",
    b".slice",
    b"session.slice",
    b"capsule.slice",
];

const UNITS: &[&[u8]] = &[
    b"foo.service",
    b"_foo.service",
    b"foo@bar.service",
    b"foo@.service",
    b"foo.mount",
    b"dev-sda.device",
    b"init.scope",
    b"cpu.service",
    b"_cgroup.foo.mount",
    b"foo.slice.service",
    b"a.b",
    b"ab",
    b"a.timer",
    b"_a.timer",
    b".service",
    b"session-3.scope",
    b"session-c1.scope",
    b"session-.scope",
    b"session-a_b.scope",
    b"session-a.b.scope",
    b"_session-3.scope",
    b"session-3.service",
    b"session-1.scopex",
    b"session-12345.scope",
    b"user@1000.service",
    b"user@0.service",
    b"user@65535.service",
    b"user@4294967295.service",
    b"user@4294967294.service",
    b"user@01.service",
    b"user@x.service",
    b"user@.service",
    b"user@1.scope",
    b"_user@1000.service",
    b"user-1000.service",
    b"capsule@foo.service",
    b"capsule@a-b_c.service",
    b"capsule@1x.service",
    b"capsule@_x.service",
    b"capsule@a.b.service",
    b"capsule@a:b.service",
    b"capsule@abcdefghijklmnopqrstuvwxyz012.service",
    b"capsule@abcdefghijklmnopqrstuvwxyz0123.service",
    b"capsule@.service",
    b"capsule@x.socket",
    b"capsulex@foo.service",
];

const OTHER: &[&[u8]] = &[
    b".",
    b"..",
    b"",
    b"payload",
    b"sub",
    b"a b",
    b"\xff",
    b"cgroup.procs",
    b"cpu.max",
    b"tasks",
    b"notify_on_release",
    b"release_agent",
    b"_",
    b"__",
    b".hidden",
    b"io.stat",
    b"iox.stat",
    b"bpf-firewall.x",
    b"memory",
    b"memory.",
];

/// One path component.
fn component(rng: &mut Rng) -> Vec<u8> {
    let mut c = match rng.below(20) {
        0..=6 => rng.pick(SLICES).to_vec(),
        7..=14 => rng.pick(UNITS).to_vec(),
        15..=17 => rng.pick(OTHER).to_vec(),
        18 => {
            // A long name, around NAME_MAX and UNIT_NAME_MAX.
            let mut v = vec![b'a'; 240 + rng.below(20)];
            v.extend_from_slice(rng.pick(&[&b".service"[..], b".slice", b"", b"@1.service"]));
            v
        }
        _ => {
            let mut v = rng.pick(CONTROLLERS).to_vec();
            v.extend_from_slice(rng.pick(&[&b""[..], b".", b".max", b"x", b".slice", b".service"]));
            v
        }
    };
    mutate(rng, &mut c, 12);
    c
}

/// Now and then, change a byte.
fn mutate(rng: &mut Rng, v: &mut Vec<u8>, one_in: usize) {
    const BYTES: &[u8] = b"/_.-@:ab19 \\\x01\xc3";
    while rng.below(one_in) == 0 {
        let c = BYTES[rng.below(BYTES.len())];
        match rng.below(3) {
            0 if !v.is_empty() => {
                v.remove(rng.below(v.len()));
            }
            1 if !v.is_empty() => {
                let i = rng.below(v.len());
                v[i] = c;
            }
            _ => v.insert(rng.below(v.len() + 1), c),
        }
    }
}

fn path(rng: &mut Rng) -> Vec<u8> {
    let mut p = Vec::new();
    if rng.below(4) != 0 {
        p.extend_from_slice(rng.pick(&[&b"/"[..], b"/", b"/", b"//", b"/./", b"./"]));
    }
    // Most often the shape of a real path: slices, a manager, slices, a unit.
    let n = rng.below(7);
    for i in 0..n {
        if i > 0 {
            p.extend_from_slice(rng.pick(&[&b"/"[..], b"/", b"/", b"/", b"/", b"//", b"/./", b"/../"]));
        }
        let c = if rng.below(3) == 0 {
            component(rng)
        } else if i + 1 == n {
            rng.pick(UNITS).to_vec()
        } else if rng.below(3) == 0 {
            rng.pick(&UNITS[15..]).to_vec()
        } else {
            rng.pick(SLICES).to_vec()
        };
        p.extend_from_slice(&c);
    }
    if rng.below(8) == 0 {
        p.extend_from_slice(rng.pick(&[&b"/"[..], b"/.", b"//", b"/.."]));
    }
    mutate(rng, &mut p, 15);
    p
}

fn slice_name(rng: &mut Rng) -> Vec<u8> {
    if rng.below(8) == 0 {
        return component(rng);
    }
    const PARTS: &[&[u8]] =
        &[b"a", b"b", b"user", b"1000", b"cpu", b"_x", b"", b"a.b", b"cgroup", b"tasks", b"memory", b"x@y", b"."];
    let mut s = Vec::new();
    for i in 0..1 + rng.below(4) {
        if i > 0 {
            s.push(b'-');
        }
        s.extend_from_slice(rng.pick(PARTS));
    }
    if rng.below(40) == 0 {
        s.extend(std::iter::repeat_n(b'z', 240 + rng.below(16)));
    }
    s.extend_from_slice(rng.pick(&[&b".slice"[..], b".slice", b".slice", b".slice", b".service", b""]));
    mutate(rng, &mut s, 15);
    s
}

fn words(rng: &mut Rng) -> Vec<u8> {
    let mut s = Vec::new();
    for _ in 0..rng.below(8) {
        s.extend_from_slice(match rng.below(10) {
            0..=5 => rng.pick(CONTROLLERS),
            6 => rng.pick(&[&b"junk"[..], b"CPU", b"cpu,io", b"\"cpu\"", b"'io'", b"\\", b"c\\pu", b"-"]),
            _ => rng.pick(&[&b" "[..], b" ", b"  ", b"\t", b"\n", b"\r"]),
        });
        if rng.below(3) != 0 {
            s.push(b' ');
        }
    }
    s
}

fn gen_case(rng: &mut Rng) -> Case {
    const PATH_CMDS: &[char] = &['d', 'U', 'q', 'p', 'r', 'V', 'Q', 'P', 'S', 'o', 'l', 'L'];
    let mut case = Case { cmd: 'e', a: None, b: None, kind: 'c', num: 0 };
    match rng.below(40) {
        0..=21 => {
            case.cmd = PATH_CMDS[rng.below(PATH_CMDS.len())];
            case.a = Some(path(rng));
        }
        22..=24 => {
            case.cmd = ['e', 'n', 'u'][rng.below(3)];
            case.a = Some(if rng.below(10) == 0 { path(rng) } else { component(rng) });
        }
        25..=27 => {
            case.cmd = 's';
            case.a = Some(slice_name(rng));
        }
        28..=29 => {
            case.cmd = 'g';
            let part = |rng: &mut Rng| match rng.below(6) {
                0 => None,
                1 => Some(Vec::new()),
                2 => Some(rng.pick(OTHER).to_vec()),
                _ => Some(path(rng)),
            };
            case.a = part(rng);
            case.b = part(rng);
        }
        30..=31 => {
            case.cmd = 'c';
            // Never NULL: upstream's assert() fails on it.
            case.a = match rng.below(12) {
                0 | 1 => Some(Vec::new()),
                2..=4 => Some(path(rng)),
                5 => Some(component(rng)),
                _ => {
                    let mut s = rng.pick(&[&b"cpu"[..], b"name=systemd", b"", b"a:b", b"x y", b"memory"]).to_vec();
                    s.push(b':');
                    s.extend_from_slice(&path(rng));
                    Some(s)
                }
            };
        }
        32..=34 => {
            case.cmd = 'h';
            let p = path(rng);
            // The root: most often the front of the path.
            let root = match rng.below(8) {
                0 => path(rng),
                1 => b"/".to_vec(),
                2 => Vec::new(),
                3 => p[..rng.below(p.len() + 1)].to_vec(),
                _ => {
                    let cuts: Vec<usize> = (0..=p.len()).filter(|&i| i == p.len() || p[i] == b'/').collect();
                    let mut r = p[..cuts[rng.below(cuts.len())]].to_vec();
                    if rng.below(4) == 0 {
                        r.extend_from_slice(rng.pick(&[&b"/"[..], b"/.", b"//"]));
                    }
                    r
                }
            };
            case.a = Some(p);
            case.b = Some(root);
        }
        35 => {
            case.cmd = 'm';
            case.a = Some(words(rng));
        }
        36 => {
            case.cmd = 'M';
            // Upstream's assert() fails on a mask of unknown bits alone.
            case.num = match rng.below(4) {
                0 => 1 << rng.below(14),
                1 => (rng.next() as u32) | (1 << rng.below(14)),
                2 => 0,
                _ => rng.next() as u32 & cgroup::MASK_ALL,
            };
        }
        37 => {
            case.cmd = ['i', 'k'][rng.below(2)];
            let mut s = rng
                .pick(&[
                    &b"3"[..],
                    b"c1",
                    b"",
                    b"a_b",
                    b"a-b",
                    b"abcdefghijklmnopqrstuvwxyz012",
                    b"abcdefghijklmnopqrstuvwxyz0123",
                    b"1000",
                    b"-x",
                    b"_x",
                    b"x.y",
                    b".",
                    b"..",
                    b"A9",
                ])
                .to_vec();
            mutate(rng, &mut s, 4);
            case.a = Some(s);
        }
        38 => {
            case.cmd = 't';
            case.kind = ['c', 'i', 'o', 'p'][rng.below(4)];
            case.num = rng.below(18) as u32;
        }
        _ => {
            case.cmd = 'T';
            case.kind = ['c', 'i', 'o', 'p'][rng.below(4)];
            let mut s = match rng.below(4) {
                0 => rng.pick(CONTROLLERS).to_vec(),
                1 => rng
                    .pick(&[&b"IOReadBandwidthMax"[..], b"IOWriteBandwidthMax", b"IOReadIOPSMax", b"IOWriteIOPSMax"])
                    .to_vec(),
                2 => rng.pick(&[&b"auto"[..], b"kill", b"none", b"avoid", b"omit"]).to_vec(),
                _ => rng.pick(&[&b""[..], b"CPU", b"Auto", b"cpu ", b"x"]).to_vec(),
            };
            mutate(rng, &mut s, 20);
            case.a = Some(s);
        }
    }
    for s in [&mut case.a, &mut case.b].into_iter().flatten() {
        s.retain(|&c| c != 0);
    }
    case
}

fn oracle() -> Option<OsString> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing against cgroup-util.c");
        return None;
    }
    let bin = std::env::var_os("SD_ORACLE_CGROUP");
    if bin.is_none() {
        eprintln!("SD_ORACLE_CGROUP not set, not comparing against cgroup-util.c");
    }
    bin
}

fn seed() -> u64 {
    std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0xc6_0d0c_1de5)
}

/// The cases and upstream's answer to each.
fn ask(bin: &OsString, cases: usize, seed: u64) -> (Vec<Case>, Vec<String>) {
    let mut rng = Rng(seed | 1);
    let work: Vec<Case> = (0..cases).map(|_| gen_case(&mut rng)).collect();
    let input: String = work.iter().map(Case::line).collect();
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", bin.to_string_lossy()));
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = child.wait_with_output().unwrap();
    let _ = writer.join().unwrap();
    let theirs: Vec<String> = String::from_utf8(out.stdout).unwrap().lines().map(str::to_owned).collect();
    if !out.status.success() || theirs.len() != work.len() {
        // The case upstream stopped at, most likely on an assert().
        let at = work.get(theirs.len()).map(Case::line);
        panic!(
            "oracle failed ({:?}) after {} of {} cases, at {at:?}: {}",
            out.status,
            theirs.len(),
            work.len(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    (work, theirs)
}

#[test]
fn matches_upstream_cgroup_util() {
    let Some(bin) = oracle() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(200_000);
    eprintln!("oracle: {}", bin.to_string_lossy());
    let (work, theirs) = ask(&bin, cases, seed());

    // What upstream said, per function: calls, and those that gave something.
    let mut seen = BTreeMap::<char, (usize, usize)>::new();
    let mut failures = Vec::new();
    for (case, theirs) in work.iter().zip(&theirs) {
        let e = seen.entry(case.cmd).or_default();
        e.0 += 1;
        if !theirs.starts_with('-') && theirs != "0" && !theirs.ends_with(" N") {
            e.1 += 1;
        }
        let ours = case.ours(None);
        if &ours != theirs {
            failures.push(format!(
                "{}    {:?} {:?}\n    upstream: {theirs}\n    ours:     {ours}",
                case.line(),
                case.a.as_deref().map(String::from_utf8_lossy),
                case.b.as_deref().map(String::from_utf8_lossy)
            ));
        }
    }
    eprintln!("calls and results that are not an error, zero or NULL, per command: {seen:?}");
    for (cmd, (calls, good)) in &seen {
        assert!(*good * 50 > *calls, "command {cmd}: only {good} of {calls} calls gave something");
    }
    report("cases", work.len(), &failures, "upstream cgroup-util.c");
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(bin) = oracle() else {
        return;
    };
    let (work, theirs) = ask(&bin, 40_000, seed() ^ 0x9E37_79B9);
    let mut noticed = BTreeMap::new();
    for &bug in BUGS {
        let n = work.iter().zip(&theirs).filter(|(case, theirs)| &case.ours(Some(bug)) != *theirs).count();
        noticed.insert(bug, n);
    }
    eprintln!("planted bugs: differences per bug: {noticed:?}");
    for &bug in BUGS {
        assert!(noticed[&bug] > 0, "the comparison does not notice the planted bug {bug:?}");
    }
}
