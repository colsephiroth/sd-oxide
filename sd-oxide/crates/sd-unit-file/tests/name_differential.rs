// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for unit name parsing: generated names and paths go
//! through upstream's `systemd-escape` and through our code, and any
//! difference fails. `systemd-escape` reaches most of `unit-name.c`:
//!
//! - `--mangle`: `unit_name_mangle()`, so `unit_name_is_valid()`, names from
//!   paths with `.device` and `.mount`, hashing of long names, glob
//!   detection and escaping of invalid characters.
//! - `--template=T`: `unit_name_is_valid(T, UNIT_NAME_TEMPLATE)` and
//!   `unit_name_replace_instance()`.
//! - `--unescape --instance` and `--unescape --template=T`:
//!   `unit_name_to_instance()` and `unit_name_template()`.
//! - `--suffix=TYPE`: `unit_type_from_string()`.
//!
//! Each mode is emulated the way `src/escape/escape-tool.c` calls the
//! library, `process_one()` and the checks in `parse_argv()`.
//!
//! Environment, as for `escape_differential`: `SD_ORACLE_ESCAPE`,
//! `SD_ORACLE_CASES` (cases per mode, default 2000), `SD_ORACLE_SEED`,
//! `SD_ORACLE_SKIP=1`. And `SD_ORACLE_NAMES`: a file of unit names, one per
//! line, for `matches_systemd_escape_on_names`; that test is skipped when
//! it is unset.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{parallel, report, show, Oracle, Rng};
use sd_unit_file::name::{self, MangleFlags, NameFlags};
use sd_unit_file::UnitType;
use std::ffi::OsString;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Debug)]
enum Mode {
    /// `--mangle`
    Mangle,
    /// `--template=T [--path]`
    EscapeTemplate { template: String, path: bool },
    /// `--suffix=TYPE [--path]`
    EscapeSuffix { suffix: String, path: bool },
    /// `--unescape [--instance] [--template=T] [--path]`
    Unescape { instance: bool, template: Option<String>, path: bool },
}

impl Mode {
    fn flags(&self) -> Vec<OsString> {
        let mut f: Vec<OsString> = Vec::new();
        match self {
            Mode::Mangle => f.push("--mangle".into()),
            Mode::EscapeTemplate { template, path } => {
                f.push(format!("--template={template}").into());
                if *path {
                    f.push("--path".into());
                }
            }
            Mode::EscapeSuffix { suffix, path } => {
                f.push(format!("--suffix={suffix}").into());
                if *path {
                    f.push("--path".into());
                }
            }
            Mode::Unescape { instance, template, path } => {
                f.push("--unescape".into());
                if *instance {
                    f.push("--instance".into());
                }
                if let Some(t) = template {
                    f.push(format!("--template={t}").into());
                }
                if *path {
                    f.push("--path".into());
                }
            }
        }
        f
    }

    fn escape(path: bool, input: &[u8]) -> Option<String> {
        if path {
            name::path_escape(input).ok()
        } else {
            Some(name::escape(input))
        }
    }

    /// Our answer: `None` where upstream exits with an error.
    fn ours(&self, input: &[u8]) -> Option<Vec<u8>> {
        match self {
            Mode::Mangle => name::mangle(input, MangleFlags::default()).ok().map(|m| m.name.into_bytes()),
            Mode::EscapeTemplate { template, path } => {
                if !name::is_valid(template, NameFlags::TEMPLATE) {
                    return None;
                }
                let e = Self::escape(*path, input)?;
                name::replace_instance(template, &e).ok().map(String::into_bytes)
            }
            Mode::EscapeSuffix { suffix, path } => {
                UnitType::from_name(suffix)?;
                let e = Self::escape(*path, input)?;
                Some(format!("{e}.{suffix}").into_bytes())
            }
            Mode::Unescape { instance, template, path } => {
                // parse_argv(): "--instance may not be combined with --template."
                if *instance && template.is_some() {
                    return None;
                }
                if let Some(t) = template {
                    if !name::is_valid(t, NameFlags::TEMPLATE) {
                        return None;
                    }
                }
                let to_unescape: &[u8] = if *instance || template.is_some() {
                    let n = std::str::from_utf8(input).ok()?;
                    let (_, inst) = name::to_instance(n).ok()?;
                    let inst = inst.filter(|i| !i.is_empty())?;
                    let tmpl = name::template(n).ok()?;
                    if template.as_ref().is_some_and(|t| *t != tmpl) {
                        return None;
                    }
                    inst.as_bytes()
                } else {
                    input
                };
                if *path {
                    name::path_unescape(to_unescape).ok()
                } else {
                    name::unescape(to_unescape).ok()
                }
            }
        }
    }
}

/// Pieces of names, weighted towards the characters the rules care about.
const PARTS: &[&[u8]] = &[
    b"foo", b"getty", b"a", b"Z", b"0", b"9", b":", b"_", b".", b".", b"-", b"-", b"\\", b"\\x2d", b"\\x40",
    b"\\x2f", b"\\x00", b"\\xZZ", b"@", b"@", b"@@", b" ", b"/", b"//", b"%i", b"%", b"\xc3\xbc", b"\xff", b"*",
    b"?", b"[", b"]", b"!", b"#", b"~", b"..", b"service", b"\t",
];

const TYPES: &[&str] = &[
    "service", "socket", "target", "device", "mount", "automount", "swap", "timer", "path", "slice", "scope",
    "service", "mount", "waldo", "Service", "", "conf", "d", "service ", "wants",
];

const PATHS: &[&[u8]] = &[
    b"/", b"/dev/sda", b"/dev/sda1", b"/dev/", b"/dev", b"/sys/class/net", b"/sys", b"/home", b"/home/user",
    b"/../dev/sda", b"/./dev/x", b"/dev/..", b"/dev/../x", b"/a/./b/", b"//a//b//", b"/.dot", b"/a-b",
    b"/a\\b", b"/a b", b"/a@b", b"/\xc3\xbc", b"/proc", b"/foo/../bar", b"/.././dev/..",
];

fn gen_name(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    match rng.below(16) {
        // Name shaped: prefix[@instance].type
        0..=7 => {
            for _ in 0..1 + rng.below(4) {
                out.extend_from_slice(rng.pick(PARTS));
            }
            if rng.below(3) > 0 {
                out.push(b'@');
                for _ in 0..rng.below(4) {
                    out.extend_from_slice(rng.pick(PARTS));
                }
            }
            if rng.below(8) > 0 {
                out.push(b'.');
                out.extend_from_slice(rng.pick(TYPES).as_bytes());
            }
        }
        // Around the 256 byte limit.
        8 | 9 => {
            let ty = rng.pick(TYPES);
            let total = 250 + rng.below(10);
            let at = rng.below(3);
            let body = total.saturating_sub(ty.len() + 1);
            for i in 0..body {
                out.push(if at > 0 && i == body / 2 { b'@' } else { b'a' });
            }
            out.push(b'.');
            out.extend_from_slice(ty.as_bytes());
        }
        // Paths, for the .device and .mount branches of mangling.
        10..=12 => {
            out.extend_from_slice(rng.pick(PATHS));
            for _ in 0..rng.below(3) {
                out.push(b'/');
                out.extend_from_slice(rng.pick(PARTS));
            }
        }
        // Long paths, for hashing.
        13 => {
            out.extend_from_slice(rng.pick(&[&b"/dev/"[..], b"/mnt/", b"/"]));
            let comps = 1 + rng.below(3);
            for c in 0..comps {
                if c > 0 {
                    out.push(b'/');
                }
                out.extend(std::iter::repeat_n(b'x', 80 + rng.below(180)));
            }
        }
        // Random bytes, no NUL.
        14 => {
            for _ in 0..rng.below(30) {
                out.push(1 + rng.below(255) as u8);
            }
        }
        // Globs.
        _ => {
            for _ in 0..1 + rng.below(4) {
                out.extend_from_slice(rng.pick(&[&b"foo"[..], b"*", b"?", b"[a-z]", b"@", b".service", b"-"]));
            }
        }
    }
    out.retain(|&b| b != 0);
    out
}

const TEMPLATES: &[&str] = &[
    "foo@.service",
    "getty@.service",
    "systemd-fsck@.service",
    "a@.mount",
    "user@.slice",
    "foo\\x2dbar@.socket",
    "a.b@.timer",
    "foo@bar.service",
    "foo.service",
    "@.service",
    "foo@.waldo",
    "foo@",
    "",
    "-@.service",
];

fn gen_template(rng: &mut Rng) -> String {
    if rng.below(6) == 0 {
        // Long templates, so the instance pushes the name over the limit.
        let len = 230 + rng.below(20);
        return format!("{}@.service", "t".repeat(len));
    }
    rng.pick(TEMPLATES).to_owned()
}

fn gen_case(rng: &mut Rng, kind: usize) -> (Mode, Vec<u8>) {
    let path = rng.below(3) == 0;
    match kind {
        0 => (Mode::Mangle, gen_name(rng)),
        1 => {
            let input = if path { rng.pick(PATHS).to_vec() } else { gen_name(rng) };
            (Mode::EscapeTemplate { template: gen_template(rng), path }, input)
        }
        2 => {
            let input = if path { rng.pick(PATHS).to_vec() } else { gen_name(rng) };
            (Mode::EscapeSuffix { suffix: rng.pick(TYPES).to_owned(), path }, input)
        }
        _ => {
            let template = (rng.below(2) == 0).then(|| gen_template(rng));
            let instance = template.is_none() || rng.below(2) == 0;
            // Half the inputs are instances of a known template, so the
            // success path gets exercised.
            let input = if rng.below(2) == 0 {
                let t = template.clone().unwrap_or_else(|| rng.pick(TEMPLATES).to_owned());
                let src = if path { rng.pick(PATHS).to_vec() } else { gen_name(rng) };
                let inst = if path { name::path_escape(&src).unwrap_or_default() } else { name::escape(&src) };
                name::replace_instance_full(&t, &inst, true).map(String::into_bytes).unwrap_or(src)
            } else {
                gen_name(rng)
            };
            (Mode::Unescape { instance, template, path }, input)
        }
    }
}

/// Compare one case; counts the cases upstream accepts in `accepted`.
fn compare(oracle: &Oracle, mode: &Mode, input: &[u8], accepted: &AtomicUsize) -> Option<String> {
    let theirs = oracle.run(&mode.flags(), input);
    if theirs.is_some() {
        accepted.fetch_add(1, Ordering::Relaxed);
    }
    let ours = mode.ours(input);
    (theirs != ours).then(|| {
        format!(
            "{mode:?} {:?}\n    upstream: {}\n    ours:     {}",
            String::from_utf8_lossy(input),
            show(&theirs),
            show(&ours)
        )
    })
}

#[test]
fn matches_systemd_escape_on_generated_names() {
    let Some(oracle) = Oracle::from_env(2000) else {
        return;
    };
    let mut rng = Rng(oracle.seed | 1);
    let mut work = Vec::new();
    for kind in 0..4 {
        for _ in 0..oracle.cases {
            work.push(gen_case(&mut rng, kind));
        }
    }
    let accepted = AtomicUsize::new(0);
    let failures = parallel(&work, |(mode, input)| compare(&oracle, mode, input, &accepted));
    eprintln!("upstream accepted {} of {} cases", accepted.load(Ordering::Relaxed), work.len());
    report("cases", work.len(), &failures, &oracle.version);
}

/// Real unit names, for example every unit file name in a corpus. Each name
/// is mangled, and instance names are split with `--unescape --instance`.
#[test]
fn matches_systemd_escape_on_names() {
    let Some(file) = std::env::var_os("SD_ORACLE_NAMES") else {
        eprintln!("SD_ORACLE_NAMES not set, no name list to compare");
        return;
    };
    let Some(oracle) = Oracle::from_env(0) else {
        return;
    };
    let data = std::fs::read(&file).unwrap_or_else(|e| panic!("cannot read {file:?}: {e}"));
    let names: Vec<&[u8]> = data.split(|&b| b == b'\n').filter(|l| !l.is_empty()).collect();

    let (mut plain, mut template, mut instance, mut invalid) = (0, 0, 0, 0);
    let mut work = Vec::new();
    for n in &names {
        work.push((Mode::Mangle, n.to_vec()));
        match std::str::from_utf8(n).ok().and_then(|s| name::to_instance(s).ok()) {
            Some((name::NameKind::Plain, _)) => plain += 1,
            Some((name::NameKind::Template, _)) => template += 1,
            Some((name::NameKind::Instance, _)) => {
                instance += 1;
                work.push((Mode::Unescape { instance: true, template: None, path: false }, n.to_vec()));
            }
            None => invalid += 1,
        }
    }
    eprintln!("names: {plain} plain, {template} template, {instance} instance, {invalid} invalid");
    let accepted = AtomicUsize::new(0);
    let failures = parallel(&work, |(mode, input)| compare(&oracle, mode, input, &accepted));
    eprintln!("upstream accepted {} of {} cases", accepted.load(Ordering::Relaxed), work.len());
    report("cases", work.len(), &failures, &oracle.version);
}
