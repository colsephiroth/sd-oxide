// SPDX-License-Identifier: LGPL-2.1-or-later
//! `sd-unit`: a small CLI over `sd-unit-file`, for differential testing.
#![forbid(unsafe_code)]

use sd_unit_file::condition::{condition_test_list, Host};
use sd_unit_file::facts::{self, UnitInput};
use sd_unit_file::resolve::{Scope, Target};
use sd_unit_file::settings::LoadState;
use sd_unit_file::specifier::{self, Table, LONG_LINE_MAX};
use sd_unit_file::{load_file, name, LookupPaths, NameKind, UnitFiles, UnitName, UnitView};
use std::ffi::OsString;
use std::io::{self, Write};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "\
Usage:
  sd-unit show FILE             Print every entry of a unit as FILE:LINE<TAB>[Section]<TAB>Key=Value
  sd-unit lex FILE...           Lex files, print diagnostics and a summary
  sd-unit escape [-p] [-u] [--] STRING...
                                Like systemd-escape; -p for --path, -u for --unescape
  sd-unit name NAME...          Parse unit names, print NAME<TAB>KIND<TAB>TYPE<TAB>PREFIX<TAB>INSTANCE
  sd-unit unit-paths [--user|--global] [--root DIR]
                                Print the unit search path, like systemd-analyze unit-paths
  sd-unit unit-files [--user|--global] [--root DIR]
                                Print the unit files and aliases found, like systemd-analyze unit-files
  sd-unit resolve [--user|--global] [--root DIR] NAME...
                                Find units, print NAME<TAB>fragment|dropin|name<TAB>VALUE,
                                NAME<TAB>masked or NAME<TAB>error<TAB>REASON
  sd-unit printf [--user|--global] [--root DIR] UNIT STRING...
                                Expand the specifiers in each STRING as a setting of UNIT would
                                have them; print the result, or STRING<TAB>error<TAB>REASON
  sd-unit settings [--user] [--root DIR] UNIT...
                                Load each UNIT as the manager would and print its settings as
                                Key=value, the way systemctl show does, then its dependencies,
                                conditions and [Install]; diagnostics go to stderr
  sd-unit condition [--user] LINE...
                                Like systemd-analyze condition: test each LINE
                                (ConditionPathExists=/etc, AssertUser=root) as a setting of
                                test.service and print what the manager would log, then
                                \"Asserts succeeded.\" and \"Conditions failed.\" as they turn out.
                                Exits with 2 if a condition is of a type that is not ported
  sd-unit timespan SPAN...      Like systemd-analyze timespan: for each SPAN print a vertical
                                table of its Original form, microseconds and Human form
  sd-unit timestamp STAMP...    Like systemd-analyze timestamp, in the time zone of $TZ: for each
                                STAMP print a vertical table of its Original form, Normalized
                                form, (in UTC) where the zone is not UTC, UNIX seconds and
                                From now
  sd-unit calendar [--base-time USEC] SPEC...
                                Like systemd-analyze calendar, in the time zone of $TZ: for each
                                SPEC print a vertical table of its Original form (when it differs),
                                Normalized form and next elapse after the base time
  sd-unit exit-status [NAME|STATUS...]
                                Like systemd-analyze exit-status: print the exit-status table
                                (NAME, STATUS, CLASS), the whole set or just the ones named
  sd-unit architectures [NAME...]
                                Like systemd-analyze architectures: print the architecture table
                                (NAME, SUPPORT), the whole set or just the ones named
  sd-unit capability [NAME|NUMBER...]
                                Like systemd-analyze capability: print the capability table
                                (NAME, NUMBER), the whole set or just the ones named
";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let result = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("show") => show(args.collect()),
        Some("lex") => lex(args.collect()),
        Some("escape") => escape(args.collect()),
        Some("name") => names(args.collect()),
        Some("unit-paths") => unit_paths(args.collect()),
        Some("unit-files") => unit_files(args.collect()),
        Some("resolve") => resolve(args.collect()),
        Some("printf") => printf(args.collect()),
        Some("settings") => settings(args.collect()),
        Some("condition") => return condition(args.collect()),
        Some("timespan") => timespan(args.collect()),
        Some("timestamp") => timestamp(args.collect()),
        Some("calendar") => calendar(args.collect()),
        Some("exit-status") => analyze_verb(sd_unit_file::analyze::exit_status, args.collect()),
        Some("architectures") => analyze_verb(sd_unit_file::analyze::architectures, args.collect()),
        Some("capability") => analyze_verb(sd_unit_file::analyze::capabilities, args.collect()),
        _ => {
            eprint!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        // A closed pipe on stdout is not worth reporting.
        Err(e) if e.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("sd-unit: {e}");
            ExitCode::FAILURE
        }
    }
}

/// Run an analyze table verb: build its [`Output`], write stdout and stderr
/// as it would, and report success. Mirrors `systemd-analyze`'s mapping of a
/// verb's return to an exit status.
///
/// [`Output`]: sd_unit_file::analyze::Output
fn analyze_verb(
    verb: impl Fn(&[Vec<u8>]) -> sd_unit_file::analyze::Output,
    args: Vec<OsString>,
) -> io::Result<bool> {
    let args: Vec<Vec<u8>> = args.into_iter().map(OsString::into_vec).collect();
    write_output(verb(&args))
}

/// Write an [`Output`]'s stdout and stderr as `systemd-analyze` would and
/// report its success.
///
/// [`Output`]: sd_unit_file::analyze::Output
fn write_output(out: sd_unit_file::analyze::Output) -> io::Result<bool> {
    io::stdout().lock().write_all(&out.stdout)?;
    io::stderr().lock().write_all(&out.stderr)?;
    Ok(out.success)
}

/// The current time in microseconds since the epoch, for the time verbs.
fn time_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| u64::try_from(d.as_micros()).unwrap_or(u64::MAX))
}

/// `systemd-analyze timespan`.
fn timespan(args: Vec<OsString>) -> io::Result<bool> {
    let inputs: Vec<Vec<u8>> = args.into_iter().map(OsString::into_vec).collect();
    let mut clock = sd_unit_file::localtime::Clock::from_env();
    write_output(sd_unit_file::analyze::timespan(&inputs, time_now(), &mut clock))
}

/// `systemd-analyze timestamp`, in the time zone of `$TZ`.
fn timestamp(args: Vec<OsString>) -> io::Result<bool> {
    let inputs: Vec<Vec<u8>> = args.into_iter().map(OsString::into_vec).collect();
    let now = time_now();
    let mut clock = sd_unit_file::localtime::Clock::from_env();
    write_output(sd_unit_file::analyze::timestamp(&inputs, now, &mut clock))
}

/// `systemd-analyze calendar`, in the time zone of `$TZ`. `--base-time USEC`
/// sets the base for the elapse search (the current time otherwise).
fn calendar(args: Vec<OsString>) -> io::Result<bool> {
    let now = time_now();
    let mut base = now;
    let mut specs = Vec::new();
    let mut args = args.into_iter();
    let mut options_done = false;
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--") if !options_done => options_done = true,
            Some("--base-time") if !options_done => {
                let Some(v) = args.next().and_then(|v| v.to_str().and_then(|v| v.parse::<u64>().ok()))
                else {
                    eprint!("{USAGE}");
                    return Ok(false);
                };
                base = v;
            }
            _ => specs.push(a.into_vec()),
        }
    }
    let mut clock = sd_unit_file::localtime::Clock::from_env();
    write_output(sd_unit_file::analyze::calendar(&specs, base, now, &mut clock))
}

fn print_diagnostics(view: &UnitView) -> bool {
    let mut fatal = false;
    for d in &view.diagnostics {
        fatal |= d.fatal;
        eprintln!(
            "{}:{}: {}{}",
            d.file.display(),
            d.diagnostic.line,
            d.diagnostic,
            if d.fatal { " (fatal, rest of file not read)" } else { "" }
        );
    }
    fatal
}

fn show(files: Vec<OsString>) -> io::Result<bool> {
    let [file] = files.as_slice() else {
        eprint!("{USAGE}");
        return Ok(false);
    };
    let view = load_file(Path::new(file))?;
    let fatal = print_diagnostics(&view);
    let mut out = io::stdout().lock();
    for e in &view.entries {
        writeln!(out, "{}:{}\t[{}]\t{}={}", e.file.display(), e.line, e.section, e.key, e.value)?;
    }
    Ok(!fatal)
}

fn lex(files: Vec<OsString>) -> io::Result<bool> {
    let (mut entries, mut warnings, mut rejected, mut unreadable) = (0usize, 0usize, 0usize, 0usize);
    for file in &files {
        match load_file(Path::new(file)) {
            Ok(view) => {
                entries += view.entries.len();
                warnings += view.diagnostics.iter().filter(|d| !d.fatal).count();
                if print_diagnostics(&view) {
                    rejected += 1;
                }
            }
            Err(e) => {
                eprintln!("{}: {e}", Path::new(file).display());
                unreadable += 1;
            }
        }
    }
    println!(
        "{} files, {entries} entries, {warnings} warnings, {rejected} rejected, {unreadable} unreadable",
        files.len()
    );
    Ok(rejected == 0 && unreadable == 0)
}

fn escape(args: Vec<OsString>) -> io::Result<bool> {
    let (mut path, mut unescape, mut options_done) = (false, false, false);
    let mut inputs = Vec::new();
    for a in args {
        match a.to_str() {
            Some("--") if !options_done => options_done = true,
            Some("-p" | "--path") if !options_done => path = true,
            Some("-u" | "--unescape") if !options_done => unescape = true,
            Some("-pu" | "-up") if !options_done => (path, unescape) = (true, true),
            _ => inputs.push(a.into_vec()),
        }
    }

    let mut out = Vec::new();
    for (i, input) in inputs.iter().enumerate() {
        let r = match (unescape, path) {
            (false, false) => Ok(name::escape(input).into_bytes()),
            (false, true) => name::path_escape(input).map(String::into_bytes),
            (true, false) => name::unescape(input),
            (true, true) => name::path_unescape(input),
        };
        match r {
            Ok(bytes) => {
                if i > 0 {
                    out.push(b' ');
                }
                out.extend_from_slice(&bytes);
            }
            Err(e) => {
                eprintln!(
                    "sd-unit: cannot process '{}': {e}",
                    std::ffi::OsStr::from_bytes(input).to_string_lossy()
                );
                return Ok(false);
            }
        }
    }
    out.push(b'\n');
    io::stdout().lock().write_all(&out)?;
    Ok(true)
}

fn names(args: Vec<OsString>) -> io::Result<bool> {
    let mut all_valid = true;
    let mut out = io::stdout().lock();
    for a in &args {
        let shown = a.to_string_lossy();
        match a.to_str().map(UnitName::parse) {
            Some(Ok(n)) => {
                let kind = match n.kind() {
                    NameKind::Plain => "plain",
                    NameKind::Template => "template",
                    NameKind::Instance => "instance",
                };
                writeln!(out, "{n}\t{kind}\t{}\t{}\t{}", n.unit_type(), n.prefix(), n.instance().unwrap_or("-"))?;
            }
            Some(Err(e)) => {
                all_valid = false;
                writeln!(out, "{shown}\tinvalid\t{e}")?;
            }
            None => {
                all_valid = false;
                writeln!(out, "{shown}\tinvalid\tnot UTF-8")?;
            }
        }
    }
    Ok(all_valid)
}

/// The options the lookup commands share, and what is left.
fn lookup_paths(args: Vec<OsString>) -> io::Result<Option<(LookupPaths, Vec<OsString>)>> {
    let mut scope = Scope::System;
    let mut root: Option<OsString> = None;
    let mut rest = Vec::new();
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--user") => scope = Scope::User,
            Some("--global") => scope = Scope::Global,
            Some("--system") => scope = Scope::System,
            Some("--root") => root = args.next(),
            _ => rest.push(a),
        }
    }
    match LookupPaths::from_env(scope, root.as_deref().map(Path::new)) {
        Ok(lp) => Ok(Some((lp, rest))),
        Err(e) => {
            eprintln!("sd-unit: {e}");
            Ok(None)
        }
    }
}

fn unit_paths(args: Vec<OsString>) -> io::Result<bool> {
    let Some((lp, _)) = lookup_paths(args)? else {
        return Ok(false);
    };
    let mut out = Vec::new();
    for dir in &lp.search_path {
        out.extend_from_slice(dir);
        out.push(b'\n');
    }
    io::stdout().lock().write_all(&out)?;
    Ok(true)
}

fn unit_files(args: Vec<OsString>) -> io::Result<bool> {
    let Some((lp, _)) = lookup_paths(args)? else {
        return Ok(false);
    };
    let files = UnitFiles::load(&lp);
    let mut out = Vec::new();
    for e in files.ids() {
        out.extend_from_slice(b"ids: ");
        out.extend_from_slice(&e.name);
        out.extend_from_slice(" \u{2192} ".as_bytes());
        match &e.target {
            Target::File { path, .. } => out.extend_from_slice(path),
            Target::Alias { name } => out.extend_from_slice(name),
        }
        out.push(b'\n');
    }
    for e in files.names() {
        out.extend_from_slice(b"aliases: ");
        out.extend_from_slice(&e.name);
        out.extend_from_slice(" \u{2190} ".as_bytes());
        out.extend_from_slice(&e.aliases.join(&b", "[..]));
        out.push(b'\n');
    }
    io::stdout().lock().write_all(&out)?;
    Ok(true)
}

fn resolve(args: Vec<OsString>) -> io::Result<bool> {
    let Some((lp, units)) = lookup_paths(args)? else {
        return Ok(false);
    };
    let files = UnitFiles::load(&lp);
    let mut all_found = true;
    let mut out = Vec::new();
    for unit in &units {
        let unit = unit.as_bytes();
        let mut line = |kind: &str, value: Option<&[u8]>| {
            out.extend_from_slice(unit);
            out.push(b'\t');
            out.extend_from_slice(kind.as_bytes());
            if let Some(v) = value {
                out.push(b'\t');
                out.extend_from_slice(v);
            }
            out.push(b'\n');
        };
        match files.find(unit) {
            Ok(r) if r.masked => line("masked", None),
            Ok(r) => {
                all_found &= r.fragment.is_some() || !r.dropins.is_empty();
                if let Some(f) = &r.fragment {
                    line("fragment", Some(f.as_os_str().as_bytes()));
                }
                for d in &r.dropins {
                    line("dropin", Some(d.as_os_str().as_bytes()));
                }
                for n in &r.names {
                    line("name", Some(n));
                }
            }
            Err(e) => {
                all_found = false;
                line("error", Some(e.to_string().as_bytes()));
            }
        }
    }
    io::stdout().lock().write_all(&out)?;
    Ok(all_found)
}

fn printf(args: Vec<OsString>) -> io::Result<bool> {
    // The scope is needed again below; the lookup options are parsed twice.
    let scope = args.iter().fold(Scope::System, |scope, a| match a.to_str() {
        Some("--user") => Scope::User,
        Some("--global") => Scope::Global,
        Some("--system") => Scope::System,
        _ => scope,
    });
    let Some((lp, rest)) = lookup_paths(args)? else {
        return Ok(false);
    };
    let Some((unit, strings)) = rest.split_first() else {
        eprint!("{USAGE}");
        return Ok(false);
    };
    // The unit file, for %y and %Y. A unit without one still has a name.
    let fragment = UnitFiles::load(&lp).find(unit.as_bytes()).ok().and_then(|r| r.fragment);
    let input = UnitInput {
        fragment_path: fragment.as_ref().map(|f| f.as_os_str().as_bytes()),
        ..UnitInput::named(unit.as_bytes())
    };
    let facts = match facts::unit(scope, &input, &facts::process_env) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("sd-unit: {}: {e}", unit.to_string_lossy());
            return Ok(false);
        }
    };
    let mut all_expanded = true;
    let mut out = Vec::new();
    for s in strings {
        match specifier::printf(s.as_bytes(), LONG_LINE_MAX, Table::UnitFull, scope, &facts) {
            Ok(v) => out.extend_from_slice(&v),
            Err(e) => {
                all_expanded = false;
                out.extend_from_slice(s.as_bytes());
                out.extend_from_slice(format!("\terror\t{e}").as_bytes());
            }
        }
        out.push(b'\n');
    }
    io::stdout().lock().write_all(&out)?;
    Ok(all_expanded)
}

fn settings(args: Vec<OsString>) -> io::Result<bool> {
    let scope = args.iter().fold(Scope::System, |scope, a| match a.to_str() {
        Some("--user") => Scope::User,
        Some("--system") => Scope::System,
        _ => scope,
    });
    let Some((lp, units)) = lookup_paths(args)? else {
        return Ok(false);
    };
    if units.is_empty() || scope == Scope::Global {
        eprint!("{USAGE}");
        return Ok(false);
    }
    let files = UnitFiles::load(&lp);
    let mut all_loaded = true;
    let mut out = Vec::new();
    for (i, name) in units.iter().enumerate() {
        let unit = match sd_unit_file::settings::load(&files, scope, name.as_bytes(), &facts::process_env) {
            Ok(u) => u,
            Err(e) => {
                eprintln!("sd-unit: {}: {e}", name.to_string_lossy());
                all_loaded = false;
                continue;
            }
        };
        for d in &unit.diagnostics {
            eprintln!("{}:{}: {}", d.file.display(), d.line, d.message);
        }
        all_loaded &= matches!(unit.load_state, LoadState::Loaded | LoadState::Masked);
        if i > 0 {
            out.push(b'\n');
        }
        let mut line = |key: &str, value: &[u8]| {
            out.extend_from_slice(key.as_bytes());
            out.push(b'=');
            out.extend_from_slice(value);
            out.push(b'\n');
        };
        line("Id", &unit.name);
        for (key, value) in unit.show() {
            line(&key, &value);
        }
        for (kind, other) in unit.dependencies.iter().chain(&unit.mounts_for) {
            line(kind, other);
        }
        for (list, what) in [(&unit.conditions, "Condition"), (&unit.asserts, "Assert")] {
            for c in list {
                let marks = format!("{}{}", if c.trigger { "|" } else { "" }, if c.negate { "!" } else { "" });
                line(&format!("{what}{}", c.kind), &[marks.as_bytes(), &c.parameter].concat());
            }
        }
        let install = &unit.install;
        for (key, list) in [
            ("Alias", &install.aliases),
            ("WantedBy", &install.wanted_by),
            ("RequiredBy", &install.required_by),
            ("UpheldBy", &install.upheld_by),
            ("Also", &install.also),
        ] {
            for v in list {
                line(&format!("Install.{key}"), v);
            }
        }
        if let Some(v) = &install.default_instance {
            line("Install.DefaultInstance", v);
        }
    }
    io::stdout().lock().write_all(&out)?;
    Ok(all_loaded)
}

/// `verify_conditions()` of `systemd-analyze condition`, for conditions
/// given on the command line.
fn condition(args: Vec<OsString>) -> ExitCode {
    let mut scope = Scope::System;
    let mut lines = Vec::new();
    for a in args {
        match a.to_str() {
            Some("--user") => scope = Scope::User,
            Some("--system") => scope = Scope::System,
            _ => lines.push(a.into_vec()),
        }
    }
    let unit = match sd_unit_file::settings::parse_conditions(scope, &lines, &facts::process_env) {
        Ok(u) => u,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    for d in &unit.diagnostics {
        eprintln!("{}: {}", d.file.display(), d.message);
    }
    let environment: Vec<Vec<u8>> =
        std::env::vars_os().map(|(k, v)| [k.as_bytes(), b"=", v.as_bytes()].concat()).collect();
    let host = Host { scope, getenv: &facts::process_env, environment: &environment };
    let mut all = true;
    let mut err = Vec::new();
    for (list, prefix, what) in [(&unit.asserts, "Assert", "Asserts"), (&unit.conditions, "Condition", "Conditions")] {
        let outcome = match condition_test_list(list, prefix, &host) {
            Ok(o) => o,
            Err(e) => {
                let _ = io::stderr().write_all(&err);
                eprintln!("sd-unit: {}= is not ported", e.name);
                return ExitCode::from(2);
            }
        };
        for line in &outcome.log {
            err.extend_from_slice(b"test.service: ");
            err.extend_from_slice(line);
            err.push(b'\n');
        }
        let holds = outcome.result > 0;
        if !list.is_empty() {
            err.extend_from_slice(format!("{what} {}.\n", if holds { "succeeded" } else { "failed" }).as_bytes());
        }
        all &= holds;
    }
    let _ = io::stderr().write_all(&err);
    if all {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
