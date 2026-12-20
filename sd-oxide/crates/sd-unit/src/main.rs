// SPDX-License-Identifier: LGPL-2.1-or-later
//! `sd-unit`: a small CLI over `sd-unit-file`, for differential testing.

use sd_unit_file::{load_file, name, NameKind, UnitName, UnitView};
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
";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let result = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("show") => show(args.collect()),
        Some("lex") => lex(args.collect()),
        Some("escape") => escape(args.collect()),
        Some("name") => names(args.collect()),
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
