// SPDX-License-Identifier: LGPL-2.1-or-later
//! The `systemd-analyze` verbs that need no running manager, each a pure
//! function that returns the bytes to write to standard output and standard
//! error and the exit status. The `sd-unit` binary is a thin wrapper around
//! them, and `tests/*_differential.rs` compares them against v263's
//! `systemd-analyze` without a subprocess of our own.
//!
//! Upstream: `src/analyze/`. Each verb names the file and function it ports.

use crate::condition::{parse_compare_operator, version_or_fnmatch_compare, CompareFlags};
use crate::conf_files::{self, CatConfig, ConfFile};
use crate::path;
use crate::syscall_filter::{self, SyscallFilterSet};
use sd_verified::vercmp::{comparison_operator, strverscmp_improved, version_is_valid};

/// What a verb would write and the status it would exit with. `systemd-analyze`
/// is wrapped by `DEFINE_MAIN_FUNCTION_WITH_POSITIVE_FAILURE`, so a verb's
/// positive return becomes the exit code (hence 11 and 12 below); a negative
/// return becomes 1.
#[derive(Default)]
pub struct Output {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit: u8,
}

/// `verb_compare_versions()`: `V1 [OP] V2`. With no operator it prints
/// `V1 <|==|> V2` and exits 12 if `V1` is older, 11 if newer, 0 if equal
/// (the `rpmdev-vercmp` convention). With an operator it prints nothing and
/// exits 0 if the comparison holds, 1 if not or the operator is unknown.
/// Either way it warns on standard error about disallowed characters, which
/// are treated as separators rather than failing.
///
/// Upstream: `verb_compare_versions()` in
/// `src/analyze/analyze-compare-versions.c`. This is the verb's glue; the
/// compute it reaches (`strverscmp_improved`, `version_is_valid`,
/// `comparison_operator`, `parse_compare_operator`,
/// `version_or_fnmatch_compare`) carries the `// port:` annotations.
pub fn compare_versions(args: &[&[u8]]) -> Output {
    let mut out = Output::default();

    // Upstream reads argv[1] and argv[argc-1] with argc in {3, 4}; here the
    // verb's own name is already stripped, so two or three arguments remain.
    let (v1, op, v2) = match args {
        [v1, v2] => (*v1, None, *v2),
        [v1, op, v2] => (*v1, Some(*op), *v2),
        _ => {
            out.stderr.extend_from_slice(b"This command expects two or three arguments.\n");
            out.exit = 1;
            return out;
        }
    };

    // A warning, not a failure: the comparison still runs, treating the
    // disallowed characters as separators.
    for (n, v) in [(b'1', v1), (b'2', v2)] {
        if !version_is_valid(v, /* allow_empty= */ true, /* allow_underscore= */ true, /* allow_plus= */ true) {
            out.stderr.extend_from_slice(b"Version string ");
            out.stderr.push(n);
            out.stderr
                .extend_from_slice(b" contains disallowed characters, they will be treated as separators: ");
            out.stderr.extend_from_slice(v);
            out.stderr.push(b'\n');
        }
    }

    match op {
        None => {
            let r = strverscmp_improved(v1, v2);
            // Upstream prints an empty version as `''`.
            fn show(v: &[u8]) -> &[u8] {
                if v.is_empty() {
                    b"''"
                } else {
                    v
                }
            }
            out.stdout.extend_from_slice(show(v1));
            out.stdout.push(b' ');
            out.stdout.extend_from_slice(comparison_operator(r));
            out.stdout.push(b' ');
            out.stdout.extend_from_slice(show(v2));
            out.stdout.push(b'\n');
            out.exit = if r < 0 {
                12
            } else if r > 0 {
                11
            } else {
                0
            };
        }
        Some(op) => {
            // `COMPARE_ALLOW_TEXTUAL` alone: `lt`, `ge`, … as well as the
            // symbolic operators, but no fnmatch and no string equality.
            let flags = CompareFlags { allow_fnmatch: false, equal_by_string: false, allow_textual: true };
            match parse_compare_operator(op, 0, flags) {
                // An operator that uses the whole argument with nothing left over.
                Some((operator, q)) if q == op.len() => match version_or_fnmatch_compare(operator, v1, v2) {
                    Ok(true) => out.exit = 0,
                    Ok(false) => out.exit = 1,
                    Err(_) => {
                        out.stderr.extend_from_slice(b"Failed to compare versions.\n");
                        out.exit = 1;
                    }
                },
                // Parsed, but with trailing characters: upstream prints the rest.
                Some((_, q)) => {
                    out.stderr.extend_from_slice(b"Unknown operator \"");
                    out.stderr.extend_from_slice(op.get(q..).unwrap_or_default());
                    out.stderr.extend_from_slice(b"\".\n");
                    out.exit = 1;
                }
                // Not an operator at all: upstream prints the whole argument.
                None => {
                    out.stderr.extend_from_slice(b"Unknown operator \"");
                    out.stderr.extend_from_slice(op);
                    out.stderr.extend_from_slice(b"\".\n");
                    out.exit = 1;
                }
            }
        }
    }
    out
}

/// The directories a `cat-config` absolute-path argument may start with:
/// `CONF_PATHS("")`, most important first.
const KNOWN_PREFIXES: &[&[u8]] = &[b"/etc/", b"/run/", b"/usr/local/lib/", b"/usr/lib/"];

/// `verb_cat_config()`: for each argument, show the main configuration file
/// and its drop-ins, one after another, separated by a blank line. An
/// argument that is an absolute path has a known prefix (`/etc/`, `/run/`,
/// `/usr/local/lib/`, `/usr/lib/`) stripped from it; one that starts with no
/// known prefix is an error that stops the verb with exit status 1. A
/// non-collection with no main file (or a masked one) gets a "not found"
/// line. All of this goes to standard output as piped output, which is how
/// the differential test captures it: the terminal colouring and the
/// hyperlinking that `cat_file()` would add are empty off a terminal.
///
/// Upstream: `verb_cat_config()` in `src/analyze/analyze-cat-config.c`, with
/// `conf_files_cat()` and `cat_files_full()`/`cat_file()` of
/// `src/shared/pretty-print.c`. This is the verb's glue; the compute it
/// reaches (`conf_files_cat`, `guess_type`, `conf_file_chase_and_verify`)
/// carries the `// port:` annotations.
pub fn cat_config(args: &[&[u8]], root: Option<&[u8]>) -> Output {
    let mut out = Output::default();

    for (i, arg) in args.iter().enumerate() {
        // print_separator(): off a terminal, two newlines before every
        // argument but the first.
        if i > 0 {
            out.stdout.extend_from_slice(b"\n\n");
        }

        // An absolute path has a known prefix stripped; anything else is
        // the name as given.
        let name: &[u8] = if arg.first() == Some(&b'/') {
            match KNOWN_PREFIXES.iter().find_map(|p| path::startswith(arg, p)) {
                Some(rest) => rest,
                None => {
                    out.stderr.extend_from_slice(b"Path ");
                    out.stderr.extend_from_slice(arg);
                    out.stderr.extend_from_slice(b" does not start with any known prefix.\n");
                    out.exit = 1;
                    return out;
                }
            }
        } else {
            arg
        };

        let cfg = conf_files::conf_files_cat(root, name);
        cat_one_config(&mut out.stdout, &cfg);
    }

    out
}

/// Render what `conf_files_cat()` found: the "not found" line where it
/// applies, then the main file and the drop-ins, as `cat_files_full()`
/// prints them.
fn cat_one_config(out: &mut Vec<u8>, cfg: &CatConfig) {
    // The "not found" line is printed before cat_files_full() and so is not
    // governed by its blank-line flag.
    if !cfg.is_collection && cfg.main.is_none() {
        out.extend_from_slice(b"# Main configuration file ");
        out.extend_from_slice(&cfg.name);
        out.extend_from_slice(b" not found\n");
    }

    // cat_files_full(): a blank line before every file but the first.
    let mut newline = false;
    if let Some(main) = &cfg.main {
        cat_file(out, main, &mut newline);
    }
    for dropin in &cfg.dropins {
        cat_file(out, dropin, &mut newline);
    }
}

/// `cat_file()` off a terminal: a blank line before the file (except the
/// first), the `# path` header (with `original -> resolved` when the path
/// is reached through a symlink), then the file's bytes verbatim. Each line
/// `cat_file()` reads is printed with a trailing newline, so a file whose
/// last line has none gains one.
fn cat_file(out: &mut Vec<u8>, file: &ConfFile, newline: &mut bool) {
    if *newline {
        out.push(b'\n');
    }
    *newline = true;

    out.extend_from_slice(b"# ");
    if path::simplify(&file.original_path) != path::simplify(&file.resolved_path) {
        out.extend_from_slice(&file.original_path);
        out.extend_from_slice(b" -> ");
    }
    out.extend_from_slice(&file.resolved_path);
    out.push(b'\n');

    out.extend_from_slice(&file.contents);
    if file.contents.last() != Some(&b'\n') {
        out.push(b'\n');
    }
}

/// `dump_syscall_filter()` off a terminal: the set's name, a `    # help`
/// line, then each member indented by four spaces. All ANSI (highlight,
/// normal, the underline a `@group` member would get) is empty when the
/// output is piped, which is how the differential test captures it, so the
/// members print verbatim.
///
/// Upstream: `dump_syscall_filter()` in
/// `src/analyze/analyze-syscall-filter.c`.
fn dump_syscall_filter(out: &mut Vec<u8>, set: &SyscallFilterSet) {
    out.extend_from_slice(set.name);
    out.push(b'\n');
    out.extend_from_slice(b"    # ");
    out.extend_from_slice(set.help);
    out.push(b'\n');
    for member in set.members {
        out.extend_from_slice(b"    ");
        out.extend_from_slice(member);
        out.push(b'\n');
    }
}

/// `verb_syscall_filters()` (`#if HAVE_SECCOMP`): list the known system-call
/// filter sets. With one or more NAME arguments, dump each set in turn,
/// separated by a blank line (`puts("")`); the first NAME that is not a set
/// prints `Filter set "NAME" not found.` to standard error and stops
/// immediately with exit status 1 (upstream returns `-ENOENT`, which the
/// positive-failure main maps to 1). With no argument, dump every set in
/// table order, separated by a blank line.
///
/// This increment covers the two deterministic forms only: named sets and
/// the no-argument dump under `--quiet`. The non-quiet no-argument tail —
/// the "Ungrouped System Calls" section (set arithmetic over `@known`) and
/// the "Unlisted System Calls" section (the running kernel's syscalls from
/// `/sys/kernel/tracing/available_events`) — is deferred, so the non-quiet
/// output currently equals the quiet output. The differential test
/// exercises only the forms implemented here.
///
/// Upstream: `verb_syscall_filters()` in
/// `src/analyze/analyze-syscall-filter.c`. This is the verb's glue; the
/// table and lookup it reaches (`syscall_filter::SYSCALL_FILTER_SETS`,
/// `syscall_filter::find`) carry the `// port:` annotations.
pub fn syscall_filter(args: &[&[u8]], quiet: bool) -> Output {
    let mut out = Output::default();

    if !args.is_empty() {
        for (i, name) in args.iter().enumerate() {
            // puts("") before every argument but the first.
            if i > 0 {
                out.stdout.push(b'\n');
            }
            match syscall_filter::find(name) {
                Some(set) => dump_syscall_filter(&mut out.stdout, set),
                None => {
                    out.stderr.extend_from_slice(b"Filter set \"");
                    out.stderr.extend_from_slice(name);
                    out.stderr.extend_from_slice(b"\" not found.\n");
                    out.exit = 1;
                    return out;
                }
            }
        }
    } else {
        for (i, set) in syscall_filter::SYSCALL_FILTER_SETS.iter().enumerate() {
            if i > 0 {
                out.stdout.push(b'\n');
            }
            dump_syscall_filter(&mut out.stdout, set);
        }

        // Upstream's `if (arg_quiet) return 0;` stops before the two tail
        // sections. We stop here regardless, because those sections are
        // deferred (see the doc comment); for now the non-quiet output is
        // the same as the quiet one.
        if quiet {
            return out;
        }
        // TODO: port the non-quiet "Ungrouped System Calls" and "Unlisted
        // System Calls" sections.
    }

    out
}

#[cfg(test)]
mod tests {
    use super::compare_versions;

    fn run(args: &[&[u8]]) -> (Vec<u8>, Vec<u8>, u8) {
        let o = compare_versions(args);
        (o.stdout, o.stderr, o.exit)
    }

    #[test]
    fn two_argument_form_orders_and_exits() {
        assert_eq!(run(&[b"1.0", b"2.0"]), (b"1.0 < 2.0\n".to_vec(), Vec::new(), 12));
        assert_eq!(run(&[b"2.0", b"1.0"]), (b"2.0 > 1.0\n".to_vec(), Vec::new(), 11));
        assert_eq!(run(&[b"1.0", b"1.0"]), (b"1.0 == 1.0\n".to_vec(), Vec::new(), 0));
        // An empty version prints as `''`; `_` and `+` are separators.
        assert_eq!(run(&[b"", b"1"]), (b"'' < 1\n".to_vec(), Vec::new(), 12));
        assert_eq!(run(&[b"1_0", b"1+0"]), (b"1_0 == 1+0\n".to_vec(), Vec::new(), 0));
    }

    #[test]
    fn disallowed_characters_warn_but_do_not_fail() {
        let (stdout, stderr, exit) = run(&[b"1.0/x", b"2.0"]);
        assert_eq!(stdout, b"1.0/x < 2.0\n");
        assert_eq!(stderr, b"Version string 1 contains disallowed characters, they will be treated as separators: 1.0/x\n");
        assert_eq!(exit, 12);
    }

    #[test]
    fn operator_form_exits_without_output() {
        assert_eq!(run(&[b"1.0", b"lt", b"2.0"]), (Vec::new(), Vec::new(), 0));
        assert_eq!(run(&[b"2.0", b"lt", b"1.0"]), (Vec::new(), Vec::new(), 1));
        assert_eq!(run(&[b"1.0", b"<=", b"1.0"]), (Vec::new(), Vec::new(), 0));
    }

    #[test]
    fn unknown_operator_is_reported() {
        assert_eq!(run(&[b"1.0", b"foo", b"2.0"]), (Vec::new(), b"Unknown operator \"foo\".\n".to_vec(), 1));
        // A valid operator with trailing characters prints the remainder.
        assert_eq!(run(&[b"1.0", b"lt!", b"2.0"]), (Vec::new(), b"Unknown operator \"!\".\n".to_vec(), 1));
        // `$=` (fnmatch) is not allowed by this verb.
        assert_eq!(run(&[b"1.0", b"$=", b"2.0"]), (Vec::new(), b"Unknown operator \"$=\".\n".to_vec(), 1));
    }
}
