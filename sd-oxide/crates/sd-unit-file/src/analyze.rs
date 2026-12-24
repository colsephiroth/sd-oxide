// SPDX-License-Identifier: LGPL-2.1-or-later
//! The `systemd-analyze` verbs that need no running manager, each a pure
//! function that returns the bytes to write to standard output and standard
//! error and the exit status. The `sd-unit` binary is a thin wrapper around
//! them, and `tests/*_differential.rs` compares them against v263's
//! `systemd-analyze` without a subprocess of our own.
//!
//! Upstream: `src/analyze/`. Each verb names the file and function it ports.

use crate::condition::{parse_compare_operator, version_or_fnmatch_compare, CompareFlags};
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
