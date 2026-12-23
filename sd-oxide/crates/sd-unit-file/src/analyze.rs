// SPDX-License-Identifier: LGPL-2.1-or-later
//! The table verbs of `systemd-analyze` (`src/analyze/`), built on
//! [`crate::format_table`]. Each verb builds a [`Table`] and renders it,
//! matching v263 byte for byte when the output is piped (the unconstrained
//! width case; see `tests/analyze_table_differential.rs`).
//!
//! Implemented: `exit-status` ([`exit_status`]), `architectures`
//! ([`architectures`]) and `capability` ([`capabilities`]). These are the
//! glue over the ported data tables in [`crate::exit_status`],
//! [`crate::architecture`] and [`crate::capability`]; the glue itself is not
//! a port of any single upstream function and carries no `// port:`
//! annotation.
#![forbid(unsafe_code)]

use crate::format_table::{Cell, Table};
use crate::{architecture, capability, exit_status};

/// What a verb produced: the bytes it would write to stdout and stderr, and
/// whether it succeeded (exit `0`) or failed (exit `1`). Mirrors how each
/// `verb_*` returns `0` after printing a table, or logs one error and
/// returns a negative errno (which `systemd-analyze` maps to exit `1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    /// The rendered table (empty on error, since the verb returns before
    /// printing).
    pub stdout: Vec<u8>,
    /// The error message (with its trailing newline), empty on success.
    pub stderr: Vec<u8>,
    /// `true` for exit `0`, `false` for exit `1`.
    pub success: bool,
}

impl Output {
    /// A success: `stdout`, no error, exit 0.
    fn ok(stdout: Vec<u8>) -> Output {
        Output { stdout, stderr: Vec::new(), success: true }
    }

    /// An error: the message `"<prefix><arg><suffix>\n"`, no stdout, exit 1.
    fn error(prefix: &[u8], arg: &[u8], suffix: &[u8]) -> Output {
        let mut stderr = Vec::with_capacity(prefix.len() + arg.len() + suffix.len() + 1);
        stderr.extend_from_slice(prefix);
        stderr.extend_from_slice(arg);
        stderr.extend_from_slice(suffix);
        stderr.push(b'\n');
        Output { stdout: Vec::new(), stderr, success: false }
    }

    /// An error whose message is a fixed string (with its trailing newline).
    fn message(msg: &[u8]) -> Output {
        Output { stdout: Vec::new(), stderr: msg.to_vec(), success: false }
    }
}

/// A header cell from a string literal.
fn header(s: &str) -> Cell {
    Cell::header(s.as_bytes())
}

/// A string cell from a string literal.
fn text(s: &str) -> Cell {
    Cell::str(s.as_bytes())
}

/// `verb_exit_status`: a table of exit statuses (`NAME`, `STATUS`, `CLASS`),
/// the whole set when `args` is empty, or just the ones named (by name or by
/// number) otherwise. `STATUS` is right-aligned. A name or number that is
/// not a valid exit status is one error, printed to stderr, exit 1.
#[must_use]
pub fn exit_status(args: &[Vec<u8>]) -> Output {
    let mut table = Table::new(3);
    table.add_cell(header("name"));
    let status = table.add_cell(header("status"));
    table.add_cell(header("class"));
    table.set_align_percent(status, 100);

    if args.is_empty() {
        for &(code, name, cl) in exit_status::MAPPINGS {
            table.add_cell(text(name));
            table.add_cell(Cell::Int(i32::from(code)));
            table.add_cell(text(cl.as_str()));
        }
    } else {
        for arg in args {
            let Some(code) = exit_status::from_string(arg) else {
                return Output::error(b"Invalid exit status \"", arg, b"\".");
            };
            table.add_cell(text(exit_status::name(code).unwrap_or("-")));
            table.add_cell(Cell::Int(i32::from(code)));
            table.add_cell(text(exit_status::class(code).unwrap_or("-")));
        }
    }
    Output::ok(table.render())
}

/// The support label `add_arch()` gives architecture `a` (`native`,
/// `secondary` or `foreign`). The `uname` label is not reachable here (see
/// the [`crate::architecture`] note on `uname_architecture`).
fn arch_support(a: u32) -> &'static str {
    if a == architecture::native() {
        "native"
    } else if architecture::secondary() == Some(a) {
        "secondary"
    } else {
        "foreign"
    }
}

/// `add_arch()`: one architecture row (its name and support label).
fn add_arch(table: &mut Table, a: u32) {
    table.add_cell(text(architecture::to_string(a).unwrap_or("")));
    table.add_cell(text(arch_support(a)));
}

/// `verb_architectures`: a table of architectures (`NAME`, `SUPPORT`; the
/// hidden `id`/enum column upstream uses only for sorting is omitted). The
/// whole set in enum order when `args` is empty, or the ones named
/// (including the keywords `native`, `uname`, `secondary`) sorted by enum
/// value otherwise. An unknown name is one error, exit 1.
#[must_use]
pub fn architectures(args: &[Vec<u8>]) -> Output {
    let mut table = Table::new(2);
    table.add_cell(header("name"));
    table.add_cell(header("support"));

    if args.is_empty() {
        for a in 0..architecture::count() {
            add_arch(&mut table, a);
        }
    } else {
        let mut ids = Vec::with_capacity(args.len());
        for arg in args {
            let a = if arg.as_slice() == b"native" || arg.as_slice() == b"uname" {
                // uname_architecture() is not ported; it equals
                // native_architecture() in this environment.
                architecture::native()
            } else if arg.as_slice() == b"secondary" {
                match architecture::secondary() {
                    Some(a) => a,
                    None => return Output::message(b"No secondary architecture.\n"),
                }
            } else {
                match architecture::from_string(arg) {
                    Some(a) => a,
                    None => return Output::error(b"Architecture \"", arg, b"\" not known."),
                }
            };
            ids.push(a);
        }
        // `table_set_sort(table, 0)`: sort by the enum id, stably.
        ids.sort_unstable();
        for a in ids {
            add_arch(&mut table, a);
        }
    }
    Output::ok(table.render())
}

/// `table_add_capability()`: one capability row (its name, or `cap_???` when
/// unnamed, and its number).
fn add_capability(table: &mut Table, c: u32) {
    table.add_cell(text(capability::capability_to_name(c).unwrap_or("cap_???")));
    table.add_cell(Cell::Uint(c));
}

/// `verb_capabilities`: a table of capabilities (`NAME`, `NUMBER`; `NUMBER`
/// right-aligned). Every capability up to the running kernel's last one when
/// `args` is empty, or the ones named (by name or number) sorted by number
/// otherwise. A name or number beyond the last known capability is one
/// error, exit 1.
#[must_use]
pub fn capabilities(args: &[Vec<u8>]) -> Output {
    let mut table = Table::new(2);
    table.add_cell(header("name"));
    let number = table.add_cell(header("number"));
    table.set_align_percent(number, 100);

    // `last_cap = MAX(CAP_LAST_CAP, cap_last_cap())`.
    let last = capability::CAP_LAST_CAP.max(capability::cap_last_cap());

    if args.is_empty() {
        for c in 0..=last {
            add_capability(&mut table, c);
        }
    } else {
        let mut caps = Vec::with_capacity(args.len());
        for arg in args {
            match capability::capability_from_name(arg) {
                Some(c) if c <= last => caps.push(c),
                _ => return Output::error(b"Capability \"", arg, b"\" is not known."),
            }
        }
        // `table_set_sort(table, 1)`: sort by number, stably.
        caps.sort_unstable();
        for c in caps {
            add_capability(&mut table, c);
        }
    }
    Output::ok(table.render())
}
