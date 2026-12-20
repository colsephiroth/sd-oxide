// SPDX-License-Identifier: LGPL-2.1-or-later
//! Command lines: the value of `ExecStart=` and its relatives split into
//! commands, each with its prefixes, executable and arguments. A port of
//! `config_parse_exec()` in systemd v263's `src/core/load-fragment.c`, with
//! `extract_first_word_and_warn()` from `src/shared/conf-parser.c`, and
//! `path_implies_directory()`, `filename_is_valid()` and
//! `filename_or_absolute_path_is_valid()` from `src/basic/path-util.c`.
//!
//! The work is done by code that is verified elsewhere: words are split by
//! `words::extract()`, prefixes read by `parse::exec_prefix()`, separators
//! found by `parse::exec_separator()`, and specifiers expanded by
//! `specifier::printf()`. This file is the loop around them.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`implies_directory`] and [`filename_is_valid`] return exactly their
//!   specifications.
//!
//! - of every result of [`parse_exec`], whatever the words and specifiers
//!   are (`exec_line_wf()`): no command is without an `argv[0]`
//!   (systemd.service(5): "the first item becomes the command to execute,
//!   and the subsequent items the arguments"); a command has at most three
//!   arguments more than the value has bytes, and a line at most one
//!   command more; and a line that ended badly was logged about.
//!
//! Not proved:
//!
//! - what else [`parse_exec`] returns: which words, in which order. The
//!   differential test (`tests/settings_differential.rs`) compares it with
//!   v263;
//! - that no argument holds a NUL byte, and that the path of a command is
//!   not empty: both hang on what `words::extract()`, `specifier::printf()`
//!   and `path::simplify()` return, which their own specifications do not
//!   say in that form;
//! - that its loops end for the reason upstream's do. Each is given one
//!   round per byte of the value plus one, which is more than a loop that
//!   takes at least a byte per round needs, and stops when that runs out.
//!   That `words::extract()` takes at least a byte whenever it returns a
//!   word is not proved.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::byte_char_slices
, clippy::manual_map, clippy::while_let_loop)]
#![allow(
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::len_zero,
    clippy::needless_return,
    clippy::question_mark
)]

use crate::lexer;
use crate::parse::{self, ExecPrefix, Separator};
use crate::path;
use crate::resolve::Scope;
use crate::specifier::{self, Facts, Table};
use crate::words::{self, Extracted, Opts};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `NAME_MAX`
pub const NAME_MAX: usize = 255;

/// One command of a command line.
pub struct Command {
    /// The executable, simplified. `/bin/sh` with the `|` prefix.
    pub path: Vec<u8>,
    pub argv: Vec<Vec<u8>>,
    /// The prefixes; `len` is of no further use.
    pub prefix: ExecPrefix,
}

/// How reading a command line ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExecEnd {
    /// At its end.
    Done,
    /// At something wrong that upstream logs and passes over: the rest of
    /// the line is ignored.
    Ignored,
    /// At something wrong in a command without the `-` prefix:
    /// `-ENOEXEC`, the unit has a bad setting.
    Fatal,
}

/// What `config_parse_exec()` makes of a value that is not empty.
pub struct ExecLine {
    /// The commands to add, also when the line ended badly.
    pub commands: Vec<Command>,
    pub end: ExecEnd,
    /// Upstream logs something about this line, at notice level or above.
    pub logged: bool,
}

pub open spec fn implies_directory_spec(p: Seq<u8>) -> bool {
    let n = p.len() as int;
    ||| (n == 1 && p[0] == b'.')
    ||| (n == 2 && p[0] == b'.' && p[1] == b'.')
    ||| (n >= 1 && p[n - 1] == b'/')
    ||| (n >= 2 && p[n - 2] == b'/' && p[n - 1] == b'.')
    ||| (n >= 3 && p[n - 3] == b'/' && p[n - 2] == b'.' && p[n - 1] == b'.')
}

/// `path_implies_directory()`: `.`, `..`, or ending in `/`, `/.` or `/..`.
// port: src/basic/path-util.c path_implies_directory tested=settings_differential
pub fn implies_directory(p: &[u8]) -> (r: bool)
    ensures
        r == implies_directory_spec(p@),
{
    let n = p.len();
    (n == 1 && p[0] == b'.') || (n == 2 && p[0] == b'.' && p[1] == b'.') || (n >= 1 && p[n - 1] == b'/') || (n >= 2
        && p[n - 2] == b'/' && p[n - 1] == b'.') || (n >= 3 && p[n - 3] == b'/' && p[n - 2] == b'.' && p[n - 1]
        == b'.')
}

pub open spec fn filename_is_valid_spec(p: Seq<u8>) -> bool {
    &&& 0 < p.len() <= NAME_MAX
    &&& p != seq![b'.']
    &&& p != seq![b'.', b'.']
    &&& forall|i: int| 0 <= i < p.len() ==> p[i] != b'/'
}

/// `filename_is_valid()`: not empty, not `.` or `..`, no slash, at most
/// `NAME_MAX` bytes.
// port: src/basic/path-util.c filename_is_valid tested=settings_differential
pub fn filename_is_valid(p: &[u8]) -> (r: bool)
    ensures
        r == filename_is_valid_spec(p@),
{
    let n = p.len();
    if n == 0 || n > NAME_MAX {
        return false;
    }
    if n == 1 && p[0] == b'.' {
        assert(p@ =~= seq![b'.']);
        return false;
    }
    if n == 2 && p[0] == b'.' && p[1] == b'.' {
        assert(p@ =~= seq![b'.', b'.']);
        return false;
    }
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == p.len(),
            forall|j: int| 0 <= j < i ==> p[j] != b'/',
        decreases n - i,
    {
        if p[i] == b'/' {
            return false;
        }
        i += 1;
    }
    assert(p@ != seq![b'.']) by {
        if p@ == seq![b'.'] {
            assert(p@.len() == 1 && p@[0] == b'.');
        }
    }
    assert(p@ != seq![b'.', b'.']) by {
        if p@ == seq![b'.', b'.'] {
            assert(p@.len() == 2 && p@[0] == b'.' && p@[1] == b'.');
        }
    }
    true
}

/// `filename_or_absolute_path_is_valid()`
// port: src/basic/path-util.h filename_or_absolute_path_is_valid tested=settings_differential
pub fn filename_or_absolute_path_is_valid(p: &[u8]) -> bool {
    if p.len() > 0 && p[0] == b'/' {
        path::is_valid(p)
    } else {
        filename_is_valid(p)
    }
}

fn copy(s: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == s@,
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        i += 1;
        assert(out@ =~= s@.subrange(0, i as int));
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);
    out
}

/// A word and where the cursor is left, `None` for upstream's `NULL`.
struct Word {
    word: Option<Vec<u8>>,
    next: Option<usize>,
}

/// `extract_first_word_and_warn()` with `EXTRACT_UNQUOTE|EXTRACT_CUNESCAPE`
/// at `s[at..]`. An escape sequence that is not known is kept as written,
/// which sets `logged`; quotes that do not close are an error.
fn next_word(s: &[u8], at: usize, logged: &mut bool) -> (r: Result<Word, ()>)
    requires
        at <= s.len(),
    ensures
        r matches Ok(w) ==> (w.next matches Some(j) ==> at <= j <= s.len()),
{
    let seps = [b' ', b'\t', b'\n', b'\r'];
    let strict = Opts {
        relax: false,
        cunescape: true,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote: true,
        dont_coalesce_separators: false,
        retain_escape: false,
        retain_separators: false,
    };
    let rest = slice_subrange(s, at, s.len());
    match words::extract(rest, &seps, &strict) {
        Extracted::Done { word, next } => {
            return Ok(
                Word {
                    word,
                    next: match next {
                        Some(j) => Some(at + j),
                        None => None,
                    },
                },
            );
        },
        Extracted::Failed { .. } => {},
    }
    // Retry it with EXTRACT_UNESCAPE_RELAX.
    let relaxed = Opts { unescape_relax: true, ..strict };
    *logged = true;
    match words::extract(rest, &seps, &relaxed) {
        Extracted::Done { word, next } => Ok(
            Word {
                word,
                next: match next {
                    Some(j) => Some(at + j),
                    None => None,
                },
            },
        ),
        Extracted::Failed { .. } => Err(()),
    }
}

/// What holds of every command line that was read, for a value of `n`
/// bytes:
/// - no command is without arguments: there is an `argv[0]`, as `execve()`
///   and upstream's `exec_command_dump()` expect;
/// - a command has at most `n + 3` arguments and a line at most `n + 1`
///   commands, so the result is no larger than the value warrants;
/// - a line that did not end well was logged about.
pub open spec fn exec_line_wf(r: ExecLine, n: int) -> bool {
    &&& r.commands@.len() <= n + 1
    &&& forall|k: int| 0 <= k < r.commands@.len() ==> 1 <= (#[trigger] r.commands@[k]).argv@.len() <= n + 3
    &&& r.end != ExecEnd::Done ==> r.logged
}

fn failed(commands: Vec<Command>, ignore: bool) -> (r: ExecLine)
    ensures
        r.commands == commands,
        r.logged,
        r.end != ExecEnd::Done,
{
    ExecLine { commands, end: if ignore {
        ExecEnd::Ignored
    } else {
        ExecEnd::Fatal
    }, logged: true }
}

/// `config_parse_exec()` for a value that is not empty: the commands of
/// `rvalue`, for the unit and the manager that `scope` and `facts` describe.
///
/// Proved of the result, whatever the words and the specifiers are: see
/// `exec_line_wf()`.
// port: src/core/load-fragment.c config_parse_exec tested=settings_differential
pub fn parse_exec(rvalue: &[u8], scope: Scope, facts: &Facts) -> (r: ExecLine)
    ensures
        exec_line_wf(r, rvalue@.len() as int),
{
    let mut commands: Vec<Command> = Vec::new();
    let mut logged = false;
    let mut p: Option<usize> = Some(0);
    let mut fuel = rvalue.len();
    loop
        invariant
            p matches Some(i) ==> i <= rvalue.len(),
            commands@.len() + fuel <= rvalue@.len(),
            forall|k: int|
                0 <= k < commands@.len() ==> 1 <= (#[trigger] commands@[k]).argv@.len() <= rvalue@.len() + 3,
        decreases fuel,
    {
        let at = match p {
            Some(i) => i,
            None => {
                return ExecLine { commands, end: ExecEnd::Done, logged };
            },
        };
        let first = match next_word(rvalue, at, &mut logged) {
            Err(_) => {
                return ExecLine { commands, end: ExecEnd::Ignored, logged: true };
            },
            Ok(w) => w,
        };
        p = first.next;
        let firstword = match first.word {
            None => {
                return ExecLine { commands, end: ExecEnd::Done, logged };
            },
            Some(w) => w,
        };
        let mut semicolon = false;
        // A lone ";" is a separator. Let's make sure we don't treat it as
        // an executable name.
        if firstword.len() == 1 && firstword[0] == b';' {
            semicolon = true;
        } else {
            let prefix = parse::exec_prefix(firstword.as_slice());
            let f = slice_subrange(firstword.as_slice(), prefix.len, firstword.len());
            if prefix.ambient_hack {
                // "The !! modifier ... is no longer supported and is now ignored."
                logged = true;
            }
            let ignore = prefix.ignore_failure;
            let mut args: Vec<Vec<u8>> = Vec::new();
            let exe: Vec<u8>;
            if prefix.via_shell {
                // _PATH_BSHELL
                exe = vec![b'/', b'b', b'i', b'n', b'/', b's', b'h'];
                if prefix.separate_argv0 {
                    args.push(vec![b'-', b's', b'h']);
                } else {
                    args.push(vec![b's', b'h']);
                }
                if f.len() > 0 {
                    args.push(copy(f));
                }
            } else {
                exe = match specifier::printf(f, specifier::PATH_PRINTF_MAX, Table::UnitFull, scope, facts) {
                    Err(_) => {
                        return failed(commands, ignore);
                    },
                    Ok(e) => e,
                };
                // Empty path, special characters, a directory, or neither
                // a valid executable name nor an absolute path.
                if exe.len() == 0 || !sd_verified::utf8::utf8_valid(exe.as_slice()) || !lexer::string_is_safe(exe.as_slice())
                    || implies_directory(exe.as_slice()) || !filename_or_absolute_path_is_valid(
                    exe.as_slice(),
                ) {
                    return failed(commands, ignore);
                }
                if !prefix.separate_argv0 {
                    args.push(copy(exe.as_slice()));
                }
            }
            let mut inner = rvalue.len();
            loop
                invariant_except_break
                    args@.len() + inner <= rvalue@.len() + 2,
                invariant
                    p matches Some(i) ==> i <= rvalue.len(),
                    commands@.len() + fuel <= rvalue@.len(),
                    forall|k: int|
                        0 <= k < commands@.len() ==> 1 <= (#[trigger] commands@[k]).argv@.len() <= rvalue@.len()
                            + 3,
                ensures
                    args@.len() <= rvalue@.len() + 3,
                decreases inner,
            {
                let i = match p {
                    Some(i) => i,
                    None => {
                        break ;
                    },
                };
                if i >= rvalue.len() {
                    break ;
                }
                match parse::exec_separator(rvalue, i) {
                    Separator::Semicolon => {
                        p = Some(sd_verified::ascii::skip_blanks(rvalue, i + 1));
                        semicolon = true;
                        break ;
                    },
                    Separator::Escaped => {
                        p = Some(sd_verified::ascii::skip_blanks(rvalue, i + 2));
                        args.push(vec![b';']);
                    },
                    Separator::No => {
                        let w = match next_word(rvalue, i, &mut logged) {
                            Err(_) => {
                                return failed(commands, ignore);
                            },
                            Ok(w) => w,
                        };
                        p = w.next;
                        let word = match w.word {
                            None => {
                                break ;
                            },
                            Some(word) => word,
                        };
                        match specifier::printf(
                            word.as_slice(),
                            specifier::LONG_LINE_MAX,
                            Table::UnitFull,
                            scope,
                            facts,
                        ) {
                            Err(_) => {
                                return failed(commands, ignore);
                            },
                            Ok(resolved) => {
                                args.push(resolved);
                            },
                        }
                    },
                }
                if inner == 0 {
                    break ;
                }
                inner -= 1;
            }
            if args.len() == 0 {
                // Empty executable name or zeroeth argument
                return failed(commands, ignore);
            }
            commands.push(Command { path: path::simplify(exe.as_slice()), argv: args, prefix });
        }
        if !semicolon || fuel == 0 {
            return ExecLine { commands, end: ExecEnd::Done, logged };
        }
        fuel -= 1;
    }
}

} // verus!
