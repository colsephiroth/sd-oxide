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
//! - the path of every command is not empty: [`path::simplify`] gives a
//!   non-empty result for the non-empty executable, which is `/bin/sh` or a
//!   checked path.
//! - no argument holds a NUL byte, as long as no specifier expands to a
//!   value that holds one (`specifier::facts_no_nul`). The splitting and
//!   unescaping never add a NUL --- v263 refuses `\x00` and its kin, so
//!   `words::lemma_extract_no_nul` --- and a specifier value goes in only
//!   through `specifier::printf`, which `specifier::lemma_printf_no_nul`
//!   keeps NUL-free given NUL-free inputs. A NUL can therefore reach an
//!   argument only as part of a specifier's `Facts` value, which the model
//!   leaves unconstrained: so the claim is conditional, not absolute (e.g.
//!   `ExecStart=/bin/echo %m` with a machine-id value that holds a `\0`
//!   yields an argument with a NUL).
//! - the loops end because each word takes at least a byte: whenever
//!   [`next_word`] returns a word the cursor strictly advances
//!   (`words::lemma_extract_moves`), so the budget of one round per byte of
//!   the value is never exhausted before the input is.
//!
//! Not proved:
//!
//! - what else [`parse_exec`] returns: which words, in which order. The
//!   differential test (`tests/settings_differential.rs`) compares it with
//!   v263;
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
#[cfg(verus_keep_ghost)]
use sd_verified::json::has_no_nul;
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
        // No word `extract_first_word()` returns holds a NUL byte: see
        // `words::lemma_extract_no_nul`.
        r matches Ok(w) ==> (w.word matches Some(x) ==> has_no_nul(x@)),
        // A word takes at least one byte: when there is one, the cursor
        // strictly moves. See `words::lemma_extract_moves`.
        r matches Ok(w) ==> (w.word matches Some(_) ==> (w.next matches Some(j) ==> at < j)),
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
    let e = words::extract(rest, &seps, &strict);
    proof {
        words::lemma_extract_no_nul(rest@, seps@, strict);
        words::lemma_extract_moves(rest@, seps@, strict);
    }
    match e {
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
    let e = words::extract(rest, &seps, &relaxed);
    proof {
        words::lemma_extract_no_nul(rest@, seps@, relaxed);
        words::lemma_extract_moves(rest@, seps@, relaxed);
    }
    match e {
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

/// Every argument of a command holds no NUL byte.
pub open spec fn argv_no_nul(cmd: Command) -> bool {
    forall|m: int| 0 <= m < cmd.argv@.len() ==> has_no_nul(#[trigger] cmd.argv@[m]@)
}

/// Every element of `args` holds no NUL byte.
pub open spec fn args_no_nul(args: Seq<Vec<u8>>) -> bool {
    forall|m: int| 0 <= m < args.len() ==> has_no_nul(#[trigger] args[m]@)
}

/// A slice of a NUL-free sequence holds no NUL byte.
proof fn lemma_subrange_no_nul(s: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
        has_no_nul(s),
    ensures
        has_no_nul(s.subrange(a, b)),
{
    assert forall|k: int| 0 <= k < s.subrange(a, b).len() implies #[trigger] s.subrange(a, b)[k] != 0 by {
        assert(s.subrange(a, b)[k] == s[a + k]);
    }
}

/// Pushing a NUL-free argument onto NUL-free `args` keeps them NUL-free.
proof fn lemma_args_push_no_nul(args: Seq<Vec<u8>>, x: Vec<u8>)
    requires
        args_no_nul(args),
        has_no_nul(x@),
    ensures
        args_no_nul(args.push(x)),
{
    assert forall|m: int| 0 <= m < args.push(x).len() implies has_no_nul(#[trigger] args.push(x)[m]@) by {
        if m < args.len() {
            assert(args.push(x)[m] == args[m]);
        } else {
            assert(args.push(x)[m] == x);
        }
    }
}

/// Pushing a command whose arguments are NUL-free onto NUL-free `commands`
/// keeps every command's arguments NUL-free.
proof fn lemma_commands_push_argv_no_nul(commands: Seq<Command>, cmd: Command)
    requires
        forall|k: int| 0 <= k < commands.len() ==> argv_no_nul(#[trigger] commands[k]),
        argv_no_nul(cmd),
    ensures
        forall|k: int| 0 <= k < commands.push(cmd).len() ==> argv_no_nul(#[trigger] commands.push(cmd)[k]),
{
    assert forall|k: int| 0 <= k < commands.push(cmd).len() implies argv_no_nul(#[trigger] commands.push(cmd)[k]) by {
        if k < commands.len() {
            assert(commands.push(cmd)[k] == commands[k]);
        } else {
            assert(commands.push(cmd)[k] == cmd);
        }
    }
}

/// Pushing a command whose path is non-empty keeps every command's path
/// non-empty.
proof fn lemma_commands_push_path(commands: Seq<Command>, cmd: Command)
    requires
        forall|k: int| 0 <= k < commands.len() ==> 0 < (#[trigger] commands[k]).path@.len(),
        0 < cmd.path@.len(),
    ensures
        forall|k: int| 0 <= k < commands.push(cmd).len() ==> 0 < (#[trigger] commands.push(cmd)[k]).path@.len(),
{
    assert forall|k: int| 0 <= k < commands.push(cmd).len() implies 0 < (#[trigger] commands.push(cmd)[k]).path@.len() by {
        if k < commands.len() {
            assert(commands.push(cmd)[k] == commands[k]);
        } else {
            assert(commands.push(cmd)[k] == cmd);
        }
    }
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
        // The path of every command is not empty (systemd.service(5): the
        // first item becomes the command to execute). See `path::simplify`,
        // whose output is non-empty for a non-empty input.
        forall|k: int| 0 <= k < r.commands@.len() ==> 0 < (#[trigger] r.commands@[k]).path@.len(),
        // No argument holds a NUL byte, provided no specifier expands to a
        // value that contains one. The splitting and unescaping never add a
        // NUL (`words::lemma_extract_no_nul`, v263 refuses `\x00`); a NUL can
        // reach an argument only through a specifier's `Facts` value, which
        // the model leaves unconstrained. See `specifier::facts_no_nul` and
        // `specifier::lemma_printf_no_nul`.
        specifier::facts_no_nul(Table::UnitFull, scope, *facts) ==> forall|k: int|
            0 <= k < r.commands@.len() ==> argv_no_nul(#[trigger] r.commands@[k]),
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
            forall|k: int| 0 <= k < commands@.len() ==> 0 < (#[trigger] commands@[k]).path@.len(),
            specifier::facts_no_nul(Table::UnitFull, scope, *facts) ==> forall|k: int|
                0 <= k < commands@.len() ==> argv_no_nul(#[trigger] commands@[k]),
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
                    let a0 = vec![b'-', b's', b'h'];
                    proof {
                        assert(has_no_nul(a0@));
                        lemma_args_push_no_nul(args@, a0);
                    }
                    args.push(a0);
                } else {
                    let a0 = vec![b's', b'h'];
                    proof {
                        assert(has_no_nul(a0@));
                        lemma_args_push_no_nul(args@, a0);
                    }
                    args.push(a0);
                }
                if f.len() > 0 {
                    let fa = copy(f);
                    proof {
                        lemma_subrange_no_nul(firstword@, prefix.len as int, firstword@.len() as int);
                        lemma_args_push_no_nul(args@, fa);
                    }
                    args.push(fa);
                }
            } else {
                exe = match specifier::printf(f, specifier::PATH_PRINTF_MAX, Table::UnitFull, scope, facts) {
                    Err(_) => {
                        return failed(commands, ignore);
                    },
                    Ok(e) => e,
                };
                // The executable, once expanded, holds no NUL byte unless a
                // specifier did (the model does not rule that out): see
                // `specifier::lemma_printf_no_nul`.
                assert(specifier::facts_no_nul(Table::UnitFull, scope, *facts) ==> has_no_nul(exe@)) by {
                    if specifier::facts_no_nul(Table::UnitFull, scope, *facts) {
                        lemma_subrange_no_nul(firstword@, prefix.len as int, firstword@.len() as int);
                        specifier::lemma_printf_no_nul(
                            f@,
                            Seq::empty(),
                            false,
                            specifier::PATH_PRINTF_MAX as int,
                            Table::UnitFull,
                            scope,
                            *facts,
                        );
                    }
                }
                // Empty path, special characters, a directory, or neither
                // a valid executable name nor an absolute path.
                if exe.len() == 0 || !sd_verified::utf8::utf8_valid(exe.as_slice()) || !lexer::string_is_safe(exe.as_slice())
                    || implies_directory(exe.as_slice()) || !filename_or_absolute_path_is_valid(
                    exe.as_slice(),
                ) {
                    return failed(commands, ignore);
                }
                if !prefix.separate_argv0 {
                    let a0 = copy(exe.as_slice());
                    proof {
                        if specifier::facts_no_nul(Table::UnitFull, scope, *facts) {
                            lemma_args_push_no_nul(args@, a0);
                        }
                    }
                    args.push(a0);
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
                    forall|k: int| 0 <= k < commands@.len() ==> 0 < (#[trigger] commands@[k]).path@.len(),
                    specifier::facts_no_nul(Table::UnitFull, scope, *facts) ==> forall|k: int|
                        0 <= k < commands@.len() ==> argv_no_nul(#[trigger] commands@[k]),
                    specifier::facts_no_nul(Table::UnitFull, scope, *facts) ==> args_no_nul(args@),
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
                        let semi = vec![b';'];
                        proof {
                            assert(has_no_nul(semi@));
                            if specifier::facts_no_nul(Table::UnitFull, scope, *facts) {
                                lemma_args_push_no_nul(args@, semi);
                            }
                        }
                        args.push(semi);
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
                                // The expanded argument holds no NUL unless a
                                // specifier did: `specifier::lemma_printf_no_nul`.
                                proof {
                                    if specifier::facts_no_nul(Table::UnitFull, scope, *facts) {
                                        specifier::lemma_printf_no_nul(
                                            word@,
                                            Seq::empty(),
                                            false,
                                            specifier::LONG_LINE_MAX as int,
                                            Table::UnitFull,
                                            scope,
                                            *facts,
                                        );
                                        lemma_args_push_no_nul(args@, resolved);
                                    }
                                }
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
            // The executable is `/bin/sh` or a non-empty, checked path, so
            // the simplified path of the command is not empty.
            assert(exe@.len() > 0);
            let cmd = Command { path: path::simplify(exe.as_slice()), argv: args, prefix };
            proof {
                lemma_commands_push_path(commands@, cmd);
                if specifier::facts_no_nul(Table::UnitFull, scope, *facts) {
                    lemma_commands_push_argv_no_nul(commands@, cmd);
                }
            }
            commands.push(cmd);
        }
        if !semicolon || fuel == 0 {
            return ExecLine { commands, end: ExecEnd::Done, logged };
        }
        fuel -= 1;
    }
}

} // verus!
