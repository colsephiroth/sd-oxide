// SPDX-License-Identifier: LGPL-2.1-or-later
// Derived from posix/fnmatch.c and posix/fnmatch_loop.c of the GNU C Library:
// Copyright (C) 1991-2024 Free Software Foundation, Inc.
//! `fnmatch()` as the C library of the reference build does it: glibc
//! 2.39, `posix/fnmatch.c` and `posix/fnmatch_loop.c`, for bytes in the
//! "C" locale.
//!
//! systemd v263 calls `fnmatch()` with no flags or with `FNM_CASEFOLD`
//! wherever a condition takes a pattern (`ConditionHost=`,
//! `ConditionVersion=`, `ConditionOSRelease=`, `ConditionMachineTag=`,
//! `ConditionFirmware=`). This port keeps glibc's control flow, with its
//! corners, for exactly that use:
//!
//! - no `FNM_PATHNAME`, `FNM_PERIOD`, `FNM_NOESCAPE`, `FNM_LEADING_DIR` and
//!   no `FNM_EXTMATCH`: the branches for them are left out;
//! - the "C" locale: one byte is one character, `tolower()` changes `A` to
//!   `Z` only, the twelve character classes are the ASCII ones, the
//!   collation sequence is the byte value and there are no collating
//!   elements but the single characters (`[.a.]`) and no equivalence
//!   classes but the character itself (`[=a=]`). In another locale glibc
//!   answers differently;
//! - `POSIXLY_CORRECT` is not set, so `[^…]` negates like `[!…]`;
//! - a pattern or string ends at its first NUL byte, as a C string does.
//!
//! Corners kept from glibc, each met by the differential test: `[[:x:]]`
//! tests the character itself even with `FNM_CASEFOLD` while a plain
//! member is compared folded; a class name may hold `a` to `y` but not
//! `z`; a bracket without its `]` is the character `[`; a pattern that ends
//! in a backslash matches nothing.
//!
//! Verus proves that nothing here panics and that every loop and the
//! recursion end. What is matched is not specified in Verus; it is compared
//! with glibc through `systemd-analyze condition` of v263
//! (`tests/condition_differential.rs` in `sd-unit-file`).
//!
//! To check: `tools/verus.sh`.
// Verus proves the indexing in bounds and wants its own shapes of loops.
#![allow(
    clippy::indexing_slicing,
    clippy::assign_op_pattern,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_return,
    clippy::if_same_then_else
)]

use vstd::prelude::*;

verus! {

/// Longer patterns and strings are not matched (`fnmatch()` would need the
/// address space for them first).
pub const MAX_LEN: usize = 0x4000_0000;

/// `CHAR_CLASS_MAX_LENGTH`, glibc's `CHARCLASS_NAME_MAX`.
const CHAR_CLASS_MAX_LENGTH: usize = 2048;

/// `s[i]` of a C string: NUL at the end and after it.
fn at(s: &[u8], i: usize) -> (c: u8)
    ensures
        c == (if i < s.len() { s[i as int] } else { 0u8 }),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

/// `FOLD()` as a specification: the value `fold` returns.
pub open spec fn fold_spec(c: u8, casefold: bool) -> u8 {
    if casefold && c >= 65 && c <= 90 {
        (c + 32) as u8
    } else {
        c
    }
}

/// A pattern of only ordinary bytes: none is a NUL, a `*`, a `?`, a `[` or
/// a `\`. These are the patterns [`fct`] matches character by character,
/// without a wildcard, a bracket expression, an escape or an early end at
/// a NUL. Used only as a hypothesis in the proofs, not by the code.
pub open spec fn plain(pat: Seq<u8>) -> bool {
    forall|i: int|
        0 <= i < pat.len() ==> {
            let b = #[trigger] pat[i];
            b != 0 && b != 42 && b != 63 && b != 91 && b != 92
        }
}

/// No byte of `s` is a NUL. Used only as a hypothesis in the proofs.
pub open spec fn no_nul(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0
}

/// The remaining pattern from `p0` is a single `*` at the very end, and
/// `fct` is not stopping at the first `*`. Used only as a hypothesis in the
/// proofs.
pub open spec fn trailing_star(pat: Seq<u8>, p0: int, want_end: bool) -> bool {
    !want_end && 0 <= p0 < pat.len() && pat[p0] == 42 && p0 + 1 == pat.len()
}

/// `FOLD()`: `tolower()` of the "C" locale under `FNM_CASEFOLD`.
fn fold(c: u8, casefold: bool) -> (r: u8)
    ensures
        r == fold_spec(c, casefold),
{
    if casefold && c >= 65 && c <= 90 {
        c + 32
    } else {
        c
    }
}

/// The character classes of the "C" locale, in the order of the names in
/// [`class_of`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Alnum,
    Alpha,
    Blank,
    Cntrl,
    Digit,
    Graph,
    Lower,
    Print,
    Punct,
    Space,
    Upper,
    Xdigit,
}

/// `wctype()` of the "C" locale: the class a name stands for. `name` holds
/// the first bytes of the name and `len` is its whole length.
fn class_of(name: &[u8; 8], len: usize) -> Option<Class> {
    let n = name;
    if len == 5 {
        if n[0] == 97 && n[1] == 108 && n[2] == 110 && n[3] == 117 && n[4] == 109 {
            Some(Class::Alnum)
        } else if n[0] == 97 && n[1] == 108 && n[2] == 112 && n[3] == 104 && n[4] == 97 {
            Some(Class::Alpha)
        } else if n[0] == 98 && n[1] == 108 && n[2] == 97 && n[3] == 110 && n[4] == 107 {
            Some(Class::Blank)
        } else if n[0] == 99 && n[1] == 110 && n[2] == 116 && n[3] == 114 && n[4] == 108 {
            Some(Class::Cntrl)
        } else if n[0] == 100 && n[1] == 105 && n[2] == 103 && n[3] == 105 && n[4] == 116 {
            Some(Class::Digit)
        } else if n[0] == 103 && n[1] == 114 && n[2] == 97 && n[3] == 112 && n[4] == 104 {
            Some(Class::Graph)
        } else if n[0] == 108 && n[1] == 111 && n[2] == 119 && n[3] == 101 && n[4] == 114 {
            Some(Class::Lower)
        } else if n[0] == 112 && n[1] == 114 && n[2] == 105 && n[3] == 110 && n[4] == 116 {
            Some(Class::Print)
        } else if n[0] == 112 && n[1] == 117 && n[2] == 110 && n[3] == 99 && n[4] == 116 {
            Some(Class::Punct)
        } else if n[0] == 115 && n[1] == 112 && n[2] == 97 && n[3] == 99 && n[4] == 101 {
            Some(Class::Space)
        } else if n[0] == 117 && n[1] == 112 && n[2] == 112 && n[3] == 101 && n[4] == 114 {
            Some(Class::Upper)
        } else {
            None
        }
    } else if len == 6 {
        if n[0] == 120 && n[1] == 100 && n[2] == 105 && n[3] == 103 && n[4] == 105 && n[5] == 116 {
            Some(Class::Xdigit)
        } else {
            None
        }
    } else {
        None
    }
}

/// `_ISCTYPE()` of the "C" locale.
fn in_class(c: u8, class: Class) -> bool {
    let upper = c >= 65 && c <= 90;
    let lower = c >= 97 && c <= 122;
    let digit = c >= 48 && c <= 57;
    let graph = c >= 33 && c <= 126;
    match class {
        Class::Alnum => upper || lower || digit,
        Class::Alpha => upper || lower,
        Class::Blank => c == 9 || c == 32,
        Class::Cntrl => c < 32 || c == 127,
        Class::Digit => digit,
        Class::Graph => graph,
        Class::Lower => lower,
        Class::Print => c >= 32 && c <= 126,
        Class::Punct => graph && !(upper || lower || digit),
        Class::Space => (c >= 9 && c <= 13) || c == 32,
        Class::Upper => upper,
        Class::Xdigit => digit || (c >= 65 && c <= 70) || (c >= 97 && c <= 102),
    }
}

/// What a bracket expression does with one character.
enum Bracket {
    /// `return FNM_NOMATCH`
    Fail,
    /// No `]`: the `[` is an ordinary character (`goto normal_match`).
    Unterminated,
    /// The character is accepted; the pattern goes on at this index.
    Accepted(usize),
}

/// Reads a collating symbol `[.….]`. `p` is at the first `.`. Returns the
/// index after the closing `.]` and whether the symbol is one character;
/// `None` if the pattern ends first.
fn collating_symbol(pat: &[u8], p0: usize) -> (r: Option<(usize, bool)>)
    requires
        pat.len() <= MAX_LEN,
        p0 < pat.len(),
    ensures
        match r {
            Some((p, _)) => p0 < p && p <= pat.len(),
            None => true,
        },
{
    let mut p = p0;
    let mut c1: usize = 0;
    loop
        invariant
            pat.len() <= MAX_LEN,
            p0 <= p < pat.len(),
            c1 <= p - p0,
        decreases pat.len() - p,
    {
        p = p + 1;
        let c = at(pat, p);
        if c == 46 && at(pat, p + 1) == 93 {
            return Some((p + 2, c1 == 1));
        }
        if c == 0 {
            return None;
        }
        c1 = c1 + 1;
    }
}

/// The `case L_('[')` of glibc's `FCT()`, from after the `[`: does the
/// bracket expression at `p_init` accept the character `ch`?
fn bracket(pat: &[u8], p_init: usize, ch: u8, casefold: bool) -> (r: Bracket)
    requires
        pat.len() <= MAX_LEN,
        p_init <= pat.len(),
    ensures
        match r {
            Bracket::Accepted(p) => p_init < p && p <= pat.len(),
            _ => true,
        },
{
    let mut p = p_init;
    let not = at(pat, p) == 33 || at(pat, p) == 94;
    if not {
        p = p + 1;
    }
    let folded = fold(ch, casefold);
    let mut c = at(pat, p);
    p = p + 1;
    let mut matched = false;
    loop
        invariant_except_break
            pat.len() <= MAX_LEN,
            p_init < p <= pat.len() + 1,
            !matched,
        ensures
            pat.len() <= MAX_LEN,
            p_init < p <= pat.len() + 1,
        decreases pat.len() + 1 - p,
    {
        if p > pat.len() {
            // `c` was the NUL at the end.
            return Bracket::Unterminated;
        }
        // 0: the member is done, look for `]`. 1: `normal_bracket`.
        // 2: `c` is the character after a member that may start a range.
        let mut mode: u8 = 0;
        let mut cold: u8 = 0;
        if c == 92 {
            if at(pat, p) == 0 {
                return Bracket::Fail;
            }
            c = fold(at(pat, p), casefold);
            p = p + 1;
            mode = 1;
        } else if c == 91 && at(pat, p) == 58 {
            let startp = p;
            let mut name: [u8; 8] = [0u8; 8];
            let mut c1: usize = 0;
            let mut closed = false;
            loop
                invariant_except_break
                    pat.len() <= MAX_LEN,
                    startp <= p < pat.len(),
                    c1 <= CHAR_CLASS_MAX_LENGTH,
                    !closed,
                ensures
                    pat.len() <= MAX_LEN,
                    startp <= p <= pat.len(),
                    closed ==> startp < p,
                    !closed ==> p == startp,
                decreases CHAR_CLASS_MAX_LENGTH - c1,
            {
                if c1 == CHAR_CLASS_MAX_LENGTH {
                    // Too long for a class name: the pattern is ill-formed.
                    return Bracket::Fail;
                }
                p = p + 1;
                c = at(pat, p);
                if c == 58 && at(pat, p + 1) == 93 {
                    p = p + 2;
                    closed = true;
                    break;
                }
                if c < 97 || c >= 122 {
                    // Not a class name: an ordinary `[`.
                    p = startp;
                    break;
                }
                if c1 < 8 {
                    name[c1] = c;
                }
                c1 = c1 + 1;
            }
            if closed {
                match class_of(&name, c1) {
                    None => {
                        return Bracket::Fail;
                    },
                    Some(class) => {
                        if in_class(ch, class) {
                            matched = true;
                            break;
                        }
                    },
                }
                c = at(pat, p);
                p = p + 1;
            } else {
                c = 91;
                mode = 1;
            }
        } else if c == 91 && at(pat, p) == 61 {
            let member = at(pat, p + 1);
            if member == 0 || at(pat, p + 2) != 61 || at(pat, p + 3) != 93 {
                c = 91;
                mode = 1;
            } else {
                p = p + 4;
                if ch == member {
                    matched = true;
                    break;
                }
                c = at(pat, p);
                p = p + 1;
            }
        } else if c == 0 {
            return Bracket::Unterminated;
        } else {
            if c == 91 && at(pat, p) == 46 {
                let startp = p;
                match collating_symbol(pat, p) {
                    None => {
                        return Bracket::Fail;
                    },
                    Some((after, single)) => {
                        p = after;
                        let is_range = at(pat, p) == 45 && at(pat, p + 1) != 0;
                        if !single {
                            return Bracket::Fail;
                        }
                        let member = at(pat, startp + 1);
                        if !is_range && ch == member {
                            matched = true;
                            break;
                        }
                        cold = member;
                        c = at(pat, p);
                        p = p + 1;
                        mode = 2;
                    },
                }
            } else {
                c = fold(c, casefold);
                mode = 1;
            }
        }
        if mode == 1 {
            let is_range = at(pat, p) == 45 && at(pat, p + 1) != 0 && at(pat, p + 1) != 93;
            if !is_range && c == folded {
                matched = true;
                break;
            }
            cold = c;
            c = at(pat, p);
            p = p + 1;
            mode = 2;
        }
        if mode == 2 && c == 45 && at(pat, p) != 93 {
            if p > pat.len() {
                return Bracket::Fail;
            }
            let mut cend = at(pat, p);
            p = p + 1;
            if cend == 91 && at(pat, p) == 46 {
                let startp = p;
                match collating_symbol(pat, p) {
                    None => {
                        return Bracket::Fail;
                    },
                    Some((after, single)) => {
                        p = after;
                        if !single {
                            return Bracket::Fail;
                        }
                        cend = at(pat, startp + 1);
                    },
                }
            } else {
                if cend == 92 {
                    cend = at(pat, p);
                    if cend != 0 {
                        p = p + 1;
                    }
                }
                if cend == 0 {
                    return Bracket::Fail;
                }
                cend = fold(cend, casefold);
            }
            // The collation sequence of the "C" locale is the byte value.
            if cold <= folded && cold <= cend && folded <= cend {
                matched = true;
                break;
            }
            c = at(pat, p);
            p = p + 1;
        }
        if c == 93 {
            break;
        }
    }
    if !matched {
        if !not || p > pat.len() {
            return Bracket::Fail;
        }
        return Bracket::Accepted(p);
    }
    // `matched:` skip the rest of the bracket expression.
    loop
        invariant
            pat.len() <= MAX_LEN,
            p_init < p <= pat.len() + 1,
        decreases pat.len() + 1 - p,
    {
        if p > pat.len() {
            return Bracket::Unterminated;
        }
        c = at(pat, p);
        p = p + 1;
        if c == 93 {
            break;
        }
        if c == 0 {
            return Bracket::Unterminated;
        }
        if c == 92 {
            if at(pat, p) == 0 {
                return Bracket::Fail;
            }
            p = p + 1;
        } else if c == 91 && at(pat, p) == 58 {
            let startp = p;
            let mut c1: usize = 0;
            let mut closed = false;
            loop
                invariant_except_break
                    pat.len() <= MAX_LEN,
                    startp <= p < pat.len(),
                    c1 < CHAR_CLASS_MAX_LENGTH,
                    !closed,
                ensures
                    pat.len() <= MAX_LEN,
                    startp <= p < pat.len(),
                    closed ==> p + 2 <= pat.len(),
                    !closed ==> p == startp,
                decreases CHAR_CLASS_MAX_LENGTH - c1,
            {
                p = p + 1;
                c = at(pat, p);
                c1 = c1 + 1;
                if c1 == CHAR_CLASS_MAX_LENGTH {
                    return Bracket::Fail;
                }
                if c == 58 && at(pat, p + 1) == 93 {
                    closed = true;
                    break;
                }
                if c < 97 || c >= 122 {
                    // glibc: `p = startp - 2`, then `p += 2`.
                    p = startp;
                    break;
                }
            }
            if closed {
                p = p + 2;
            }
        } else if c == 91 && at(pat, p) == 61 {
            if at(pat, p + 1) == 0 {
                return Bracket::Fail;
            }
            if at(pat, p + 2) != 61 || at(pat, p + 3) != 93 {
                return Bracket::Fail;
            }
            p = p + 4;
        } else if c == 91 && at(pat, p) == 46 {
            match collating_symbol(pat, p) {
                None => {
                    return Bracket::Fail;
                },
                Some((after, _)) => {
                    p = after;
                },
            }
        }
    }
    if not || p > pat.len() {
        return Bracket::Fail;
    }
    Bracket::Accepted(p)
}

/// What glibc's `FCT()` returns.
enum Outcome {
    /// `FNM_NOMATCH`
    NoMatch,
    /// 0
    Match,
    /// 0, with `ends` filled in: the pattern reached a `*` at `p` with the
    /// string at `n`.
    Star { p: usize, n: usize },
}

/// glibc's `FCT()` (`internal_fnmatch()`): matches `pat` from `p0` against
/// `s` from `n0`. With `want_end` (`ends != NULL`) it stops at the first
/// `*`.
fn fct(pat: &[u8], p0: usize, s: &[u8], n0: usize, casefold: bool, want_end: bool) -> (r: Outcome)
    requires
        pat.len() <= MAX_LEN,
        s.len() <= MAX_LEN,
        p0 <= pat.len(),
        n0 <= s.len(),
    ensures
        match r {
            Outcome::Star { p, n } => p0 <= p && p < pat.len() && n <= s.len(),
            _ => true,
        },
        // A plain pattern (no `*`, `?`, `[`, `\` or NUL) matches character
        // by character: the match succeeds exactly when the remaining
        // pattern and the remaining string have the same length and fold
        // to each other byte for byte.
        (plain(pat@) && !want_end) ==> ((r is Match) == (pat@.len() as int - p0 as int
            == s@.len() as int - n0 as int && forall|k: int|
            0 <= k < pat@.len() as int - p0 as int ==> fold_spec(
                #[trigger] pat@[p0 as int + k],
                casefold,
            ) == fold_spec(s@[n0 as int + k], casefold))),
        // A pattern whose remaining part is a single trailing `*` matches
        // any string.
        trailing_star(pat@, p0 as int, want_end) ==> r is Match,
    decreases pat.len() - p0,
{
    let mut p = p0;
    let mut n = n0;
    loop
        invariant
            pat.len() <= MAX_LEN,
            s.len() <= MAX_LEN,
            p0 <= p <= pat.len(),
            n <= s.len(),
            // Maintains the plain-pattern match: the prefix consumed so far
            // advanced pattern and string together and folds equal.
            (plain(pat@) && !want_end) ==> (n0 <= n && p as int - p0 as int == n as int
                - n0 as int && forall|k: int|
                0 <= k < p as int - p0 as int ==> fold_spec(
                    #[trigger] pat@[p0 as int + k],
                    casefold,
                ) == fold_spec(s@[n0 as int + k], casefold)),
            // A single trailing `*` returns before the loop advances.
            trailing_star(pat@, p0 as int, want_end) ==> p == p0,
        ensures
            n <= s.len(),
            // The loop breaks only when the pattern ran out. A plain pattern
            // then consumed its whole remaining length folding equal to the
            // string, so the match reduces to the lengths being equal.
            (plain(pat@) && !want_end) ==> (p == pat@.len() && p as int - p0 as int == n as int
                - n0 as int && forall|k: int|
                0 <= k < pat@.len() as int - p0 as int ==> fold_spec(
                    #[trigger] pat@[p0 as int + k],
                    casefold,
                ) == fold_spec(s@[n0 as int + k], casefold)),
            // A single trailing `*` never breaks: it returns `Match` first.
            !trailing_star(pat@, p0 as int, want_end),
        decreases pat.len() - p,
    {
        let c0 = at(pat, p);
        if c0 == 0 {
            // The pattern ran out here. For a plain pattern that means the
            // whole remaining pattern was consumed (`p == pat.len()`), so the
            // carried prefix equality covers it all; a trailing `*` would not
            // have reached a NUL at `p0`.
            proof {
                assert((plain(pat@) && !want_end) ==> p == pat@.len()) by {
                    if plain(pat@) && !want_end && p < pat@.len() {
                        assert(pat@[p as int] != 0);
                    }
                }
                assert(!trailing_star(pat@, p0 as int, want_end)) by {
                    if trailing_star(pat@, p0 as int, want_end) {
                        assert(pat@[p0 as int] == 42);
                    }
                }
                if plain(pat@) && !want_end {
                    assert(forall|k: int|
                        0 <= k < pat@.len() as int - p0 as int ==> fold_spec(
                            #[trigger] pat@[p0 as int + k],
                            casefold,
                        ) == fold_spec(s@[n0 as int + k], casefold));
                }
            }
            break;
        }
        let start = p;
        p = p + 1;
        let mut c = fold(c0, casefold);
        if c == 63 {
            if n == s.len() {
                return Outcome::NoMatch;
            }
        } else if c == 92 {
            c = at(pat, p);
            if c == 0 {
                // A trailing backslash loses.
                return Outcome::NoMatch;
            }
            p = p + 1;
            c = fold(c, casefold);
            if n == s.len() || fold(s[n], casefold) != c {
                return Outcome::NoMatch;
            }
        } else if c == 42 {
            // A `*` cannot appear in a plain pattern: this branch is dead
            // under `plain`.
            proof {
                assert(c0 == pat@[start as int]);
                assert(!plain(pat@));
            }
            if want_end {
                return Outcome::Star { p: start, n };
            }
            // `for (c = *p++; c == '?' || c == '*'; c = *p++)`; here `p`
            // stays on `c`.
            c = at(pat, p);
            while c == 63 || c == 42
                invariant
                    pat.len() <= MAX_LEN,
                    start < p <= pat.len(),
                    n <= s.len(),
                    c == 0 || p < pat.len(),
                    !plain(pat@),
                    // A single trailing `*` makes the wildcard run empty.
                    trailing_star(pat@, p0 as int, want_end) ==> c == 0,
                decreases pat.len() - p,
            {
                if c == 63 {
                    if n == s.len() {
                        return Outcome::NoMatch;
                    }
                    n = n + 1;
                }
                p = p + 1;
                c = at(pat, p);
            }
            if c == 0 {
                // The wildcards end the pattern.
                return Outcome::Match;
            }
            let mut end: Option<(usize, usize)> = None;
            let mut found = false;
            // What a character must be for the rest to match at it; a
            // bracket expression is tried at every character.
            let any = c == 91;
            let mut first = c;
            if c == 92 {
                first = at(pat, p + 1);
            }
            first = fold(first, casefold);
            while n < s.len()
                invariant_except_break
                    pat.len() <= MAX_LEN,
                    s.len() <= MAX_LEN,
                    p0 <= start < p < pat.len(),
                    n <= s.len(),
                    !found,
                    end.is_none(),
                    !plain(pat@),
                    !trailing_star(pat@, p0 as int, want_end),
                ensures
                    n <= s.len(),
                    p0 <= start < p < pat.len(),
                    !plain(pat@),
                    !trailing_star(pat@, p0 as int, want_end),
                    match end {
                        Some((ep, en)) => p <= ep && ep < pat.len() && en <= s.len(),
                        None => true,
                    },
                decreases s.len() - n,
            {
                if any || fold(s[n], casefold) == first {
                    match fct(pat, p, s, n, casefold, true) {
                        Outcome::NoMatch => {},
                        Outcome::Match => {
                            found = true;
                        },
                        Outcome::Star { p: ep, n: en } => {
                            found = true;
                            end = Some((ep, en));
                        },
                    }
                    if found {
                        break;
                    }
                }
                n = n + 1;
            }
            if !found {
                // No match is possible with the wildcard.
                return Outcome::NoMatch;
            }
            match end {
                None => {
                    return Outcome::Match;
                },
                Some((ep, en)) => {
                    p = ep;
                    n = en;
                    continue;
                },
            }
        } else if c == 91 {
            // A `[` cannot appear in a plain pattern: this branch is dead
            // under `plain`.
            proof {
                assert(c0 == pat@[start as int]);
                assert(!plain(pat@));
            }
            if n == s.len() {
                return Outcome::NoMatch;
            }
            match bracket(pat, p, s[n], casefold) {
                Bracket::Fail => {
                    return Outcome::NoMatch;
                },
                Bracket::Unterminated => {
                    if fold(s[n], casefold) != 91 {
                        return Outcome::NoMatch;
                    }
                },
                Bracket::Accepted(after) => {
                    p = after;
                },
            }
        } else {
            if n == s.len() || c != fold(s[n], casefold) {
                // The ordinary-byte path: a plain pattern fails here exactly
                // because the remaining lengths differ or this character
                // (index `start - p0` of the remaining pattern) folds to a
                // different byte than the string's.
                proof {
                    if plain(pat@) && !want_end {
                        assert(c == fold_spec(pat@[start as int], casefold));
                        let k0 = start as int - p0 as int;
                        assert(pat@[p0 as int + k0] == pat@[start as int]);
                        if n < s.len() {
                            assert(s@[n0 as int + k0] == s@[n as int]);
                            assert(fold_spec(pat@[p0 as int + k0], casefold) != fold_spec(
                                s@[n0 as int + k0],
                                casefold,
                            ));
                        }
                    }
                }
                return Outcome::NoMatch;
            }
        }
        n = n + 1;
    }
    // The loop's `ensures` has already reduced the plain case to a length
    // comparison and ruled out a trailing `*`.
    if n == s.len() {
        Outcome::Match
    } else {
        Outcome::NoMatch
    }
}

/// The length of the C string in `s`: the index of the first NUL, or the
/// whole length when there is none.
fn c_len(s: &[u8]) -> (r: usize)
    ensures
        r <= s.len(),
        forall|j: int| 0 <= j < r ==> #[trigger] s[j] != 0,
        r < s.len() ==> s[r as int] == 0,
{
    let mut i: usize = 0;
    while i < s.len() && s[i] != 0
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] s[j] != 0,
        decreases s.len() - i,
    {
        i = i + 1;
    }
    i
}

/// `fnmatch(pattern, string, casefold ? FNM_CASEFOLD : 0) == 0` in the "C"
/// locale. glibc answers 0 or `FNM_NOMATCH` and nothing else for these
/// flags in this locale.
pub fn fnmatch(pattern: &[u8], string: &[u8], casefold: bool) -> (r: bool)
    ensures
        // `*` alone matches every string.
        (pattern@ == seq![42u8] && string.len() <= MAX_LEN) ==> r,
        // A pattern of only ordinary bytes (no `*`, `?`, `[`, `\` or NUL),
        // matched against a NUL-free string, matches it exactly when the two
        // are equal byte for byte after folding each (so, with folding off,
        // exactly when the string equals the pattern itself).
        (plain(pattern@) && no_nul(string@) && pattern.len() <= MAX_LEN && string.len()
            <= MAX_LEN) ==> (r == (pattern@.len() == string@.len() && forall|k: int|
            0 <= k < pattern@.len() ==> fold_spec(#[trigger] pattern@[k], casefold) == fold_spec(
                string@[k],
                casefold,
            ))),
{
    if pattern.len() > MAX_LEN || string.len() > MAX_LEN {
        return false;
    }
    let n = c_len(string);
    let s = vstd::slice::slice_subrange(string, 0, n);
    proof {
        // A NUL-free string is not cut short by `c_len`, so `s` is the whole
        // string and the plain-pattern property of `fct` carries over.
        assert(no_nul(string@) ==> s@ == string@) by {
            if no_nul(string@) {
                assert(n == string.len());
                assert(s@ =~= string@);
            }
        }
    }
    let res = fct(pattern, 0, s, 0, casefold, false);
    proof {
        if plain(pattern@) && no_nul(string@) {
            assert(forall|k: int|
                0 <= k < pattern@.len() ==> #[trigger] pattern@[k] == pattern@[0 + k]);
            assert((res is Match) == (pattern@.len() == string@.len() && forall|k: int|
                0 <= k < pattern@.len() ==> fold_spec(#[trigger] pattern@[k], casefold)
                    == fold_spec(string@[k], casefold)));
        }
    }
    match res {
        Outcome::Match => true,
        Outcome::NoMatch | Outcome::Star { .. } => false,
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::fnmatch;

    #[test]
    fn plain() {
        assert!(fnmatch(b"", b"", false));
        assert!(!fnmatch(b"", b"a", false));
        assert!(fnmatch(b"abc", b"abc", false));
        assert!(!fnmatch(b"abc", b"abC", false));
        assert!(fnmatch(b"abc", b"abC", true));
        assert!(fnmatch(b"a?c", b"abc", false));
        assert!(!fnmatch(b"a?c", b"ac", false));
        assert!(fnmatch(b"\\*", b"*", false));
        assert!(!fnmatch(b"a\\", b"a\\", false));
    }

    #[test]
    fn stars() {
        assert!(fnmatch(b"*", b"", false));
        assert!(fnmatch(b"*", b"anything", false));
        assert!(fnmatch(b"a*b*c", b"aXXbYYbZc", false));
        assert!(!fnmatch(b"a*b*c", b"aXXbYYbZ", false));
        assert!(fnmatch(b"*?*", b"x", false));
        assert!(!fnmatch(b"*?*", b"", false));
        assert!(fnmatch(b"*[0-9]", b"abc7", false));
        assert!(fnmatch(b"*.fc4[0-9]*", b"6.1.0-1.fc41.x86_64", false));
    }

    #[test]
    fn brackets() {
        assert!(fnmatch(b"[abc]", b"b", false));
        assert!(!fnmatch(b"[!abc]", b"b", false));
        assert!(!fnmatch(b"[^abc]", b"b", false));
        assert!(fnmatch(b"[a-c]", b"b", false));
        assert!(fnmatch(b"[]]", b"]", false));
        assert!(fnmatch(b"[[:digit:]]", b"7", false));
        assert!(!fnmatch(b"[[:nosuch:]]", b"7", false));
        assert!(fnmatch(b"[[.a.]-c]", b"b", false));
        assert!(fnmatch(b"[[=a=]]", b"a", false));
        assert!(fnmatch(b"[abc", b"[abc", false));
        assert!(!fnmatch(b"[abc", b"a", false));
        // The class looks at the character itself, a member is folded.
        assert!(!fnmatch(b"[[:upper:]]", b"a", true));
        assert!(fnmatch(b"[A]", b"a", true));
    }
}
