// SPDX-License-Identifier: LGPL-2.1-or-later
//! Names and assignments of environment variables, from systemd v263's
//! `src/basic/env-util.c`, and the settings that are a list of words with
//! specifiers in them, from `src/core/load-fragment.c`:
//!
//! - `PassEnvironment=` and `UnsetEnvironment=` ([`names_parse`]);
//! - `ExecSearchPath=` ([`search_path_parse`]).
//!
//! `settings.rs` stores the results and logs what is refused.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`name_is_valid`] and [`assignment_is_valid`] accept exactly
//!   `name_valid_spec()` and `assignment_valid_spec()`: a name has only
//!   letters, digits and `_`, so no `=`, is not empty, and does not start
//!   with a digit;
//! - a list keeps what was there before it, in its order. What is added
//!   comes from the words of the value and is in their order; every
//!   added name is valid and none is there twice, and no word that is valid
//!   goes missing (`only_from_words`, `none_missing`). A search path is
//!   added up to the first entry that will not do, one path for each word.
//!
//! Not proved: that the specifications are what upstream does. The
//! differential test (`tests/settings_differential.rs`) compares the lists
//! with v263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(clippy::indexing_slicing, clippy::byte_char_slices, clippy::manual_range_contains, clippy::len_zero)]

use crate::path::{self, PathProblem};
use crate::resolve::{contains, Scope};
#[cfg(verus_keep_ghost)]
use crate::resolve::no_dups;
use crate::specifier::{self, Facts, PrintfError, Table};
use crate::words::{extract_at, NextWord, Opts};
#[cfg(verus_keep_ghost)]
use crate::words::{cursor, rest_words, words_spec};
use sd_verified::bytes::find_first;
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::{index, lemma_views_push, views};
use sd_verified::utf8::utf8_valid;
#[cfg(verus_keep_ghost)]
use sd_verified::utf8::utf8_valid_spec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `sysconf(_SC_ARG_MAX)` with the usual 8M stack limit.
pub const ARG_MAX: usize = 2 * 1024 * 1024;

// ---------------------------------------------------------------------------
// Names and assignments.
// ---------------------------------------------------------------------------
/// `VALID_BASH_ENV_NAME_CHARS`
pub open spec fn name_char(c: u8) -> bool {
    (b'a' <= c <= b'z') || (b'A' <= c <= b'Z') || (b'0' <= c <= b'9') || c == b'_'
}

pub open spec fn name_valid_spec(s: Seq<u8>) -> bool {
    &&& 0 < s.len() <= ARG_MAX - 2
    &&& !(b'0' <= s[0] <= b'9')
    &&& forall|i: int| 0 <= i < s.len() ==> name_char(#[trigger] s[i])
}

/// A valid name, the first `=`, and a value that is UTF-8.
pub open spec fn assignment_valid_spec(s: Seq<u8>) -> bool {
    let eq = index(s, b'=');
    &&& 0 <= eq
    &&& s.len() < ARG_MAX
    &&& name_valid_spec(s.subrange(0, eq))
    &&& utf8_valid_spec(s.subrange(eq + 1, s.len() as int), 0)
}

/// `env_name_is_valid()`
// port: src/basic/env-util.c env_name_is_valid tested=settings_differential
// port: src/basic/env-util.c env_name_is_valid_n tested=settings_differential
pub fn name_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r == name_valid_spec(s@),
        // A name is no assignment.
        r ==> index(s@, b'=') == -1,
{
    if s.len() == 0 || (b'0' <= s[0] && s[0] <= b'9') || s.len() > ARG_MAX - 2 {
        return false;
    }
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> name_char(#[trigger] s[j]),
        decreases s.len() - i,
    {
        let c = s[i];
        if !((b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') || c == b'_') {
            return false;
        }
        i += 1;
    }
    proof {
        sd_verified::bytes::lemma_index(s@, b'=');
        let eq = index(s@, b'=');
        if eq != -1 {
            assert(name_char(s@[eq]));
        }
    }
    true
}

/// `env_assignment_is_valid()`, with `env_value_is_valid()`. The limit of
/// the value alone, `ARG_MAX - 3`, follows from the one of the whole.
// port: src/basic/env-util.c env_assignment_is_valid tested=settings_differential
// port: src/basic/env-util.c env_value_is_valid tested=settings_differential
pub fn assignment_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r == assignment_valid_spec(s@),
{
    let found = find_first(s, s.len(), b'=');
    assert(s@.subrange(0, s.len() as int) =~= s@);
    match found {
        None => false,
        Some(eq) => name_is_valid(slice_subrange(s, 0, eq)) && utf8_valid(slice_subrange(s, eq + 1, s.len()))
            && s.len() < ARG_MAX,
    }
}

// ---------------------------------------------------------------------------
// PassEnvironment= and UnsetEnvironment=
// ---------------------------------------------------------------------------
/// The flags of `extract_first_word()` for the settings here.
pub open spec fn opts_spec(unquote: bool, cunescape: bool, dont_coalesce_separators: bool) -> Opts {
    Opts {
        relax: false,
        cunescape,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote,
        dont_coalesce_separators,
        retain_escape: false,
        retain_separators: false,
    }
}

fn opts(unquote: bool, cunescape: bool, dont_coalesce_separators: bool) -> (o: Opts)
    ensures
        o == opts_spec(unquote, cunescape, dont_coalesce_separators),
{
    Opts {
        relax: false,
        cunescape,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote,
        dont_coalesce_separators,
        retain_escape: false,
        retain_separators: false,
    }
}

/// Why a word of a list, or the rest of the list, is not used.
pub enum Complaint {
    /// The next word cannot be extracted, which ends the list.
    Unreadable,
    /// The specifiers of this word cannot be replaced.
    Unresolved { word: Vec<u8>, error: PrintfError },
    /// This is no name, nor an assignment where one may be.
    Invalid(Vec<u8>),
}

pub struct NameList {
    pub list: Vec<Vec<u8>>,
    /// In the order they came up.
    pub complaints: Vec<Complaint>,
}

/// The words of the value of `PassEnvironment=`, or of `UnsetEnvironment=`
/// if there may be assignments: those before the first one that cannot be
/// read.
pub open spec fn name_words(s: Seq<u8>, assignments: bool) -> Seq<Seq<u8>> {
    words_spec(s, seq![b' ', b'\t', b'\n', b'\r'], opts_spec(true, assignments, false))
}

/// What a word adds to the list: itself with its specifiers replaced, if
/// that is a name, or an assignment where one may be.
pub open spec fn name_of(word: Seq<u8>, assignments: bool, scope: Scope, facts: Facts) -> Option<Seq<u8>> {
    match specifier::printf_spec(word, Seq::empty(), false, ARG_MAX as int, Table::UnitFull, scope, facts) {
        Ok(k) => if name_valid_spec(k) || (assignments && assignment_valid_spec(k)) {
            Some(k)
        } else {
            None
        },
        Err(_) => None,
    }
}

/// Entry `i` of `new` is what word `from[i]` adds, and the words are in the
/// order of the entries.
pub open spec fn in_order_of(
    new: Seq<Seq<u8>>,
    from: Seq<int>,
    words: Seq<Seq<u8>>,
    assignments: bool,
    scope: Scope,
    facts: Facts,
) -> bool {
    &&& from.len() == new.len()
    &&& forall|i: int, j: int| 0 <= i < j < from.len() ==> from[i] < from[j]
    &&& forall|i: int|
        0 <= i < from.len() ==> 0 <= #[trigger] from[i] < words.len() && name_of(
            words[from[i]],
            assignments,
            scope,
            facts,
        ) == Some(new[i])
}

/// All of `new` comes from the words, in their order.
pub open spec fn only_from_words(
    new: Seq<Seq<u8>>,
    words: Seq<Seq<u8>>,
    assignments: bool,
    scope: Scope,
    facts: Facts,
) -> bool {
    exists|from: Seq<int>| in_order_of(new, from, words, assignments, scope, facts)
}

/// What each of the words adds is in `list`.
pub open spec fn none_missing(
    list: Seq<Seq<u8>>,
    words: Seq<Seq<u8>>,
    assignments: bool,
    scope: Scope,
    facts: Facts,
) -> bool {
    forall|k: int|
        0 <= k < words.len() ==> (name_of(#[trigger] words[k], assignments, scope, facts) matches Some(n)
            ==> list.contains(n))
}

/// What `config_parse_pass_environ()` and, with `assignments`,
/// `config_parse_unset_environ()` make of the list `before` for a value
/// that is not empty: the names it has are added, those that are there
/// already are not.
// port: src/core/load-fragment.c config_parse_pass_environ tested=settings_differential
// port: src/core/load-fragment.c config_parse_unset_environ tested=settings_differential
pub fn names_parse(before: Vec<Vec<u8>>, s: &[u8], assignments: bool, scope: Scope, facts: &Facts) -> (r: NameList)
    ensures
        ({
            let old = views(before@);
            let list = views(r.list@);
            let words = name_words(s@, assignments);
            &&& old.len() <= list.len() && list.subrange(0, old.len() as int) == old
            &&& only_from_words(list.skip(old.len() as int), words, assignments, scope, *facts)
            &&& none_missing(list, words, assignments, scope, *facts)
            &&& no_dups(old) ==> no_dups(list)
        }),
{
    let ghost old = views(before@);
    let ghost words = name_words(s@, assignments);
    let seps = [b' ', b'\t', b'\n', b'\r'];
    let o = opts(true, assignments, false);
    let mut list = before;
    let mut complaints: Vec<Complaint> = Vec::new();
    let mut p: Option<usize> = Some(0);
    let ghost mut done: Seq<Seq<u8>> = Seq::empty();
    let ghost mut from: Seq<int> = Seq::empty();
    proof {
        assert(seps@ =~= seq![b' ', b'\t', b'\n', b'\r']);
        assert(s@.skip(0) =~= s@);
        assert(done + words =~= words);
        assert(old.subrange(0, old.len() as int) =~= old);
        assert(old.skip(old.len() as int) =~= Seq::<Seq<u8>>::empty());
    }
    loop
        invariant
            p matches Some(i) ==> i <= s.len(),
            seps@ == seq![b' ', b'\t', b'\n', b'\r'],
            o == opts_spec(true, assignments, false),
            words == name_words(s@, assignments),
            words == done + rest_words(s@, cursor(p), seps@, o),
            old.len() <= list.len(),
            views(list@).subrange(0, old.len() as int) == old,
            in_order_of(views(list@).skip(old.len() as int), from, done, assignments, scope, *facts),
            none_missing(views(list@), done, assignments, scope, *facts),
            no_dups(old) ==> no_dups(views(list@)),
        ensures
            words == done,
            old.len() <= list.len(),
            views(list@).subrange(0, old.len() as int) == old,
            in_order_of(views(list@).skip(old.len() as int), from, done, assignments, scope, *facts),
            none_missing(views(list@), done, assignments, scope, *facts),
            no_dups(old) ==> no_dups(views(list@)),
        decreases
            match p {
                Some(i) => s.len() - i + 1,
                None => 0,
            },
    {
        assert(done + Seq::<Seq<u8>>::empty() =~= done);
        let at = match p {
            Some(i) => i,
            None => break,
        };
        match extract_at(s, at, &seps, &o) {
            Err(_) => {
                complaints.push(Complaint::Unreadable);
                break;
            },
            Ok(None) => break,
            Ok(Some(NextWord { word, next })) => {
                let ghost rest = rest_words(s@, cursor(next), seps@, o);
                let ghost n = done.len() as int;
                let ghost old_done = done;
                let ghost was = views(list@);
                let ghost adds = name_of(word@, assignments, scope, *facts);
                proof {
                    assert(done + (seq![word@] + rest) =~= done.push(word@) + rest);
                    done = done.push(word@);
                    assert(forall|k: int| 0 <= k < n ==> old_done[k] == #[trigger] done[k]);
                    assert(done[n] == word@);
                }
                // unit_env_printf()
                match specifier::printf(word.as_slice(), ARG_MAX, Table::UnitFull, scope, facts) {
                    Err(error) => complaints.push(Complaint::Unresolved { word, error }),
                    Ok(k) => {
                        if !(name_is_valid(k.as_slice()) || (assignments && assignment_is_valid(k.as_slice()))) {
                            complaints.push(Complaint::Invalid(k));
                        } else if !contains(&list, k.as_slice()) {
                            // strv_extend_strv_consume() with filter_duplicates
                            proof {
                                lemma_views_push(list@, k);
                                let now = was.push(k@);
                                assert(now.subrange(0, old.len() as int) =~= was.subrange(0, old.len() as int));
                                assert(now.skip(old.len() as int) =~= was.skip(old.len() as int).push(k@));
                                from = from.push(n);
                                assert(now[was.len() as int] == k@);
                                assert forall|x: Seq<u8>| was.contains(x) implies now.contains(x) by {
                                    let i = choose|i: int| 0 <= i < was.len() && was[i] == x;
                                    assert(now[i] == x);
                                }
                            }
                            list.push(k);
                        }
                    },
                }
                p = next;
            },
        }
    }
    NameList { list, complaints }
}

// ---------------------------------------------------------------------------
// ExecSearchPath=
// ---------------------------------------------------------------------------
/// Why a list of paths ends before its end.
pub enum Stop {
    /// The next word cannot be extracted.
    Unreadable,
    /// The specifiers of this word cannot be replaced.
    Unresolved { word: Vec<u8>, error: PrintfError },
    /// This is no path the setting takes.
    Refused { path: Vec<u8>, problem: PathProblem },
}

pub struct PathList {
    pub list: Vec<Vec<u8>>,
    pub stop: Option<Stop>,
}

/// What the colons separate, up to a word that cannot be read. Nothing
/// between two colons is an empty word.
pub open spec fn path_words(s: Seq<u8>) -> Seq<Seq<u8>> {
    words_spec(s, seq![b':'], opts_spec(false, false, true))
}

/// `path` can be what is left of `word` after its specifiers were replaced
/// and the path simplified: an absolute path without `..` that is no longer.
pub open spec fn path_from(word: Seq<u8>, path: Seq<u8>, scope: Scope, facts: Facts) -> bool {
    &&& path::plain_path(path)
    &&& path::is_absolute_spec(path)
    &&& specifier::printf_spec(
        word,
        Seq::empty(),
        false,
        specifier::PATH_PRINTF_MAX as int,
        Table::UnitFull,
        scope,
        facts,
    ) matches Ok(k) && path::is_absolute_spec(k) && path.len() <= k.len()
}

/// What `config_parse_colon_separated_paths()` makes of the list `before`
/// for a value that is not empty. The first entry that will not do ends the
/// line; the ones before it stay.
// port: src/core/load-fragment.c config_parse_colon_separated_paths tested=settings_differential
pub fn search_path_parse(before: Vec<Vec<u8>>, s: &[u8], scope: Scope, facts: &Facts) -> (r: PathList)
    ensures
        ({
            let old = views(before@);
            let list = views(r.list@);
            let words = path_words(s@);
            let n = list.len() - old.len();
            &&& 0 <= n <= words.len()
            &&& list.subrange(0, old.len() as int) == old
            &&& forall|i: int|
                0 <= i < n ==> path_from(#[trigger] words[i], list[old.len() + i], scope, *facts)
            // The entry it ends at is the first one without a path.
            &&& match r.stop {
                Some(Stop::Unresolved { word, .. }) => n < words.len() && word@ == words[n],
                Some(Stop::Refused { path, .. }) => n < words.len() && specifier::printf_spec(
                    words[n],
                    Seq::empty(),
                    false,
                    specifier::PATH_PRINTF_MAX as int,
                    Table::UnitFull,
                    scope,
                    *facts,
                ) == Ok::<Seq<u8>, PrintfError>(path@),
                Some(Stop::Unreadable) | None => n == words.len(),
            }
        }),
{
    let ghost old = views(before@);
    let ghost words = path_words(s@);
    let seps = [b':'];
    let o = opts(false, false, true);
    let mut list = before;
    let mut p: Option<usize> = Some(0);
    let ghost mut done: Seq<Seq<u8>> = Seq::empty();
    proof {
        assert(seps@ =~= seq![b':']);
        assert(s@.skip(0) =~= s@);
        assert(done + words =~= words);
        assert(old.subrange(0, old.len() as int) =~= old);
    }
    loop
        invariant
            p matches Some(i) ==> i <= s.len(),
            seps@ == seq![b':'],
            o == opts_spec(false, false, true),
            old == views(before@),
            words == path_words(s@),
            words == done + rest_words(s@, cursor(p), seps@, o),
            list.len() == old.len() + done.len(),
            views(list@).subrange(0, old.len() as int) == old,
            forall|i: int|
                0 <= i < done.len() ==> path_from(#[trigger] words[i], views(list@)[old.len() + i], scope, *facts),
        decreases
            match p {
                Some(i) => s.len() - i + 1,
                None => 0,
            },
    {
        assert(done + Seq::<Seq<u8>>::empty() =~= done);
        let at = match p {
            Some(i) => i,
            None => return PathList { list, stop: None },
        };
        match extract_at(s, at, &seps, &o) {
            Err(_) => return PathList { list, stop: Some(Stop::Unreadable) },
            Ok(None) => return PathList { list, stop: None },
            Ok(Some(NextWord { word, next })) => {
                let ghost rest = rest_words(s@, cursor(next), seps@, o);
                let ghost was = views(list@);
                proof {
                    assert(done + (seq![word@] + rest) =~= done.push(word@) + rest);
                    assert(words[done.len() as int] == word@);
                }
                // unit_path_printf()
                let k = match specifier::printf(word.as_slice(), specifier::PATH_PRINTF_MAX, Table::UnitFull, scope, facts) {
                    Ok(k) => k,
                    Err(error) => return PathList { list, stop: Some(Stop::Unresolved { word, error }) },
                };
                match path::check_setting(k.as_slice(), false, false) {
                    Ok(path) => {
                        proof {
                            lemma_views_push(list@, path);
                            let now = was.push(path@);
                            assert(now.subrange(0, old.len() as int) =~= was.subrange(0, old.len() as int));
                            done = done.push(word@);
                        }
                        list.push(path);
                    },
                    Err(problem) => return PathList { list, stop: Some(Stop::Refused { path: k, problem }) },
                }
                p = next;
            },
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names() {
        for n in ["A", "_", "a_1", "PATH"] {
            assert!(name_is_valid(n.as_bytes()), "{n}");
        }
        for n in ["", "1A", "A=", "a-b", "a b", "\u{e9}"] {
            assert!(!name_is_valid(n.as_bytes()), "{n}");
        }
        assert!(name_is_valid(&vec![b'a'; ARG_MAX - 2]));
        assert!(!name_is_valid(&vec![b'a'; ARG_MAX - 1]));
    }

    #[test]
    fn assignments() {
        for a in ["A=", "A=b", "A==", "A=\u{e9}\n"] {
            assert!(assignment_is_valid(a.as_bytes()), "{a:?}");
        }
        for a in [&b"A"[..], b"=b", b"1=b", b"a b=c", b"A=\xff"] {
            assert!(!assignment_is_valid(a), "{a:?}");
        }
        let mut long = b"A=".to_vec();
        long.resize(ARG_MAX - 1, b'x');
        assert!(assignment_is_valid(&long));
        long.push(b'x');
        assert!(!assignment_is_valid(&long));
    }
}
