// SPDX-License-Identifier: LGPL-2.1-or-later
//! Splitting values into words, ported from systemd v263's
//! `src/basic/extract-word.c`, with `cunescape_one()` from
//! `src/basic/escape.c`. `utf8_encode_unichar()` and `unichar_is_valid()`
//! are `sd_verified::utf8`'s.
//!
//! Values are byte strings: a word can hold any byte that an escape such as
//! `\xff` produces. As in C, a NUL byte ends the input.
//!
//! The logic sits in `verus!` and is checked by [Verus]. A plain build
//! erases the specifications and proofs. Verus proves, for all inputs,
//! separators and flags:
//!
//! - nothing in the `verus!` block panics: every index is in bounds, no
//!   arithmetic overflows, every loop ends;
//! - [`extract`] returns exactly `extract_spec()`: the word, where the
//!   cursor is left, or the error and the byte it is reported at.
//!   `extract_spec()` is `extract_first_word()` written as a state machine
//!   that reads one byte per step, with each of the nine flags at the
//!   transitions it changes: separators before and after the word
//!   (`DONT_COALESCE_SEPARATORS`, `RETAIN_SEPARATORS`), quotes (`UNQUOTE`,
//!   `KEEP_QUOTE`), backslashes (`RETAIN_ESCAPE`, `CUNESCAPE`,
//!   `UNESCAPE_SEPARATORS`, `UNESCAPE_RELAX`) and the end of the input
//!   inside a quote or after a backslash (`RELAX`);
//! - escape sequences are decoded exactly as `cunescape_spec()` says, and
//!   code points are written exactly as `sd_verified::utf8::utf8_spec()`
//!   says;
//! - the cursor is always left inside the input or at its end, and each
//!   error can only come up under the flags `step_ok()` lists; with `RELAX`
//!   and `UNESCAPE_RELAX` together nothing fails (`lemma_extract`);
//! - outside quotes, bytes that are not NUL, separators, or quotes and
//!   backslashes with a meaning under the flags are copied to the word
//!   unchanged (`lemma_plain_run`, `lemma_plain_word`);
//! - [`split`] returns exactly `split_spec()`, the words that repeated
//!   calls give, and always ends.
//!
//! Not verified: the functions after the `verus!` block. They are the
//! interface with upstream's flag bits and a slice as the cursor:
//! [`extract_first_word`] moves the cursor to where [`extract`] says,
//! [`extract_first_word_and_warn`] and [`extract_many_words`] call it again.
//! They index nothing. That `extract_spec()` is what upstream does is not
//! proved either: `tests/words_differential.rs` compares the two.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds and has no specification for
// `RangeInclusive::contains`. The chained `else { if .. }` mirrors the
// three states of the machine.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains, clippy::collapsible_else_if, clippy::manual_map)]

use std::fmt;
use std::ops::BitOr;
use sd_verified::utf8::{push_utf8, unichar_is_valid};
#[cfg(verus_keep_ghost)]
use sd_verified::json::has_no_nul;
#[cfg(verus_keep_ghost)]
use sd_verified::utf8::{unichar_valid_spec, utf8_spec};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Why a word could not be extracted. Upstream returns `-EINVAL` for all.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractError {
    /// A backslash at the end of the input.
    TrailingBackslash,
    /// An escape sequence that is not allowed with the given flags.
    BadEscape,
    /// A quote that is not closed.
    UnbalancedQuote,
    /// Both `KEEP_QUOTE` and `UNQUOTE`.
    BadFlags,
}

/// `ExtractFlags`, one field for each.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Opts {
    /// `EXTRACT_RELAX`
    pub relax: bool,
    /// `EXTRACT_CUNESCAPE`
    pub cunescape: bool,
    /// `EXTRACT_UNESCAPE_RELAX`
    pub unescape_relax: bool,
    /// `EXTRACT_UNESCAPE_SEPARATORS`
    pub unescape_separators: bool,
    /// `EXTRACT_KEEP_QUOTE`
    pub keep_quote: bool,
    /// `EXTRACT_UNQUOTE`
    pub unquote: bool,
    /// `EXTRACT_DONT_COALESCE_SEPARATORS`
    pub dont_coalesce_separators: bool,
    /// `EXTRACT_RETAIN_ESCAPE`
    pub retain_escape: bool,
    /// `EXTRACT_RETAIN_SEPARATORS`
    pub retain_separators: bool,
}

// ---------------------------------------------------------------------------
// Specification: escape sequences.
// ---------------------------------------------------------------------------

/// The byte at `i`, as C reads a string: NUL at the end and after it.
pub open spec fn at(s: Seq<u8>, i: int) -> u8 {
    if 0 <= i < s.len() {
        s[i]
    } else {
        0
    }
}

/// `unhexchar()`.
pub open spec fn hex_spec(c: u8) -> Option<u32> {
    if b'0' <= c <= b'9' {
        Some((c - b'0') as u32)
    } else if b'a' <= c <= b'f' {
        Some((c - b'a' + 10) as u32)
    } else if b'A' <= c <= b'F' {
        Some((c - b'A' + 10) as u32)
    } else {
        None
    }
}

/// `unoctchar()`.
pub open spec fn oct_spec(c: u8) -> Option<u32> {
    if b'0' <= c <= b'7' {
        Some((c - b'0') as u32)
    } else {
        None
    }
}

/// Two hex digits at `i`.
pub open spec fn hex2_spec(s: Seq<u8>, i: int) -> Option<u32> {
    match (hex_spec(at(s, i)), hex_spec(at(s, i + 1))) {
        (Some(a), Some(b)) => Some(a << 4 | b),
        _ => None,
    }
}

/// Four hex digits at `i`.
pub open spec fn hex4_spec(s: Seq<u8>, i: int) -> Option<u32> {
    match (hex2_spec(s, i), hex2_spec(s, i + 2)) {
        (Some(a), Some(b)) => Some(a << 8 | b),
        _ => None,
    }
}

/// Eight hex digits at `i`.
pub open spec fn hex8_spec(s: Seq<u8>, i: int) -> Option<u32> {
    match (hex4_spec(s, i), hex4_spec(s, i + 4)) {
        (Some(a), Some(b)) => Some(a << 16 | b),
        _ => None,
    }
}

/// Three octal digits at `i`.
pub open spec fn oct3_spec(s: Seq<u8>, i: int) -> Option<u32> {
    match (oct_spec(at(s, i)), oct_spec(at(s, i + 1)), oct_spec(at(s, i + 2))) {
        (Some(a), Some(b), Some(c)) => Some(a << 6 | b << 3 | c),
        _ => None,
    }
}

/// What `cunescape_one()` decoded.
pub struct Unescaped {
    /// The code point, or the byte when `eight_bit` is set.
    pub value: u32,
    /// Copy `value` as one byte instead of encoding it as UTF-8.
    pub eight_bit: bool,
    /// Bytes consumed after the backslash.
    pub len: usize,
}

/// One of the single-character escapes of `cunescape_one()`.
pub open spec fn simple_escape_spec(c: u8) -> Option<u8> {
    if c == b'a' {
        Some(0x07u8)
    } else if c == b'b' {
        Some(0x08u8)
    } else if c == b'f' {
        Some(0x0cu8)
    } else if c == b'n' {
        Some(b'\n')
    } else if c == b'r' {
        Some(b'\r')
    } else if c == b't' {
        Some(b'\t')
    } else if c == b'v' {
        Some(0x0bu8)
    } else if c == b'\\' {
        Some(b'\\')
    } else if c == b'"' {
        Some(b'"')
    } else if c == b'\'' {
        Some(b'\'')
    } else if c == b's' {
        // An extension of the XDG syntax files.
        Some(b' ')
    } else {
        None
    }
}

/// `cunescape_one()` with `accept_nul` false: the escape that starts at `i`,
/// the byte after a backslash.
pub open spec fn cunescape_spec(s: Seq<u8>, i: int) -> Option<Unescaped> {
    let c = at(s, i);
    if simple_escape_spec(c) is Some {
        Some(Unescaped { value: simple_escape_spec(c)->0 as u32, eight_bit: false, len: 1 })
    } else if c == b'x' {
        // Two hex digits, a byte. Not NUL.
        match hex2_spec(s, i + 1) {
            Some(v) => if v != 0 {
                Some(Unescaped { value: v, eight_bit: true, len: 3 })
            } else {
                None
            },
            None => None,
        }
    } else if c == b'u' {
        // Four hex digits, a code point. Not NUL and not a surrogate, but
        // noncharacters such as U+FFFE are allowed here, unlike \U.
        match hex4_spec(s, i + 1) {
            Some(v) => if v != 0 && !(0xd800 <= v <= 0xdfff) {
                Some(Unescaped { value: v, eight_bit: false, len: 5 })
            } else {
                None
            },
            None => None,
        }
    } else if c == b'U' {
        // Eight hex digits, a valid code point. Not NUL.
        match hex8_spec(s, i + 1) {
            Some(v) => if v != 0 && unichar_valid_spec(v) {
                Some(Unescaped { value: v, eight_bit: false, len: 9 })
            } else {
                None
            },
            None => None,
        }
    } else if b'0' <= c <= b'7' {
        // Three octal digits, a byte. Not NUL, not above 255.
        match oct3_spec(s, i) {
            Some(v) => if v != 0 && v <= 255 {
                Some(Unescaped { value: v, eight_bit: true, len: 3 })
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// The bytes an escape stands for.
pub open spec fn unescaped_bytes(u: Unescaped) -> Seq<u8> {
    if u.eight_bit {
        seq![(u.value & 0xff) as u8]
    } else {
        utf8_spec(u.value)
    }
}

// ---------------------------------------------------------------------------
// Specification: `extract_first_word()` as a state machine that reads one
// byte per step.
//
// The state is the position `i`, the open quote (`'`, `"` or 0 for none),
// whether the byte before was an unquoted or quoted backslash that starts
// an escape, and the word so far. A NUL byte ends the input, like the end
// of the slice. Each flag appears exactly where it changes a transition.
// ---------------------------------------------------------------------------

/// What one call gives.
pub enum Step {
    /// The word, or `None` when there is no further word, and where the
    /// cursor is left: at `next`, or `None` for upstream's `*p = NULL`.
    Done { word: Option<Seq<u8>>, next: Option<int> },
    /// `-EINVAL`, with the cursor left at the byte that failed.
    Failed { error: ExtractError, at: int },
}

/// `strchr(separators, c)` for a `c` that is not NUL.
pub open spec fn is_sep_spec(seps: Seq<u8>, c: u8) -> bool {
    c != 0 && seps.contains(c)
}

/// The first loop: skip separators before the word. Without separators
/// before the end there is no word, unless `DONT_COALESCE_SEPARATORS` is
/// set: then every separator ends a word, and so does the end.
pub open spec fn skip_spec(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int) -> Step
    decreases s.len() - i,
{
    let c = at(s, i);
    if c == 0 {
        Step::Done { word: if o.dont_coalesce_separators {
            Some(Seq::empty())
        } else {
            None
        }, next: None }
    } else if is_sep_spec(seps, c) {
        if o.dont_coalesce_separators {
            Step::Done { word: Some(Seq::empty()), next: Some(
                if o.retain_separators {
                    i
                } else {
                    i + 1
                },
            ) }
        } else {
            skip_spec(s, seps, o, i + 1)
        }
    } else {
        word_spec(s, seps, o, i, 0, false, Seq::empty())
    }
}

/// The separators after a word, when they are coalesced and not retained:
/// the cursor goes to the next byte that is not one.
pub open spec fn after_spec(s: Seq<u8>, seps: Seq<u8>, i: int, word: Seq<u8>) -> Step
    decreases s.len() - i,
{
    let c = at(s, i);
    if c == 0 {
        Step::Done { word: Some(word), next: None }
    } else if !is_sep_spec(seps, c) {
        Step::Done { word: Some(word), next: Some(i) }
    } else {
        after_spec(s, seps, i + 1, word)
    }
}

/// The second loop: the word.
pub open spec fn word_spec(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int, quote: u8, backslash: bool, word: Seq<u8>) -> Step
    decreases s.len() - i,
{
    let c = at(s, i);
    if backslash {
        // The byte after a backslash.
        if c == 0 {
            if o.unescape_relax && (quote == 0 || o.relax) {
                // Keep an unquoted trailing backslash verbatim.
                Step::Done { word: Some(word.push(b'\\')), next: None }
            } else if o.relax {
                Step::Done { word: Some(word), next: None }
            } else {
                Step::Failed { error: ExtractError::TrailingBackslash, at: i }
            }
        } else if o.cunescape || o.unescape_separators || o.unescape_relax {
            if o.cunescape && cunescape_spec(s, i) is Some {
                // A valid escape sequence.
                let u = cunescape_spec(s, i)->0;
                word_spec(s, seps, o, i + u.len, quote, false, word + unescaped_bytes(u))
            } else if o.unescape_separators && (is_sep_spec(seps, c) || c == b'\\') {
                // An escaped separator or the escape character itself.
                word_spec(s, seps, o, i + 1, quote, false, word.push(c))
            } else if o.unescape_relax {
                // Anything else is kept with its backslash.
                word_spec(s, seps, o, i + 1, quote, false, word.push(b'\\').push(c))
            } else {
                Step::Failed { error: ExtractError::BadEscape, at: i }
            }
        } else {
            // No unescaping asked for: the backslash is dropped.
            word_spec(s, seps, o, i + 1, quote, false, word.push(c))
        }
    } else if quote != 0 {
        // Inside single or double quotes.
        if c == 0 {
            if o.relax {
                Step::Done { word: Some(word), next: None }
            } else {
                Step::Failed { error: ExtractError::UnbalancedQuote, at: i }
            }
        } else if c == quote {
            // The closing quote: dropped by UNQUOTE, kept by KEEP_QUOTE.
            word_spec(s, seps, o, i + 1, 0, false, if o.unquote {
                word
            } else {
                word.push(c)
            })
        } else if c == b'\\' && !o.retain_escape {
            word_spec(s, seps, o, i + 1, quote, true, word)
        } else {
            word_spec(s, seps, o, i + 1, quote, false, word.push(c))
        }
    } else {
        if c == 0 {
            Step::Done { word: Some(word), next: None }
        } else if (c == b'\'' || c == b'"') && (o.keep_quote || o.unquote) {
            // An opening quote: dropped by UNQUOTE, kept by KEEP_QUOTE.
            word_spec(s, seps, o, i + 1, c, false, if o.unquote {
                word
            } else {
                word.push(c)
            })
        } else if c == b'\\' && !o.retain_escape {
            word_spec(s, seps, o, i + 1, 0, true, word)
        } else if is_sep_spec(seps, c) {
            // The separator that ends the word.
            if o.dont_coalesce_separators {
                Step::Done { word: Some(word), next: Some(
                    if o.retain_separators {
                        i
                    } else {
                        i + 1
                    },
                ) }
            } else if o.retain_separators {
                Step::Done { word: Some(word), next: Some(i) }
            } else {
                after_spec(s, seps, i, word)
            }
        } else {
            word_spec(s, seps, o, i + 1, 0, false, word.push(c))
        }
    }
}

/// `extract_first_word()` on the input `s`. Upstream asserts that
/// `KEEP_QUOTE` and `UNQUOTE` are not both set; here that is an error.
pub open spec fn extract_spec(s: Seq<u8>, seps: Seq<u8>, o: Opts) -> Step {
    if o.keep_quote && o.unquote {
        Step::Failed { error: ExtractError::BadFlags, at: 0 }
    } else {
        skip_spec(s, seps, o, 0)
    }
}

pub open spec fn prepend(ws: Seq<Seq<u8>>, r: Result<Seq<Seq<u8>>, ExtractError>) -> Result<
    Seq<Seq<u8>>,
    ExtractError,
> {
    match r {
        Ok(t) => Ok(ws + t),
        Err(e) => Err(e),
    }
}

/// All words of `s`, as repeated `extract_first_word()` calls give them,
/// up to the first error. A call that returns a word without moving the
/// cursor (`RETAIN_SEPARATORS` with `DONT_COALESCE_SEPARATORS`, at a
/// separator) ends the list.
pub open spec fn split_spec(s: Seq<u8>, seps: Seq<u8>, o: Opts) -> Result<Seq<Seq<u8>>, ExtractError>
    decreases s.len(),
{
    match extract_spec(s, seps, o) {
        Step::Failed { error, at } => Err(error),
        Step::Done { word: None, next } => Ok(Seq::empty()),
        Step::Done { word: Some(w), next: None } => Ok(seq![w]),
        Step::Done { word: Some(w), next: Some(j) } => if 0 < j <= s.len() {
            prepend(seq![w], split_spec(s.skip(j), seps, o))
        } else {
            Ok(seq![w])
        },
    }
}

/// The words of `s` up to its end or up to the first one that cannot be
/// read: what a caller has got that keeps the words before an error.
pub open spec fn words_spec(s: Seq<u8>, seps: Seq<u8>, o: Opts) -> Seq<Seq<u8>>
    decreases s.len(),
{
    match extract_spec(s, seps, o) {
        Step::Done { word: Some(w), next: Some(j) } => if 0 < j <= s.len() {
            seq![w] + words_spec(s.skip(j), seps, o)
        } else {
            seq![w]
        },
        Step::Done { word: Some(w), next: None } => seq![w],
        _ => Seq::empty(),
    }
}

// ---------------------------------------------------------------------------
// Theorems about the specification.
// ---------------------------------------------------------------------------

/// Where the machine may stop, and how it may fail, from any state it can
/// be in. See `lemma_extract`.
pub open spec fn step_ok(s: Seq<u8>, o: Opts, i: int, r: Step) -> bool {
    match r {
        Step::Done { word, next } => next matches Some(j) ==> i <= j <= s.len(),
        Step::Failed { error, at } => {
            &&& i <= at <= s.len()
            &&& match error {
                ExtractError::TrailingBackslash => !o.relax && !o.retain_escape,
                ExtractError::BadEscape => !o.unescape_relax && !o.retain_escape && (o.cunescape
                    || o.unescape_separators),
                ExtractError::UnbalancedQuote => !o.relax && (o.keep_quote || o.unquote),
                ExtractError::BadFlags => false,
            }
        },
    }
}

proof fn lemma_after(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int, word: Seq<u8>)
    requires
        0 <= i <= s.len(),
    ensures
        step_ok(s, o, i, after_spec(s, seps, i, word)),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 && is_sep_spec(seps, c) {
        lemma_after(s, seps, o, i + 1, word);
    }
}

proof fn lemma_word(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int, quote: u8, backslash: bool, word: Seq<u8>)
    requires
        0 <= i <= s.len(),
        quote != 0 ==> o.keep_quote || o.unquote,
        backslash ==> !o.retain_escape,
    ensures
        step_ok(s, o, i, word_spec(s, seps, o, i, quote, backslash, word)),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 {
        if backslash {
            if o.cunescape || o.unescape_separators || o.unescape_relax {
                if o.cunescape && cunescape_spec(s, i) is Some {
                    let u = cunescape_spec(s, i)->0;
                    lemma_cunescape_len(s, i);
                    lemma_word(s, seps, o, i + u.len, quote, false, word + unescaped_bytes(u));
                } else if o.unescape_separators && (is_sep_spec(seps, c) || c == b'\\') {
                    lemma_word(s, seps, o, i + 1, quote, false, word.push(c));
                } else if o.unescape_relax {
                    lemma_word(s, seps, o, i + 1, quote, false, word.push(b'\\').push(c));
                }
            } else {
                lemma_word(s, seps, o, i + 1, quote, false, word.push(c));
            }
        } else if quote != 0 {
            if c == quote {
                lemma_word(s, seps, o, i + 1, 0, false, if o.unquote {
                    word
                } else {
                    word.push(c)
                });
            } else if c == b'\\' && !o.retain_escape {
                lemma_word(s, seps, o, i + 1, quote, true, word);
            } else {
                lemma_word(s, seps, o, i + 1, quote, false, word.push(c));
            }
        } else {
            if (c == b'\'' || c == b'"') && (o.keep_quote || o.unquote) {
                lemma_word(s, seps, o, i + 1, c, false, if o.unquote {
                    word
                } else {
                    word.push(c)
                });
            } else if c == b'\\' && !o.retain_escape {
                lemma_word(s, seps, o, i + 1, 0, true, word);
            } else if is_sep_spec(seps, c) {
                lemma_after(s, seps, o, i, word);
            } else {
                lemma_word(s, seps, o, i + 1, 0, false, word.push(c));
            }
        }
    }
}

proof fn lemma_skip(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        step_ok(s, o, i, skip_spec(s, seps, o, i)),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 {
        if is_sep_spec(seps, c) {
            if !o.dont_coalesce_separators {
                lemma_skip(s, seps, o, i + 1);
            }
        } else {
            lemma_word(s, seps, o, i, 0, false, Seq::empty());
        }
    }
}

/// A byte that is copied to the word as it is: not NUL, not a separator,
/// and neither a backslash nor a quote that the flags give a meaning to.
pub open spec fn plain_byte(seps: Seq<u8>, o: Opts, c: u8) -> bool {
    &&& c != 0
    &&& !is_sep_spec(seps, c)
    &&& !(c == b'\\' && !o.retain_escape)
    &&& !((c == b'\'' || c == b'"') && (o.keep_quote || o.unquote))
}

/// Outside quotes, a run of plain bytes goes into the word unchanged,
/// whatever the flags.
pub proof fn lemma_plain_run(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int, j: int, word: Seq<u8>)
    requires
        0 <= i <= j <= s.len(),
        forall|k: int| i <= k < j ==> plain_byte(seps, o, #[trigger] s[k]),
    ensures
        word_spec(s, seps, o, i, 0, false, word) == word_spec(s, seps, o, j, 0, false, word + s.subrange(i, j)),
    decreases j - i,
{
    if i == j {
        assert(word + s.subrange(i, j) =~= word);
    } else {
        assert(plain_byte(seps, o, s[i]));
        lemma_plain_run(s, seps, o, i + 1, j, word.push(s[i]));
        assert(word.push(s[i]) + s.subrange(i + 1, j) =~= word + s.subrange(i, j));
    }
}

/// When separators are coalesced and not retained, a word without quotes
/// and backslashes is the bytes up to the next separator: input that
/// starts with plain bytes up to `j` and has a separator there (one that is
/// not itself a quote or backslash with a meaning) gives these bytes, and
/// leaves the cursor after the separators that follow.
pub proof fn lemma_plain_word(s: Seq<u8>, seps: Seq<u8>, o: Opts, j: int)
    requires
        0 < j < s.len(),
        forall|k: int| 0 <= k < j ==> plain_byte(seps, o, #[trigger] s[k]),
        is_sep_spec(seps, s[j]),
        !(s[j] == b'\\' && !o.retain_escape),
        !((s[j] == b'\'' || s[j] == b'"') && (o.keep_quote || o.unquote)),
        !o.keep_quote || !o.unquote,
        !o.dont_coalesce_separators && !o.retain_separators,
    ensures
        extract_spec(s, seps, o) == after_spec(s, seps, j, s.subrange(0, j)),
{
    assert(plain_byte(seps, o, s[0]));
    lemma_plain_run(s, seps, o, 0, j, Seq::empty());
    assert(Seq::<u8>::empty() + s.subrange(0, j) =~= s.subrange(0, j));
}

/// An escape sequence lies inside the input: none of its bytes is NUL.
pub proof fn lemma_cunescape_len(s: Seq<u8>, i: int)
    requires
        0 <= i,
        cunescape_spec(s, i) is Some,
    ensures
        1 <= cunescape_spec(s, i)->0.len,
        i + cunescape_spec(s, i)->0.len <= s.len(),
{
}

/// What each flag rules out. For every input and every combination of
/// flags other than `KEEP_QUOTE` with `UNQUOTE`:
///
/// - the cursor is left inside the input, or at its end;
/// - a trailing backslash is an error only without `RELAX` and without
///   `RETAIN_ESCAPE`;
/// - an invalid escape is an error only when `CUNESCAPE` or
///   `UNESCAPE_SEPARATORS` asks for unescaping and neither
///   `UNESCAPE_RELAX` nor `RETAIN_ESCAPE` is set;
/// - an open quote is an error only with `KEEP_QUOTE` or `UNQUOTE`, and
///   without `RELAX`.
///
/// So with `RELAX` and `UNESCAPE_RELAX` together nothing fails.
pub proof fn lemma_extract(s: Seq<u8>, seps: Seq<u8>, o: Opts)
    requires
        !(o.keep_quote && o.unquote),
    ensures
        step_ok(s, o, 0, extract_spec(s, seps, o)),
        o.relax && o.unescape_relax ==> extract_spec(s, seps, o) is Done,
{
    lemma_skip(s, seps, o, 0);
}

/// A call that gives a word moves the cursor, so repeated calls come to an
/// end, unless `RETAIN_SEPARATORS` leaves the cursor on a separator.
pub proof fn lemma_extract_moves(s: Seq<u8>, seps: Seq<u8>, o: Opts)
    requires
        !o.retain_separators,
    ensures
        extract_spec(s, seps, o) matches Step::Done { word: Some(_), next: Some(j) } ==> 0 < j <= s.len(),
{
    if !(o.keep_quote && o.unquote) {
        lemma_skip_moves(s, seps, o, 0);
    }
}

proof fn lemma_skip_moves(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int)
    requires
        0 <= i <= s.len(),
        !o.retain_separators,
    ensures
        skip_spec(s, seps, o, i) matches Step::Done { word: Some(_), next: Some(j) } ==> i < j <= s.len(),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 {
        if is_sep_spec(seps, c) {
            if !o.dont_coalesce_separators {
                lemma_skip_moves(s, seps, o, i + 1);
            }
        } else if (c == b'\'' || c == b'"') && (o.keep_quote || o.unquote) {
            lemma_word(s, seps, o, i + 1, c, false, if o.unquote {
                Seq::empty()
            } else {
                Seq::empty().push(c)
            });
        } else if c == b'\\' && !o.retain_escape {
            lemma_word(s, seps, o, i + 1, 0, true, Seq::empty());
        } else {
            lemma_word(s, seps, o, i + 1, 0, false, Seq::empty().push(c));
        }
    }
}

// ---------------------------------------------------------------------------
// Theorems: a word never holds a NUL byte.
//
// `extract_first_word()` reads up to the NUL that ends a C string, so a word
// never holds one of its own. The only bytes it can add that are not copied
// from the input one by one come from `cunescape_one()`, and v263 refuses an
// escape that would stand for NUL (`\x00`, `\000`, `\u0000`, `\U00000000`):
// `cunescape_spec()` returns `None` for each. So whatever the flags, a word
// `extract_spec()` returns holds no NUL. See `command.rs`, which needs it for
// the arguments it builds from these words.
// ---------------------------------------------------------------------------

/// The UTF-8 of a code point that is not NUL holds no NUL byte: a one-byte
/// encoding keeps the (nonzero) low bits, and every lead and continuation
/// byte of a longer one has its high bit set.
pub proof fn lemma_utf8_spec_no_nul(g: u32)
    requires
        g != 0,
    ensures
        has_no_nul(utf8_spec(g)),
{
    let e = utf8_spec(g);
    if g < 0x80 {
        assert((g & 0x7f) as u8 != 0) by (bit_vector)
            requires
                g != 0,
                g < 0x80,
        ;
    } else if g < 0x800 {
        assert((0xc0u32 | ((g >> 6) & 0x1f)) as u8 != 0) by (bit_vector);
        assert((0x80u32 | (g & 0x3f)) as u8 != 0) by (bit_vector);
    } else if g < 0x1_0000 {
        assert((0xe0u32 | ((g >> 12) & 0x0f)) as u8 != 0) by (bit_vector);
        assert((0x80u32 | ((g >> 6) & 0x3f)) as u8 != 0) by (bit_vector);
        assert((0x80u32 | (g & 0x3f)) as u8 != 0) by (bit_vector);
    } else if g < 0x20_0000 {
        assert((0xf0u32 | ((g >> 18) & 0x07)) as u8 != 0) by (bit_vector);
        assert((0x80u32 | ((g >> 12) & 0x3f)) as u8 != 0) by (bit_vector);
        assert((0x80u32 | ((g >> 6) & 0x3f)) as u8 != 0) by (bit_vector);
        assert((0x80u32 | (g & 0x3f)) as u8 != 0) by (bit_vector);
    }
    assert(has_no_nul(e));
}

/// Appending a nonzero byte to a NUL-free word keeps it NUL-free.
proof fn lemma_push_no_nul(word: Seq<u8>, c: u8)
    requires
        has_no_nul(word),
        c != 0,
    ensures
        has_no_nul(word.push(c)),
{
    assert forall|k: int| 0 <= k < word.push(c).len() implies #[trigger] word.push(c)[k] != 0 by {
        if k < word.len() {
            assert(word.push(c)[k] == word[k]);
        } else {
            assert(word.push(c)[k] == c);
        }
    }
}

/// Concatenating two NUL-free words gives a NUL-free word.
proof fn lemma_concat_no_nul(a: Seq<u8>, b: Seq<u8>)
    requires
        has_no_nul(a),
        has_no_nul(b),
    ensures
        has_no_nul(a + b),
{
    assert forall|k: int| 0 <= k < (a + b).len() implies #[trigger] (a + b)[k] != 0 by {
        if k < a.len() {
            assert((a + b)[k] == a[k]);
        } else {
            assert((a + b)[k] == b[k - a.len()]);
        }
    }
}

/// A simple escape never stands for NUL.
pub proof fn lemma_simple_escape_no_nul(c: u8)
    ensures
        simple_escape_spec(c) is Some ==> simple_escape_spec(c)->0 != 0,
{
}

/// A hex digit is worth at most 15.
proof fn lemma_hex_digit_bound(c: u8)
    ensures
        hex_spec(c) is Some ==> hex_spec(c)->0 <= 15,
{
}

/// Two hex digits are worth at most 255.
proof fn lemma_hex2_bound(s: Seq<u8>, i: int)
    ensures
        hex2_spec(s, i) is Some ==> hex2_spec(s, i)->0 <= 255,
{
    if hex2_spec(s, i) is Some {
        let a = hex_spec(at(s, i))->0;
        let b = hex_spec(at(s, i + 1))->0;
        lemma_hex_digit_bound(at(s, i));
        lemma_hex_digit_bound(at(s, i + 1));
        assert((a << 4 | b) <= 255) by (bit_vector)
            requires
                a <= 15,
                b <= 15,
        ;
    }
}

/// The bytes an escape stands for hold no NUL: `cunescape_spec()` gives a
/// nonzero `value`, and for an eight-bit escape one in `1..=255`.
pub proof fn lemma_cunescape_no_nul(s: Seq<u8>, i: int)
    requires
        cunescape_spec(s, i) is Some,
    ensures
        has_no_nul(unescaped_bytes(cunescape_spec(s, i)->0)),
{
    let u = cunescape_spec(s, i)->0;
    let c = at(s, i);
    let v = u.value;
    if simple_escape_spec(c) is Some {
        lemma_simple_escape_no_nul(c);
        lemma_utf8_spec_no_nul(v);
    } else if c == b'x' {
        // `\xHH`: a byte in `1..=255`.
        lemma_hex2_bound(s, i + 1);
        assert(v != 0 && v <= 255);
        assert((v & 0xff) as u8 != 0) by (bit_vector)
            requires
                v != 0,
                v <= 255,
        ;
        assert(unescaped_bytes(u) =~= seq![(v & 0xff) as u8]);
    } else if c == b'u' {
        // `\uHHHH`: a nonzero code point.
        lemma_utf8_spec_no_nul(v);
    } else if c == b'U' {
        // `\UHHHHHHHH`: a nonzero code point.
        lemma_utf8_spec_no_nul(v);
    } else {
        // `\OOO`: an octal byte in `1..=255`.
        assert(v != 0 && v <= 255);
        assert((v & 0xff) as u8 != 0) by (bit_vector)
            requires
                v != 0,
                v <= 255,
        ;
        assert(unescaped_bytes(u) =~= seq![(v & 0xff) as u8]);
    }
}

/// `after_spec()` only carries `word` along, so it keeps it NUL-free.
proof fn lemma_after_no_nul(s: Seq<u8>, seps: Seq<u8>, i: int, word: Seq<u8>)
    requires
        0 <= i <= s.len(),
        has_no_nul(word),
    ensures
        after_spec(s, seps, i, word) matches Step::Done { word: Some(w), .. } ==> has_no_nul(w),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 && is_sep_spec(seps, c) {
        lemma_after_no_nul(s, seps, i + 1, word);
    }
}

/// Every byte `word_spec()` adds is nonzero: a copied byte is past the NUL
/// check, a backslash or quote is `\\`, `'` or `"`, and an escape is
/// `lemma_cunescape_no_nul`. So a word it returns is NUL-free.
proof fn lemma_word_no_nul(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int, quote: u8, backslash: bool, word: Seq<u8>)
    requires
        0 <= i <= s.len(),
        has_no_nul(word),
    ensures
        word_spec(s, seps, o, i, quote, backslash, word) matches Step::Done { word: Some(w), .. } ==> has_no_nul(w),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 {
        if backslash {
            if o.cunescape || o.unescape_separators || o.unescape_relax {
                if o.cunescape && cunescape_spec(s, i) is Some {
                    let u = cunescape_spec(s, i)->0;
                    lemma_cunescape_len(s, i);
                    lemma_cunescape_no_nul(s, i);
                    lemma_concat_no_nul(word, unescaped_bytes(u));
                    lemma_word_no_nul(s, seps, o, i + u.len, quote, false, word + unescaped_bytes(u));
                } else if o.unescape_separators && (is_sep_spec(seps, c) || c == b'\\') {
                    lemma_push_no_nul(word, c);
                    lemma_word_no_nul(s, seps, o, i + 1, quote, false, word.push(c));
                } else if o.unescape_relax {
                    lemma_push_no_nul(word, b'\\');
                    lemma_push_no_nul(word.push(b'\\'), c);
                    lemma_word_no_nul(s, seps, o, i + 1, quote, false, word.push(b'\\').push(c));
                }
            } else {
                lemma_push_no_nul(word, c);
                lemma_word_no_nul(s, seps, o, i + 1, quote, false, word.push(c));
            }
        } else if quote != 0 {
            if c == quote {
                if !o.unquote {
                    lemma_push_no_nul(word, c);
                }
                lemma_word_no_nul(s, seps, o, i + 1, 0, false, if o.unquote { word } else { word.push(c) });
            } else if c == b'\\' && !o.retain_escape {
                lemma_word_no_nul(s, seps, o, i + 1, quote, true, word);
            } else {
                lemma_push_no_nul(word, c);
                lemma_word_no_nul(s, seps, o, i + 1, quote, false, word.push(c));
            }
        } else {
            if (c == b'\'' || c == b'"') && (o.keep_quote || o.unquote) {
                if !o.unquote {
                    lemma_push_no_nul(word, c);
                }
                lemma_word_no_nul(s, seps, o, i + 1, c, false, if o.unquote { word } else { word.push(c) });
            } else if c == b'\\' && !o.retain_escape {
                lemma_word_no_nul(s, seps, o, i + 1, 0, true, word);
            } else if is_sep_spec(seps, c) {
                if !o.dont_coalesce_separators && !o.retain_separators {
                    lemma_after_no_nul(s, seps, i, word);
                }
            } else {
                lemma_push_no_nul(word, c);
                lemma_word_no_nul(s, seps, o, i + 1, 0, false, word.push(c));
            }
        }
    } else {
        // The input ended. A relaxed trailing backslash keeps the `\\`.
        if backslash && o.unescape_relax && (quote == 0 || o.relax) {
            lemma_push_no_nul(word, b'\\');
        }
    }
}

/// The first loop only skips separators, so the word it hands to the second
/// one starts empty and stays NUL-free.
proof fn lemma_skip_no_nul(s: Seq<u8>, seps: Seq<u8>, o: Opts, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        skip_spec(s, seps, o, i) matches Step::Done { word: Some(w), .. } ==> has_no_nul(w),
    decreases s.len() - i,
{
    let c = at(s, i);
    if c != 0 {
        if is_sep_spec(seps, c) {
            if !o.dont_coalesce_separators {
                lemma_skip_no_nul(s, seps, o, i + 1);
            }
        } else {
            assert(has_no_nul(Seq::<u8>::empty()));
            lemma_word_no_nul(s, seps, o, i, 0, false, Seq::empty());
        }
    }
}

/// A word `extract_first_word()` returns holds no NUL byte, whatever the
/// separators and the flags.
pub proof fn lemma_extract_no_nul(s: Seq<u8>, seps: Seq<u8>, o: Opts)
    ensures
        extract_spec(s, seps, o) matches Step::Done { word: Some(w), .. } ==> has_no_nul(w),
{
    if !(o.keep_quote && o.unquote) {
        lemma_skip_no_nul(s, seps, o, 0);
    }
}

// ---------------------------------------------------------------------------
// The code.
// ---------------------------------------------------------------------------

/// What one call gives, see `Step`.
pub enum Extracted {
    Done { word: Option<Vec<u8>>, next: Option<usize> },
    Failed { error: ExtractError, at: usize },
}

impl Extracted {
    pub open spec fn view(self) -> Step {
        match self {
            Extracted::Done { word, next } => Step::Done {
                word: match word {
                    Some(w) => Some(w@),
                    None => None,
                },
                next: match next {
                    Some(j) => Some(j as int),
                    None => None,
                },
            },
            Extracted::Failed { error, at } => Step::Failed { error, at: at as int },
        }
    }

    /// The cursor is left inside an input of `len` bytes, or at its end.
    pub open spec fn within(self, len: usize) -> bool {
        match self {
            Extracted::Done { word, next } => next matches Some(j) ==> j <= len,
            Extracted::Failed { error, at } => at <= len,
        }
    }
}

fn byte_at(s: &[u8], i: usize) -> (c: u8)
    ensures
        c == at(s@, i as int),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

fn is_sep(seps: &[u8], c: u8) -> (r: bool)
    ensures
        r == is_sep_spec(seps@, c),
{
    if c == 0 {
        return false;
    }
    let mut k = 0;
    while k < seps.len()
        invariant
            k <= seps.len(),
            c != 0,
            forall|j: int| 0 <= j < k ==> seps[j] != c,
        decreases seps.len() - k,
    {
        if seps[k] == c {
            assert(seps@[k as int] == c);
            assert(seps@.contains(c));
            return true;
        }
        k += 1;
    }
    false
}

// port: src/basic/hexdecoct.c unhexchar tested=words_differential
fn unhexchar(c: u8) -> (r: Option<u32>)
    ensures
        r == hex_spec(c),
{
    if b'0' <= c && c <= b'9' {
        Some((c - b'0') as u32)
    } else if b'a' <= c && c <= b'f' {
        Some((c - b'a' + 10) as u32)
    } else if b'A' <= c && c <= b'F' {
        Some((c - b'A' + 10) as u32)
    } else {
        None
    }
}

// port: src/basic/hexdecoct.c unoctchar tested=words_differential
fn unoctchar(c: u8) -> (r: Option<u32>)
    ensures
        r == oct_spec(c),
{
    if b'0' <= c && c <= b'7' {
        Some((c - b'0') as u32)
    } else {
        None
    }
}

fn hex2(s: &[u8], i: usize) -> (r: Option<u32>)
    requires
        i <= s.len(),
    ensures
        r == hex2_spec(s@, i as int),
        r is Some ==> i + 2 <= s.len(),
{
    let a = unhexchar(byte_at(s, i))?;
    let b = unhexchar(byte_at(s, i + 1))?;
    Some(a << 4 | b)
}

fn hex4(s: &[u8], i: usize) -> (r: Option<u32>)
    requires
        i <= s.len(),
    ensures
        r == hex4_spec(s@, i as int),
        r is Some ==> i + 4 <= s.len(),
{
    let a = hex2(s, i)?;
    let b = hex2(s, i + 2)?;
    Some(a << 8 | b)
}

fn hex8(s: &[u8], i: usize) -> (r: Option<u32>)
    requires
        i <= s.len(),
    ensures
        r == hex8_spec(s@, i as int),
        r is Some ==> i + 8 <= s.len(),
{
    let a = hex4(s, i)?;
    let b = hex4(s, i + 4)?;
    Some(a << 16 | b)
}

fn oct3(s: &[u8], i: usize) -> (r: Option<u32>)
    requires
        i <= s.len(),
    ensures
        r == oct3_spec(s@, i as int),
        r is Some ==> i + 3 <= s.len(),
{
    let a = unoctchar(byte_at(s, i))?;
    let b = unoctchar(byte_at(s, i + 1))?;
    let c = unoctchar(byte_at(s, i + 2))?;
    Some(a << 6 | b << 3 | c)
}

fn simple_escape(c: u8) -> (r: Option<u8>)
    ensures
        r == simple_escape_spec(c),
{
    if c == b'a' {
        Some(0x07u8)
    } else if c == b'b' {
        Some(0x08u8)
    } else if c == b'f' {
        Some(0x0cu8)
    } else if c == b'n' {
        Some(b'\n')
    } else if c == b'r' {
        Some(b'\r')
    } else if c == b't' {
        Some(b'\t')
    } else if c == b'v' {
        Some(0x0bu8)
    } else if c == b'\\' {
        Some(b'\\')
    } else if c == b'"' {
        Some(b'"')
    } else if c == b'\'' {
        Some(b'\'')
    } else if c == b's' {
        Some(b' ')
    } else {
        None
    }
}

/// `cunescape_one()` with `accept_nul` false: the escape that starts at
/// `s[i]`, the byte after a backslash.
// port: src/basic/escape.c cunescape_one partial
fn cunescape_one(s: &[u8], i: usize) -> (r: Option<Unescaped>)
    requires
        i < s.len(),
    ensures
        r == cunescape_spec(s@, i as int),
        r matches Some(u) ==> 1 <= u.len && i + u.len <= s.len(),
{
    let c = s[i];
    if let Some(v) = simple_escape(c) {
        return Some(Unescaped { value: v as u32, eight_bit: false, len: 1 });
    }
    if c == b'x' {
        match hex2(s, i + 1) {
            Some(v) => if v != 0 {
                Some(Unescaped { value: v, eight_bit: true, len: 3 })
            } else {
                None
            },
            None => None,
        }
    } else if c == b'u' {
        match hex4(s, i + 1) {
            Some(v) => if v != 0 && !(0xd800 <= v && v <= 0xdfff) {
                Some(Unescaped { value: v, eight_bit: false, len: 5 })
            } else {
                None
            },
            None => None,
        }
    } else if c == b'U' {
        match hex8(s, i + 1) {
            Some(v) => if v != 0 && unichar_is_valid(v) {
                Some(Unescaped { value: v, eight_bit: false, len: 9 })
            } else {
                None
            },
            None => None,
        }
    } else if b'0' <= c && c <= b'7' {
        match oct3(s, i) {
            Some(v) => if v != 0 && v <= 255 {
                Some(Unescaped { value: v, eight_bit: true, len: 3 })
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// The first loop of `extract_first_word()`: the result if there is no
/// word to read, else where the word starts.
fn skip(input: &[u8], seps: &[u8], o: &Opts) -> (r: Result<usize, Extracted>)
    ensures
        match r {
            Ok(i) => i < input.len() && skip_spec(input@, seps@, *o, 0) == word_spec(
                input@,
                seps@,
                *o,
                i as int,
                0,
                false,
                Seq::empty(),
            ),
            Err(e) => e@ == skip_spec(input@, seps@, *o, 0) && e.within(input.len()),
        },
{
    let mut i: usize = 0;
    loop
        invariant
            i <= input.len(),
            skip_spec(input@, seps@, *o, 0) == skip_spec(input@, seps@, *o, i as int),
        decreases input.len() - i,
    {
        let c = byte_at(input, i);
        if c == 0 {
            return Err(
                Extracted::Done { word: if o.dont_coalesce_separators {
                    Some(Vec::new())
                } else {
                    None
                }, next: None },
            );
        } else if is_sep(seps, c) {
            if o.dont_coalesce_separators {
                return Err(
                    Extracted::Done { word: Some(Vec::new()), next: Some(
                        if o.retain_separators {
                            i
                        } else {
                            i + 1
                        },
                    ) },
                );
            }
        } else {
            // A non-separator: there will be a word, even if empty.
            return Ok(i);
        }
        i += 1;
    }
}

/// Skip the coalesced separators after a word.
fn after(input: &[u8], seps: &[u8], from: usize, word: Vec<u8>) -> (r: Extracted)
    requires
        from <= input.len(),
    ensures
        r@ == after_spec(input@, seps@, from as int, word@),
        r.within(input.len()),
{
    let mut i = from;
    loop
        invariant
            i <= input.len(),
            after_spec(input@, seps@, from as int, word@) == after_spec(input@, seps@, i as int, word@),
        decreases input.len() - i,
    {
        let c = byte_at(input, i);
        if c == 0 {
            return Extracted::Done { word: Some(word), next: None };
        }
        if !is_sep(seps, c) {
            return Extracted::Done { word: Some(word), next: Some(i) };
        }
        i += 1;
    }
}

/// `extract_first_word()` on `input`, the rest of the string from the
/// cursor on. Returns the word and where the cursor goes.
// port: src/basic/extract-word.c extract_first_word tested=words_differential
pub fn extract(input: &[u8], seps: &[u8], o: &Opts) -> (r: Extracted)
    ensures
        r@ == extract_spec(input@, seps@, *o),
        r.within(input.len()),
{
    if o.keep_quote && o.unquote {
        return Extracted::Failed { error: ExtractError::BadFlags, at: 0 };
    }
    let mut i = match skip(input, seps, o) {
        Ok(i) => i,
        Err(e) => return e,
    };
    let mut word: Vec<u8> = Vec::new();
    let mut quote: u8 = 0;
    let mut backslash = false;
    loop
        invariant
            i <= input.len(),
            extract_spec(input@, seps@, *o) == word_spec(input@, seps@, *o, i as int, quote, backslash, word@),
        decreases input.len() - i,
    {
        let c = byte_at(input, i);
        if backslash {
            if c == 0 {
                if o.unescape_relax && (quote == 0 || o.relax) {
                    // Keep an unquoted trailing backslash verbatim.
                    word.push(b'\\');
                    return Extracted::Done { word: Some(word), next: None };
                }
                if o.relax {
                    return Extracted::Done { word: Some(word), next: None };
                }
                return Extracted::Failed { error: ExtractError::TrailingBackslash, at: i };
            }
            if o.cunescape || o.unescape_separators || o.unescape_relax {
                let decoded = if o.cunescape {
                    cunescape_one(input, i)
                } else {
                    None
                };
                match decoded {
                    Some(u) => {
                        // A valid escape sequence.
                        let ghost before = word@;
                        if u.eight_bit {
                            let v = u.value;
                            let b = v & 0xff;
                            assert(b < 256) by (bit_vector)
                                requires
                                    b == v & 0xff,
                            ;
                            word.push(b as u8);
                        } else {
                            push_utf8(&mut word, u.value);
                        }
                        assert(word@ =~= before + unescaped_bytes(u));
                        i += u.len;
                    },
                    None => {
                        if o.unescape_separators && (is_sep(seps, c) || c == b'\\') {
                            // An escaped separator or the escape character itself.
                            word.push(c);
                        } else if o.unescape_relax {
                            word.push(b'\\');
                            word.push(c);
                        } else {
                            return Extracted::Failed { error: ExtractError::BadEscape, at: i };
                        }
                        i += 1;
                    },
                }
            } else {
                word.push(c);
                i += 1;
            }
            backslash = false;
        } else if quote != 0 {
            // Inside single or double quotes.
            if c == 0 {
                if o.relax {
                    return Extracted::Done { word: Some(word), next: None };
                }
                return Extracted::Failed { error: ExtractError::UnbalancedQuote, at: i };
            } else if c == quote {
                // Found the end quote.
                quote = 0;
                if !o.unquote {
                    word.push(c);
                }
            } else if c == b'\\' && !o.retain_escape {
                backslash = true;
            } else {
                word.push(c);
            }
            i += 1;
        } else {
            if c == 0 {
                return Extracted::Done { word: Some(word), next: None };
            } else if (c == b'\'' || c == b'"') && (o.keep_quote || o.unquote) {
                quote = c;
                if !o.unquote {
                    word.push(c);
                }
            } else if c == b'\\' && !o.retain_escape {
                backslash = true;
            } else if is_sep(seps, c) {
                if o.dont_coalesce_separators {
                    return Extracted::Done { word: Some(word), next: Some(
                        if o.retain_separators {
                            i
                        } else {
                            i + 1
                        },
                    ) };
                }
                if o.retain_separators {
                    return Extracted::Done { word: Some(word), next: Some(i) };
                }
                // Skip additional coalesced separators.
                return after(input, seps, i, word);
            } else {
                word.push(c);
            }
            i += 1;
        }
    }
}

/// The words from the cursor `p` of `s` on; `None` is upstream's `NULL`.
pub open spec fn rest_spec(s: Seq<u8>, p: Option<int>, seps: Seq<u8>, o: Opts) -> Result<Seq<Seq<u8>>, ExtractError> {
    match p {
        Some(i) => split_spec(s.skip(i), seps, o),
        None => Ok(Seq::empty()),
    }
}

/// The words `words_spec()` gives from the cursor `p` of `s` on.
pub open spec fn rest_words(s: Seq<u8>, p: Option<int>, seps: Seq<u8>, o: Opts) -> Seq<Seq<u8>> {
    match p {
        Some(i) => words_spec(s.skip(i), seps, o),
        None => Seq::empty(),
    }
}

pub open spec fn cursor(p: Option<usize>) -> Option<int> {
    match p {
        Some(i) => Some(i as int),
        None => None,
    }
}

/// Taking the words one by one adds up: what was there before, one more
/// word and the rest.
pub proof fn lemma_prepend(a: Seq<Seq<u8>>, w: Seq<u8>, r: Result<Seq<Seq<u8>>, ExtractError>)
    ensures
        prepend(a, prepend(seq![w], r)) == prepend(a.push(w), r),
        prepend(a, Ok(Seq::empty())) == Ok::<_, ExtractError>(a),
        prepend(Seq::empty(), r) == r,
{
    match r {
        Ok(t) => {
            assert(a + (seq![w] + t) =~= a.push(w) + t);
            assert(Seq::<Seq<u8>>::empty() + t =~= t);
        },
        Err(_) => {},
    }
    assert(a + Seq::<Seq<u8>>::empty() =~= a);
}

/// A word and where the next one is looked for, counted from the start of
/// the input; `None` is upstream's `NULL`, the end of it.
pub struct NextWord {
    pub word: Vec<u8>,
    pub next: Option<usize>,
}

/// [`extract`] at `s[at..]`, for a caller that takes one word after the
/// other. `None` when there is no word left.
pub fn extract_at(s: &[u8], at: usize, seps: &[u8], o: &Opts) -> (r: Result<Option<NextWord>, ExtractError>)
    requires
        at <= s.len(),
        !o.retain_separators,
    ensures
        r matches Ok(Some(w)) ==> (w.next matches Some(j) ==> at < j <= s.len()),
        match extract_spec(s@.skip(at as int), seps@, *o) {
            Step::Failed { error, .. } => r == Err::<Option<NextWord>, _>(error),
            Step::Done { word: None, .. } => r == Ok::<Option<NextWord>, ExtractError>(None),
            Step::Done { word: Some(w), next } => r matches Ok(Some(x)) && x.word@ == w && cursor(x.next)
                == match next {
                Some(j) => Some(at + j),
                None => None,
            },
        },
        rest_spec(s@, Some(at as int), seps@, *o) == match r {
            Err(e) => Err(e),
            Ok(None) => Ok(Seq::empty()),
            Ok(Some(w)) => prepend(seq![w.word@], rest_spec(s@, cursor(w.next), seps@, *o)),
        },
        rest_words(s@, Some(at as int), seps@, *o) == match r {
            Ok(Some(w)) => seq![w.word@] + rest_words(s@, cursor(w.next), seps@, *o),
            _ => Seq::empty(),
        },
{
    let rest = slice_subrange(s, at, s.len());
    proof {
        assert(rest@ =~= s@.skip(at as int));
        assert forall|j: int| 0 <= j <= rest.len() implies #[trigger] rest@.skip(j) == s@.skip(at + j) by {
            assert(rest@.skip(j) =~= s@.skip(at + j));
        }
        lemma_extract_moves(rest@, seps@, *o);
    }
    match extract(rest, seps, o) {
        Extracted::Failed { error, .. } => Err(error),
        Extracted::Done { word: None, .. } => Ok(None),
        Extracted::Done { word: Some(word), next } => {
            proof {
                lemma_prepend(seq![word@], word@, Ok(Seq::empty()));
                assert(seq![word@] + Seq::<Seq<u8>>::empty() =~= seq![word@]);
            }
            let next = match next {
                Some(j) => Some(at + j),
                None => None,
            };
            Ok(Some(NextWord { word, next }))
        },
    }
}

pub open spec fn words_view(s: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    Seq::new(s.len(), |i: int| s[i]@)
}

pub open spec fn split_view(r: Result<Vec<Vec<u8>>, ExtractError>) -> Result<Seq<Seq<u8>>, ExtractError> {
    match r {
        Ok(v) => Ok(words_view(v@)),
        Err(e) => Err(e),
    }
}

/// All words of `input`, see `split_spec()`.
pub fn split(input: &[u8], seps: &[u8], o: &Opts) -> (r: Result<Vec<Vec<u8>>, ExtractError>)
    ensures
        split_view(r) == split_spec(input@, seps@, *o),
{
    let mut words: Vec<Vec<u8>> = Vec::new();
    let mut pos: usize = 0;
    assert(input@.skip(0) =~= input@);
    assert(words_view(words@) =~= Seq::<Seq<u8>>::empty());
    assert(forall|t: Seq<Seq<u8>>| Seq::<Seq<u8>>::empty() + t =~= t);
    loop
        invariant
            pos <= input.len(),
            split_spec(input@, seps@, *o) == prepend(
                words_view(words@),
                split_spec(input@.skip(pos as int), seps@, *o),
            ),
        decreases input.len() - pos,
    {
        let rest = slice_subrange(input, pos, input.len());
        assert(rest@ =~= input@.skip(pos as int));
        let ghost before = words_view(words@);
        match extract(rest, seps, o) {
            Extracted::Failed { error, .. } => return Err(error),
            Extracted::Done { word: None, .. } => {
                assert(before + Seq::<Seq<u8>>::empty() =~= before);
                return Ok(words);
            },
            Extracted::Done { word: Some(w), next } => {
                let ghost wv = w@;
                words.push(w);
                assert(words_view(words@) =~= before + seq![wv]);
                match next {
                    None => return Ok(words),
                    Some(j) => {
                        if j == 0 {
                            return Ok(words);
                        }
                        assert(rest@.skip(j as int) =~= input@.skip(pos + j));
                        assert(forall|t: Seq<Seq<u8>>| #![auto] (before + seq![wv]) + t =~= before + (seq![wv] + t));
                        pos += j;
                    },
                }
            },
        }
    }
}

/// `ExtractFlags` from upstream's bit values.
pub open spec fn opts_spec(bits: u16) -> Opts {
    Opts {
        relax: bits & 1 != 0,
        cunescape: bits & 2 != 0,
        unescape_relax: bits & 4 != 0,
        unescape_separators: bits & 8 != 0,
        keep_quote: bits & 16 != 0,
        unquote: bits & 32 != 0,
        dont_coalesce_separators: bits & 64 != 0,
        retain_escape: bits & 128 != 0,
        retain_separators: bits & 256 != 0,
    }
}

pub fn opts(bits: u16) -> (o: Opts)
    ensures
        o == opts_spec(bits),
{
    Opts {
        relax: bits & 1 != 0,
        cunescape: bits & 2 != 0,
        unescape_relax: bits & 4 != 0,
        unescape_separators: bits & 8 != 0,
        keep_quote: bits & 16 != 0,
        unquote: bits & 32 != 0,
        dont_coalesce_separators: bits & 64 != 0,
        retain_escape: bits & 128 != 0,
        retain_separators: bits & 256 != 0,
    }
}

} // verus!

// ---------------------------------------------------------------------------
// The interface with flags as bits and the cursor as a slice. Not verified:
// it moves the cursor where the verified functions say and strings their
// calls together.
// ---------------------------------------------------------------------------

/// `ExtractFlags`. Combine with `|`. `KEEP_QUOTE` and `UNQUOTE` exclude each
/// other; upstream asserts that, here the call fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ExtractFlags(u16);

impl ExtractFlags {
    pub const NONE: ExtractFlags = ExtractFlags(0);
    /// Allow unbalanced quotes and eat up a trailing backslash.
    pub const RELAX: ExtractFlags = ExtractFlags(1 << 0);
    /// Unescape known C escape sequences.
    pub const CUNESCAPE: ExtractFlags = ExtractFlags(1 << 1);
    /// Allow and keep unknown escape sequences and a trailing backslash.
    pub const UNESCAPE_RELAX: ExtractFlags = ExtractFlags(1 << 2);
    /// Unescape escaped separators and backslashes.
    pub const UNESCAPE_SEPARATORS: ExtractFlags = ExtractFlags(1 << 3);
    /// Don't split inside `""` and `''`, and keep the quotes.
    pub const KEEP_QUOTE: ExtractFlags = ExtractFlags(1 << 4);
    /// Don't split inside `""` and `''`, and remove the quotes.
    pub const UNQUOTE: ExtractFlags = ExtractFlags(1 << 5);
    /// Each separator ends a word, so adjacent ones give empty words.
    pub const DONT_COALESCE_SEPARATORS: ExtractFlags = ExtractFlags(1 << 6);
    /// A backslash is an ordinary character.
    pub const RETAIN_ESCAPE: ExtractFlags = ExtractFlags(1 << 7);
    /// Leave the cursor on the separator after a word.
    pub const RETAIN_SEPARATORS: ExtractFlags = ExtractFlags(1 << 8);

    pub fn contains(self, other: ExtractFlags) -> bool {
        self.0 & other.0 == other.0
    }

    /// The raw bits, as upstream numbers them.
    pub fn bits(self) -> u16 {
        self.0
    }

    /// Flags from upstream's bit values; unknown bits are dropped.
    pub fn from_bits_truncate(bits: u16) -> ExtractFlags {
        ExtractFlags(bits & 0x1ff)
    }

    /// One field for each flag, as the verified code takes them.
    pub fn opts(self) -> Opts {
        opts(self.0)
    }
}

impl BitOr for ExtractFlags {
    type Output = ExtractFlags;
    fn bitor(self, rhs: ExtractFlags) -> ExtractFlags {
        ExtractFlags(self.0 | rhs.0)
    }
}

/// `WHITESPACE`: the default separators.
pub const WHITESPACE: &[u8] = b" \t\n\r";

impl fmt::Display for ExtractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            ExtractError::TrailingBackslash => "trailing backslash",
            ExtractError::BadEscape => "invalid escape sequence",
            ExtractError::UnbalancedQuote => "unbalanced quoting",
            ExtractError::BadFlags => "KEEP_QUOTE and UNQUOTE cannot be combined",
        })
    }
}

impl std::error::Error for ExtractError {}

/// `extract_first_word()`. `p` is the cursor: the rest of the input, or
/// `None` once the input is used up (upstream's `*p = NULL`). Returns the
/// word, or `None` when there is no further word. On error the cursor is
/// left at the character that failed, as upstream does.
///
/// `separators` defaults to `WHITESPACE`.
pub fn extract_first_word(
    p: &mut Option<&[u8]>,
    separators: Option<&[u8]>,
    flags: ExtractFlags,
) -> Result<Option<Vec<u8>>, ExtractError> {
    if flags.contains(ExtractFlags::KEEP_QUOTE | ExtractFlags::UNQUOTE) {
        return Err(ExtractError::BadFlags);
    }
    let Some(input) = *p else {
        return Ok(None);
    };
    match extract(input, separators.unwrap_or(WHITESPACE), &flags.opts()) {
        Extracted::Done { word, next } => {
            *p = next.map(|i| input.get(i..).unwrap_or_default());
            Ok(word)
        }
        Extracted::Failed { error, at } => {
            *p = Some(input.get(at..).unwrap_or_default());
            Err(error)
        }
    }
}

/// A warning from `extract_first_word_and_warn()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractWarning {
    /// "Ignoring unknown escape sequences": the word was extracted again
    /// with `UNESCAPE_RELAX`, keeping the bad escapes verbatim.
    UnknownEscapes,
}

/// `extract_first_word_and_warn()`: on an invalid escape, retry with
/// `UNESCAPE_RELAX` and report a warning instead of failing. Upstream logs
/// the warning or error; here it is returned.
// port: src/basic/extract-word.c extract_first_word_and_warn tested=words_differential
#[allow(clippy::type_complexity)]
pub fn extract_first_word_and_warn(
    p: &mut Option<&[u8]>,
    separators: Option<&[u8]>,
    flags: ExtractFlags,
) -> Result<(Option<Vec<u8>>, Option<ExtractWarning>), ExtractError> {
    let save = *p;
    match extract_first_word(p, separators, flags) {
        Ok(w) => Ok((w, None)),
        Err(ExtractError::BadFlags) => Err(ExtractError::BadFlags),
        Err(e) if flags.contains(ExtractFlags::UNESCAPE_RELAX) => Err(e),
        Err(_) => {
            *p = save;
            match extract_first_word(p, separators, flags | ExtractFlags::UNESCAPE_RELAX) {
                Ok(w) => Ok((w, Some(ExtractWarning::UnknownEscapes))),
                // Still failing: unbalanced quoting, whatever the first error was.
                Err(_) => Err(ExtractError::UnbalancedQuote),
            }
        }
    }
}

/// `extract_many_words()`: up to `n` words. Returns the words found,
/// fewer than `n` when the input runs out. On error nothing is returned and
/// the cursor stays where the failing call left it.
// port: src/basic/extract-word.c extract_many_words_internal
pub fn extract_many_words(
    p: &mut Option<&[u8]>,
    separators: Option<&[u8]>,
    flags: ExtractFlags,
    n: usize,
) -> Result<Vec<Vec<u8>>, ExtractError> {
    let mut words = Vec::with_capacity(n);
    while words.len() < n {
        match extract_first_word(p, separators, flags)? {
            Some(w) => words.push(w),
            None => break,
        }
    }
    Ok(words)
}

/// All words of `input`, as repeated `extract_first_word()` calls give
/// them. Stops at the first error. With `RETAIN_SEPARATORS` and
/// `DONT_COALESCE_SEPARATORS` together the cursor never moves past a
/// separator, so splitting stops there instead of looping.
pub fn split_words(input: &[u8], separators: Option<&[u8]>, flags: ExtractFlags) -> Result<Vec<Vec<u8>>, ExtractError> {
    split(input, separators.unwrap_or(WHITESPACE), &flags.opts())
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use ExtractFlags as F;

    /// One call, as upstream's test_extract_first_word() checks it: the
    /// return value, the word, and the rest of the input (`None` for NULL).
    fn one(input: &str, sep: Option<&str>, flags: ExtractFlags) -> (Result<Option<String>, ()>, Option<String>) {
        let mut p = Some(input.as_bytes());
        let r = extract_first_word(&mut p, sep.map(str::as_bytes), flags)
            .map(|w| w.map(|w| String::from_utf8_lossy(&w).into_owned()))
            .map_err(|_| ());
        (r, p.map(|r| String::from_utf8_lossy(r).into_owned()))
    }

    fn ok(w: &str) -> Result<Option<String>, ()> {
        Ok(Some(w.to_owned()))
    }

    fn rest(r: &str) -> Option<String> {
        Some(r.to_owned())
    }

    #[test]
    fn retain_separators() {
        assert_eq!(one("foo bar", None, F::RETAIN_SEPARATORS), (ok("foo"), rest(" bar")));
        assert_eq!(one("a::b", Some(":"), F::DONT_COALESCE_SEPARATORS | F::RETAIN_SEPARATORS), (ok("a"), rest("::b")));
    }

    #[test]
    fn eight_bit_and_utf8() {
        let mut p = Some(&b"\\xff\\303\\U0001F600"[..]);
        let w = extract_first_word(&mut p, None, F::CUNESCAPE).unwrap().unwrap();
        assert_eq!(w, b"\xff\xc3\xf0\x9f\x98\x80");
        // \U refuses noncharacters, \u allows them.
        assert!(split_words(b"\\U0000FFFE", None, F::CUNESCAPE).is_err());
        assert_eq!(split_words(b"\\uFFFE", None, F::CUNESCAPE).unwrap(), vec![b"\xef\xbf\xbe".to_vec()]);
        assert!(split_words(b"\\uD800", None, F::CUNESCAPE).is_err());
        assert!(split_words(b"\\400", None, F::CUNESCAPE).is_err());
    }

    #[test]
    fn and_warn() {
        let mut p = Some(&b"a\\qb c"[..]);
        let r = extract_first_word_and_warn(&mut p, None, F::CUNESCAPE);
        assert_eq!(r, Ok((Some(b"a\\qb".to_vec()), Some(ExtractWarning::UnknownEscapes))));
        assert_eq!(p, Some(&b"c"[..]));
        let mut p = Some(&b"'a"[..]);
        assert_eq!(extract_first_word_and_warn(&mut p, None, F::UNQUOTE), Err(ExtractError::UnbalancedQuote));
    }

    // The extract_many_words test from src/test/test-extract-word.c at v263.
    #[test]
    fn many_words_upstream() {
        let ws_colon: &[u8] = b": \t\n\r";
        let strs = |v: Vec<Vec<u8>>| v.into_iter().map(|w| String::from_utf8(w).unwrap()).collect::<Vec<_>>();
        let empty = |p: Option<&[u8]>| p.is_none_or(<[u8]>::is_empty);

        let mut p = Some(&b"foobar waldi piep"[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 3).unwrap()), ["foobar", "waldi", "piep"]);
        assert!(empty(p));

        let mut p = Some(&b"foobar:waldi:piep ba1:ba2"[..]);
        assert_eq!(strs(extract_many_words(&mut p, Some(ws_colon), F::NONE, 3).unwrap()), ["foobar", "waldi", "piep"]);
        assert!(!empty(p));
        assert_eq!(strs(extract_many_words(&mut p, Some(ws_colon), F::NONE, 3).unwrap()), ["ba1", "ba2"]);
        assert!(empty(p));

        let mut p = Some(&b"'foobar' wa\"ld\"i   "[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 3).unwrap()), ["'foobar'", "wa\"ld\"i"]);
        assert!(empty(p));

        let mut p = Some(&b"'foobar' wa\"ld\"i   "[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::UNQUOTE, 3).unwrap()), ["foobar", "waldi"]);
        assert!(empty(p));

        for input in [&b""[..], b"  "] {
            let mut p = Some(input);
            assert!(extract_many_words(&mut p, None, F::NONE, 3).unwrap().is_empty());
            assert!(empty(p));
        }

        let mut p = Some(&b"foobar"[..]);
        assert!(extract_many_words(&mut p, None, F::NONE, 0).unwrap().is_empty());
        assert_eq!(p, Some(&b"foobar"[..]));

        let mut p = Some(&b"foobar waldi"[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 1).unwrap()), ["foobar"]);
        assert_eq!(p, Some(&b"waldi"[..]));

        let mut p = Some(&b"     foobar    "[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 1).unwrap()), ["foobar"]);
        assert!(empty(p));

        let input = "gęślą:👊🔪💐 가너도루";
        let mut p = Some(input.as_bytes());
        assert_eq!(strs(extract_many_words(&mut p, Some(ws_colon), F::NONE, 3).unwrap()), ["gęślą", "👊🔪💐", "가너도루"]);
        assert!(empty(p));
    }

    #[test]
    fn split_terminates() {
        let f = F::DONT_COALESCE_SEPARATORS | F::RETAIN_SEPARATORS;
        assert_eq!(split_words(b"a:b", Some(b":"), f).unwrap(), vec![b"a".to_vec(), Vec::new()]);
        assert_eq!(split_words(b"a::b", Some(b":"), F::DONT_COALESCE_SEPARATORS).unwrap().len(), 3);
    }

    /// `split_words()` is the verified `split()`; it has to give what
    /// repeated `extract_first_word()` calls give.
    #[test]
    fn split_is_repeated_extraction() {
        fn by_calls(input: &[u8], sep: Option<&[u8]>, flags: ExtractFlags) -> Result<Vec<Vec<u8>>, ExtractError> {
            let mut p = Some(input);
            let mut words = Vec::new();
            loop {
                let before = p.map(<[u8]>::len);
                match extract_first_word(&mut p, sep, flags)? {
                    Some(w) => words.push(w),
                    None => break,
                }
                if p.map(<[u8]>::len) == before {
                    break;
                }
            }
            Ok(words)
        }
        let alphabet = b"ab  \t::'\"\\\\x41n\0";
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |n: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        for _ in 0..50_000 {
            let len = next(12) as usize;
            let input: Vec<u8> = (0..len).map(|_| alphabet[next(alphabet.len() as u64) as usize]).collect();
            let flags = ExtractFlags::from_bits_truncate(next(512) as u16);
            let sep = if next(2) == 0 { None } else { Some(&b": "[..]) };
            assert_eq!(split_words(&input, sep, flags), by_calls(&input, sep, flags), "{input:?} {flags:?}");
        }
    }

    #[test]
    fn nul_ends_input() {
        assert_eq!(split_words(b"a b\0c d", None, F::NONE).unwrap(), vec![b"a".to_vec(), b"b".to_vec()]);
    }
}
