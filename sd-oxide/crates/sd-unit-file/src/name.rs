// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit names, ported from systemd v263's `src/basic/unit-name.c`:
//! validation, templates and instances, names built from paths, mangling of
//! command line arguments, and slice names. Escaping is in `escape.rs`.
//!
//! The logic works on byte strings and sits in `verus!`, checked by
//! [Verus]. A plain build erases the specifications and proofs. The `&str`
//! functions after the `verus!` block are the public interface most callers
//! use; they only convert between strings and bytes (a valid unit name is
//! always ASCII) and are not verified.
//!
//! Verus proves, for all inputs:
//!
//! - nothing in the `verus!` block panics: every index is in bounds, no
//!   arithmetic overflows, every loop ends. This includes SipHash in
//!   `siphash.rs` and `is_device_path()` in `path.rs`;
//! - validation matches a written grammar. [`classify`] and
//!   [`is_valid_bytes`] return exactly `classify_spec()` and `valid_spec()`,
//!   which rest on `resolve::parse_spec()`, upstream's
//!   `unit_name_is_valid()` as a definition. `lemma_grammar_plain`,
//!   `lemma_grammar_at` and `lemma_grammar_complete` show that definition
//!   to be the grammar `prefix ["@" [instance]] "." type` with the
//!   character sets and the length limit of `unit-name.c`, in both
//!   directions, and that the kind and the parts of a name are the ones the
//!   grammar gives;
//! - [`prefix_is_valid_bytes`], [`instance_is_valid_bytes`],
//!   [`suffix_is_valid_bytes`], [`prefix_end`], [`instance_range`],
//!   [`prefix_and_instance_end`], [`type_of_name`], [`change_suffix_bytes`],
//!   [`build_bytes`], [`replace_instance_bytes`], [`template_bytes`],
//!   [`is_hashed_bytes`], [`slice_name_is_valid_bytes`],
//!   [`slice_build_parent_bytes`], [`slice_build_subslice_bytes`] and
//!   [`prefix_equal_bytes`] each return exactly their `*_spec()`;
//! - `unit_name_build()` with valid parts fails exactly when the name would
//!   be 256 bytes or longer (`lemma_build`), and a built name comes apart
//!   into the prefix, instance and suffix it was built from
//!   (`lemma_build_parts`);
//! - the escape of a string that is not empty is a valid prefix
//!   (`lemma_escape_is_prefix`); putting an instance name's own instance
//!   back changes nothing (`lemma_replace_own_instance`); the template of
//!   an instance name, with the instance put in, is the name again
//!   (`lemma_template_instance`);
//! - [`escape_mangle`] returns exactly `escape_mangle_spec()`, and
//!   [`mangle_bytes`] returns exactly `mangle_head_spec()` or, when that
//!   leaves the question open, `mangle_rest_spec()`; the one exception is
//!   an absolute path, which may instead give a valid plain name or the
//!   strict mode's type mismatch. Without `glob`, every name it returns is
//!   valid;
//! - [`hash_long_with`] returns exactly `hash_long_spec()` for a given hash
//!   value, and [`to_path_bytes`] unescapes exactly the prefix of a valid
//!   name that is not hashed.
//!
//! Not proved, only free of panics: which name [`from_path_bytes`] and
//! [`from_path_instance_bytes`] give beyond its being a valid name of the
//! right kind, and with that the `.device` and `.mount` names of
//! [`mangle_bytes`]. They go through `path_simplify()` and
//! `path_is_normalized()`, which have no specification (see `escape.rs`),
//! and through SipHash, whose value has none either. The differential
//! tests (`tests/name_differential.rs`) compare all of these with v263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and knows the bytes of an array literal but
// not those of a byte string.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains, clippy::byte_char_slices)]
// The rest ask for another spelling of the same code. It is spelled the way
// the proofs follow it.
#![allow(
    clippy::assign_op_pattern,
    clippy::len_zero,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::single_match
)]

use crate::escape::{self, EscapeError};
use sd_verified::bytes::{append, bytes_eq, find_last, tail_eq, to_vec};
use sd_verified::hex::hexchar;
use crate::path;
use crate::resolve::{name_template, parse, type_of, Parts, Ty};
use crate::siphash::siphash24_string;
use crate::unit_type::UnitType;
use std::fmt;
use std::ops::BitOr;
use std::str::FromStr;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Why a name could not be escaped, unescaped, built or taken apart.
/// Upstream returns `-EINVAL` for all of these unless noted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameError {
    /// A backslash is not followed by `x` and two hex digits, or the escape
    /// is `\x00`.
    BadEscape,
    /// The path is not normalized: it has a `..` component, an over-long
    /// component, or is a relative `.`.
    PathNotNormalized,
    /// Input to path unescaping is empty.
    Empty,
    /// The unescaped path would start or end with a slash.
    SlashAtEdge,
    /// Not a valid unit name of the kind asked for. Covers everything
    /// `unit_name_is_valid()` refuses: an unknown type, a character outside
    /// `[A-Za-z0-9:_.\\@-]`, a leading `@`, 256 bytes or more.
    InvalidName,
    /// Not a valid prefix: empty, or a character outside
    /// `[A-Za-z0-9:_.\\-]`.
    InvalidPrefix,
    /// Not a valid instance: empty, or a character outside
    /// `[A-Za-z0-9:_.\\@-]`.
    InvalidInstance,
    /// Not a dot followed by a unit type.
    InvalidSuffix,
    /// The name built from a path is too long (`-ENAMETOOLONG`), or a
    /// hashed name cannot be turned back into a path.
    NameTooLong,
    /// The name is short enough not to need hashing (`-EMSGSIZE`).
    HashNotNeeded,
    /// Mangling in strict mode found a type other than the one asked for.
    TypeMismatch,
}

pub open spec fn from_escape_spec(e: EscapeError) -> NameError {
    match e {
        EscapeError::BadEscape => NameError::BadEscape,
        EscapeError::PathNotNormalized => NameError::PathNotNormalized,
        EscapeError::Empty => NameError::Empty,
        EscapeError::SlashAtEdge => NameError::SlashAtEdge,
    }
}

fn from_escape(e: EscapeError) -> (r: NameError)
    ensures
        r == from_escape_spec(e),
{
    match e {
        EscapeError::BadEscape => NameError::BadEscape,
        EscapeError::PathNotNormalized => NameError::PathNotNormalized,
        EscapeError::Empty => NameError::Empty,
        EscapeError::SlashAtEdge => NameError::SlashAtEdge,
    }
}

/// `UNIT_NAME_MAX`: a valid unit name is shorter than this many bytes.
pub const UNIT_NAME_MAX: usize = 256;

// ---------------------------------------------------------------------------
// Specification: character sets.
// ---------------------------------------------------------------------------

/// The three character sets of `unit-name.c`.
#[derive(Clone, Copy)]
pub enum Charset {
    /// `VALID_CHARS`: `[A-Za-z0-9:_.\\-]`.
    Plain,
    /// `VALID_CHARS_WITH_AT`: the same and `@`.
    WithAt,
    /// `VALID_CHARS_GLOB`: the same and `[]!*?`.
    Glob,
}

/// `VALID_CHARS`.
pub open spec fn plain_char_spec(c: u8) -> bool {
    (b'a' <= c <= b'z') || (b'A' <= c <= b'Z') || (b'0' <= c <= b'9') || c == b':' || c == b'-'
        || c == b'_' || c == b'.' || c == b'\\'
}

pub open spec fn in_charset_spec(set: Charset, c: u8) -> bool {
    match set {
        Charset::Plain => plain_char_spec(c),
        Charset::WithAt => plain_char_spec(c) || c == b'@',
        Charset::Glob => plain_char_spec(c) || c == b'@' || c == b'[' || c == b']' || c == b'!'
            || c == b'*' || c == b'?',
    }
}

/// `in_charset()`: every byte of `s` is in the set. True for the empty
/// string.
pub open spec fn all_in_spec(set: Charset, s: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> in_charset_spec(set, #[trigger] s[j])
}

/// `string_is_glob()`: holds one of `*?[`.
pub open spec fn is_glob_spec(s: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < s.len() && glob_char_spec(#[trigger] s[j])
}

pub open spec fn glob_char_spec(c: u8) -> bool {
    c == b'*' || c == b'?' || c == b'['
}

// ---------------------------------------------------------------------------
// Specification: the grammar of unit names.
//
// `crate::resolve::parse_spec()` is `unit_name_is_valid(n, UNIT_NAME_ANY)` read
// off upstream's code: 1 to 255 bytes, a last dot that is not the first
// byte, a unit type after it, only `VALID_CHARS_WITH_AT` before it, and no
// `@` as the first byte. `lemma_grammar_*` below show that this is the
// grammar
//
//     plain    = prefix "." type
//     template = prefix "@" "." type
//     instance = prefix "@" instance "." type
//     prefix   = 1*VALID_CHARS             ; no "@"
//     instance = 1*VALID_CHARS_WITH_AT
//     type     = "service" / "socket" / ... ; unit_type_from_string()
//
// with the whole name shorter than 256 bytes.
// ---------------------------------------------------------------------------

/// The kind of a valid unit name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NameKind {
    /// No `@`: `foo.service`.
    Plain,
    /// An `@` directly before the type: `foo@.service`.
    Template,
    /// An `@` with something after it: `foo@bar.service`.
    Instance,
}

/// Which kinds of name `is_valid()` accepts. Combine with `|`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NameFlags {
    plain: bool,
    template: bool,
    instance: bool,
}

impl NameFlags {
    /// The flag for `k` is set.
    pub closed spec fn accepts(self, k: NameKind) -> bool {
        match k {
            NameKind::Plain => self.plain,
            NameKind::Template => self.template,
            NameKind::Instance => self.instance,
        }
    }

    fn accepts_kind(self, k: NameKind) -> (r: bool)
        ensures
            r == self.accepts(k),
    {
        match k {
            NameKind::Plain => self.plain,
            NameKind::Template => self.template,
            NameKind::Instance => self.instance,
        }
    }
}

pub open spec fn kind_spec(p: Parts) -> NameKind {
    if p.at is None {
        NameKind::Plain
    } else if p.is_template_spec() {
        NameKind::Template
    } else {
        NameKind::Instance
    }
}

/// `unit_name_classify()`: the kind of `n`, when it is a valid unit name.
pub open spec fn classify_spec(n: Seq<u8>) -> Option<NameKind> {
    match crate::resolve::parse_spec(n) {
        Some(p) => Some(kind_spec(p)),
        None => None,
    }
}

/// `unit_name_is_valid()`.
pub open spec fn valid_spec(n: Seq<u8>, flags: NameFlags) -> bool {
    classify_spec(n) matches Some(k) && flags.accepts(k)
}

/// `unit_prefix_is_valid()`: non-empty, and no `@`.
pub open spec fn prefix_valid_spec(p: Seq<u8>) -> bool {
    p.len() > 0 && all_in_spec(Charset::Plain, p)
}

/// `unit_instance_is_valid()`: non-empty; may hold `@`.
pub open spec fn instance_valid_spec(i: Seq<u8>) -> bool {
    i.len() > 0 && all_in_spec(Charset::WithAt, i)
}

/// The unit type of a suffix such as `.service`.
pub open spec fn suffix_type_spec(s: Seq<u8>) -> Option<Ty> {
    if s.len() > 0 && s[0] == b'.' {
        crate::resolve::type_spec(s.subrange(1, s.len() as int))
    } else {
        None
    }
}

/// `unit_suffix_is_valid()`: a dot and a unit type.
pub open spec fn suffix_valid_spec(s: Seq<u8>) -> bool {
    suffix_type_spec(s) is Some
}

/// Where the prefix ends: at the first `@`, or at the type.
pub open spec fn prefix_len_spec(p: Parts) -> int {
    match p.at {
        Some(a) => a as int,
        None => p.dot as int,
    }
}

/// `unit_name_to_prefix()`.
pub open spec fn to_prefix_spec(n: Seq<u8>) -> Option<Seq<u8>> {
    match crate::resolve::parse_spec(n) {
        Some(p) => Some(n.subrange(0, prefix_len_spec(p))),
        None => None,
    }
}

/// `unit_name_to_instance()`: `Some(None)` for a plain name, the empty
/// string for a template.
pub open spec fn to_instance_spec(n: Seq<u8>) -> Option<Option<Seq<u8>>> {
    match crate::resolve::parse_spec(n) {
        Some(p) => Some(
            match p.at {
                Some(a) => Some(n.subrange(a + 1, p.dot as int)),
                None => None,
            },
        ),
        None => None,
    }
}

/// `unit_name_to_prefix_and_instance()`.
pub open spec fn to_prefix_and_instance_spec(n: Seq<u8>) -> Option<Seq<u8>> {
    match crate::resolve::parse_spec(n) {
        Some(p) => Some(n.subrange(0, p.dot as int)),
        None => None,
    }
}

/// `unit_name_to_type()`.
pub open spec fn to_type_spec(n: Seq<u8>) -> Option<Ty> {
    match crate::resolve::parse_spec(n) {
        Some(p) => Some(p.ty),
        None => None,
    }
}

/// `s` if it is a name of kind `k`, else `InvalidName`.
pub open spec fn checked_spec(s: Seq<u8>, k: NameKind) -> Result<Seq<u8>, NameError> {
    if classify_spec(s) == Some(k) {
        Ok(s)
    } else {
        Err(NameError::InvalidName)
    }
}

/// `unit_name_change_suffix()`.
pub open spec fn change_suffix_spec(n: Seq<u8>, suffix: Seq<u8>) -> Result<Seq<u8>, NameError> {
    match crate::resolve::parse_spec(n) {
        None => Err(NameError::InvalidName),
        Some(p) => if !suffix_valid_spec(suffix) {
            Err(NameError::InvalidSuffix)
        } else {
            let s = n.subrange(0, p.dot as int) + suffix;
            if classify_spec(s) is Some {
                Ok(s)
            } else {
                Err(NameError::InvalidName)
            }
        },
    }
}

/// `unit_name_build()`.
pub open spec fn build_spec(prefix: Seq<u8>, instance: Option<Seq<u8>>, suffix: Seq<u8>) -> Result<
    Seq<u8>,
    NameError,
> {
    if !suffix_valid_spec(suffix) {
        Err(NameError::InvalidSuffix)
    } else if !prefix_valid_spec(prefix) {
        Err(NameError::InvalidPrefix)
    } else {
        match instance {
            Some(i) => if !instance_valid_spec(i) {
                Err(NameError::InvalidInstance)
            } else {
                checked_spec(prefix + seq![b'@'] + i + suffix, NameKind::Instance)
            },
            None => checked_spec(prefix + suffix, NameKind::Plain),
        }
    }
}

/// `unit_name_replace_instance_full()`.
pub open spec fn replace_instance_spec(original: Seq<u8>, instance: Seq<u8>, accept_glob: bool) -> Result<
    Seq<u8>,
    NameError,
> {
    match crate::resolve::parse_spec(original) {
        None => Err(NameError::InvalidName),
        Some(p) => match p.at {
            None => Err(NameError::InvalidName),
            Some(a) => if !instance_valid_spec(instance) && !(accept_glob && all_in_spec(Charset::Glob, instance)) {
                Err(NameError::InvalidInstance)
            } else {
                let s = original.subrange(0, a + 1) + instance + original.subrange(
                    p.dot as int,
                    original.len() as int,
                );
                if accept_glob {
                    Ok(s)
                } else {
                    checked_spec(s, NameKind::Instance)
                }
            },
        },
    }
}

pub open spec fn lower_hex_spec(c: u8) -> bool {
    (b'0' <= c <= b'9') || (b'a' <= c <= b'f')
}

/// `unit_name_is_hashed()`: a plain name ending in `_` and sixteen lowercase
/// hex digits before the type.
pub open spec fn is_hashed_spec(n: Seq<u8>) -> bool {
    match crate::resolve::parse_spec(n) {
        Some(p) => {
            &&& p.at is None
            &&& p.dot >= 17
            &&& n[p.dot - 17] == b'_'
            &&& forall|j: int| p.dot - 16 <= j < p.dot ==> lower_hex_spec(#[trigger] n[j])
        },
        None => false,
    }
}

/// `hexmem()` of the low `k` bytes of `h`, lowest first.
pub open spec fn hex_le_spec(h: u64, k: nat) -> Seq<u8>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        seq![sd_verified::hex::hexchar_spec(((h & 0xff) as u8) >> 4), sd_verified::hex::hexchar_spec(((h & 0xff) as u8) & 15)] + hex_le_spec(
            h >> 8,
            (k - 1) as nat,
        )
    }
}

/// `unit_name_hash_long()`, given the hash `h` of the name.
pub open spec fn hash_long_spec(n: Seq<u8>, h: u64) -> Result<Seq<u8>, NameError> {
    let dot = sd_verified::bytes::rindex(n, b'.');
    if n.len() < 256 {
        Err(NameError::HashNotNeeded)
    } else if dot < 0 || crate::resolve::type_spec(n.subrange(dot + 1, n.len() as int)) is None {
        Err(NameError::InvalidName)
    } else {
        let len = 255 - (n.len() - dot - 1) - 16 - 2;
        checked_spec(
            n.subrange(0, len) + seq![b'_'] + hex_le_spec(h, 8) + n.subrange(dot, n.len() as int),
            NameKind::Plain,
        )
    }
}

/// How `do_escape_mangle()` writes one byte.
pub open spec fn mangle_byte(c: u8, glob: bool) -> Seq<u8> {
    if c == b'/' {
        seq![b'-']
    } else if in_charset_spec(
        if glob {
            Charset::Glob
        } else {
            Charset::WithAt
        },
        c,
    ) {
        seq![c]
    } else {
        seq![b'\\', b'x', sd_verified::hex::hexchar_spec(c >> 4), sd_verified::hex::hexchar_spec(c & 15)]
    }
}

/// `do_escape_mangle()`: every byte on its own, in order.
pub open spec fn escape_mangle_spec(s: Seq<u8>, glob: bool) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        mangle_byte(s[0], glob) + escape_mangle_spec(s.skip(1), glob)
    }
}

pub open spec fn ends_with_spec(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() >= b.len() && a.subrange(a.len() - b.len(), a.len() as int) == b
}

/// What `unit_name_mangle_with_suffix()` decides before it looks at paths:
/// refuse the empty string and a bad suffix, keep a valid name and (with
/// `glob`) a glob. `None` when none of these applies.
pub open spec fn mangle_head_spec(name: Seq<u8>, glob: bool, strict: bool, suffix: Seq<u8>) -> Option<
    Result<(Seq<u8>, bool), NameError>,
> {
    if name.len() == 0 {
        Some(Err(NameError::InvalidName))
    } else if !suffix_valid_spec(suffix) {
        Some(Err(NameError::InvalidSuffix))
    } else if crate::resolve::parse_spec(name) is Some {
        if strict && !ends_with_spec(name, suffix) {
            Some(Err(NameError::TypeMismatch))
        } else {
            Some(Ok((name, false)))
        }
    } else if glob && is_glob_spec(name) && all_in_spec(Charset::Glob, name) {
        Some(Ok((name, false)))
    } else {
        None
    }
}

/// What `unit_name_mangle_with_suffix()` does with anything that is not
/// turned into a `.device` or `.mount` name: escape, and append the suffix
/// unless there is a type already.
pub open spec fn mangle_rest_spec(name: Seq<u8>, glob: bool, suffix: Seq<u8>) -> Result<(Seq<u8>, bool), NameError> {
    let s = escape_mangle_spec(name, glob);
    let t = if (!glob || !is_glob_spec(s)) && crate::resolve::parse_spec(s) is None {
        s + suffix
    } else {
        s
    };
    if !glob && crate::resolve::parse_spec(t) is None {
        Err(NameError::InvalidName)
    } else {
        Ok((t, true))
    }
}

/// `SPECIAL_ROOT_SLICE`, `-.slice`.
pub open spec fn root_slice_spec() -> Seq<u8> {
    seq![b'-', b'.', b's', b'l', b'i', b'c', b'e']
}

/// `.slice`.
pub open spec fn dot_slice_spec() -> Seq<u8> {
    seq![b'.', b's', b'l', b'i', b'c', b'e']
}

/// No dash at the start or the end, and no two in a row.
pub open spec fn dashes_ok(p: Seq<u8>) -> bool {
    forall|j: int|
        0 <= j < p.len() ==> (#[trigger] p[j] == b'-' ==> j != 0 && j != p.len() - 1 && p[j + 1] != b'-')
}

/// `slice_name_is_valid()`: the root slice, or a plain `.slice` name whose
/// prefix has no leading, trailing or doubled `-`.
pub open spec fn slice_valid_spec(n: Seq<u8>) -> bool {
    &&& classify_spec(n) == Some(NameKind::Plain)
    &&& n == root_slice_spec() || (ends_with_spec(n, dot_slice_spec()) && dashes_ok(n.subrange(0, n.len() - 6)))
}

/// `slice_build_parent_slice()`: `None` for the root slice.
pub open spec fn slice_parent_spec(s: Seq<u8>) -> Result<Option<Seq<u8>>, NameError> {
    let dash = sd_verified::bytes::rindex(s, b'-');
    if !slice_valid_spec(s) {
        Err(NameError::InvalidName)
    } else if s == root_slice_spec() {
        Ok(None)
    } else if dash < 0 {
        Ok(Some(root_slice_spec()))
    } else {
        Ok(Some(s.subrange(0, dash) + dot_slice_spec()))
    }
}

/// `slice_build_subslice()`.
pub open spec fn subslice_spec(slice: Seq<u8>, name: Seq<u8>) -> Result<Seq<u8>, NameError> {
    if !slice_valid_spec(slice) {
        Err(NameError::InvalidName)
    } else if !prefix_valid_spec(name) {
        Err(NameError::InvalidPrefix)
    } else if slice == root_slice_spec() {
        Ok(name + dot_slice_spec())
    } else {
        Ok(slice.subrange(0, slice.len() - 6) + seq![b'-'] + name + dot_slice_spec())
    }
}

/// `unit_name_prefix_equal()`: both are valid and have the same prefix.
pub open spec fn prefix_equal_spec(a: Seq<u8>, b: Seq<u8>) -> bool {
    to_prefix_spec(a) matches Some(p) && to_prefix_spec(b) matches Some(q) && p == q
}

pub open spec fn rview(r: Result<Vec<u8>, NameError>) -> Result<Seq<u8>, NameError> {
    match r {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

pub open spec fn oview(o: Option<&[u8]>) -> Option<Seq<u8>> {
    match o {
        Some(s) => Some(s@),
        None => None,
    }
}

pub open spec fn mview(r: Result<(Vec<u8>, bool), NameError>) -> Result<(Seq<u8>, bool), NameError> {
    match r {
        Ok((v, c)) => Ok((v@, c)),
        Err(e) => Err(e),
    }
}

pub open spec fn pview(r: Result<Option<Vec<u8>>, NameError>) -> Result<Option<Seq<u8>>, NameError> {
    match r {
        Ok(Some(v)) => Ok(Some(v@)),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

// ---------------------------------------------------------------------------
// Theorems about the specification: the grammar.
// ---------------------------------------------------------------------------

/// What `rindex()` returns: the place of the last `c`.
pub proof fn lemma_rindex(s: Seq<u8>, c: u8)
    ensures
        -1 <= sd_verified::bytes::rindex(s, c) < s.len(),
        sd_verified::bytes::rindex(s, c) >= 0 ==> s[sd_verified::bytes::rindex(s, c)] == c,
        forall|j: int| sd_verified::bytes::rindex(s, c) < j < s.len() ==> #[trigger] s[j] != c,
    decreases s.len(),
{
    if s.len() > 0 && s.last() != c {
        lemma_rindex(s.drop_last(), c);
        assert forall|j: int| sd_verified::bytes::rindex(s, c) < j < s.len() implies #[trigger] s[j] != c by {
            if j < s.len() - 1 {
                assert(s.drop_last()[j] == s[j]);
            }
        }
    }
}

/// What `index()` returns: the place of the first `c`.
pub proof fn lemma_index(s: Seq<u8>, c: u8)
    ensures
        -1 <= sd_verified::bytes::index(s, c) < s.len(),
        sd_verified::bytes::index(s, c) >= 0 ==> s[sd_verified::bytes::index(s, c)] == c,
        forall|j: int|
            0 <= j < (if sd_verified::bytes::index(s, c) >= 0 {
                sd_verified::bytes::index(s, c)
            } else {
                s.len() as int
            }) ==> #[trigger] s[j] != c,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_index(s.drop_last(), c);
        let end = if sd_verified::bytes::index(s, c) >= 0 {
            sd_verified::bytes::index(s, c)
        } else {
            s.len() as int
        };
        assert forall|j: int| 0 <= j < end implies #[trigger] s[j] != c by {
            if j < s.len() - 1 {
                assert(s.drop_last()[j] == s[j]);
            }
        }
    }
}

/// A unit type has no dot in it.
proof fn lemma_type_no_dot(t: Seq<u8>)
    requires
        crate::resolve::type_spec(t) is Some,
    ensures
        forall|j: int| 0 <= j < t.len() ==> #[trigger] t[j] != b'.',
{
}

/// Every string the grammar makes is a valid name, with its parts where the
/// grammar puts them: `prefix "." type` is a plain name.
pub proof fn lemma_grammar_plain(prefix: Seq<u8>, ty: Seq<u8>)
    requires
        prefix_valid_spec(prefix),
        crate::resolve::type_spec(ty) is Some,
        prefix.len() + 1 + ty.len() < 256,
    ensures
        crate::resolve::parse_spec(prefix + seq![b'.'] + ty) == Some(
            Parts { at: None, dot: prefix.len() as usize, ty: crate::resolve::type_spec(ty)->0 },
        ),
        classify_spec(prefix + seq![b'.'] + ty) == Some(NameKind::Plain),
{
    let n = prefix + seq![b'.'] + ty;
    let dot = prefix.len() as int;
    lemma_type_no_dot(ty);
    lemma_rindex(n, b'.');
    assert(n[dot] == b'.');
    assert forall|j: int| dot < j < n.len() implies #[trigger] n[j] != b'.' by {
        assert(n[j] == ty[j - dot - 1]);
    }
    assert(sd_verified::bytes::rindex(n, b'.') == dot);
    assert(n.subrange(dot + 1, n.len() as int) =~= ty);
    assert(n.subrange(0, dot) =~= prefix);
    lemma_index(prefix, b'@');
    assert(sd_verified::bytes::index(prefix, b'@') < 0) by {
        if sd_verified::bytes::index(prefix, b'@') >= 0 {
            assert(in_charset_spec(Charset::Plain, prefix[sd_verified::bytes::index(prefix, b'@')]));
        }
    }
    assert forall|j: int| 0 <= j < prefix.len() implies crate::resolve::valid_char_spec(#[trigger] prefix[j]) by {
        assert(in_charset_spec(Charset::Plain, prefix[j]));
    }
}

/// `prefix "@" instance "." type` is an instance name, or a template name
/// when the instance is empty.
pub proof fn lemma_grammar_at(prefix: Seq<u8>, instance: Seq<u8>, ty: Seq<u8>)
    requires
        prefix_valid_spec(prefix),
        all_in_spec(Charset::WithAt, instance),
        crate::resolve::type_spec(ty) is Some,
        prefix.len() + 1 + instance.len() + 1 + ty.len() < 256,
    ensures
        crate::resolve::parse_spec(prefix + seq![b'@'] + instance + seq![b'.'] + ty) == Some(
            Parts {
                at: Some(prefix.len() as usize),
                dot: (prefix.len() + 1 + instance.len()) as usize,
                ty: crate::resolve::type_spec(ty)->0,
            },
        ),
        classify_spec(prefix + seq![b'@'] + instance + seq![b'.'] + ty) == Some(
            if instance.len() == 0 {
                NameKind::Template
            } else {
                NameKind::Instance
            },
        ),
{
    let n = prefix + seq![b'@'] + instance + seq![b'.'] + ty;
    let at = prefix.len() as int;
    let dot = prefix.len() as int + 1 + instance.len() as int;
    lemma_type_no_dot(ty);
    lemma_rindex(n, b'.');
    assert(n[dot] == b'.');
    assert forall|j: int| dot < j < n.len() implies #[trigger] n[j] != b'.' by {
        assert(n[j] == ty[j - dot - 1]);
    }
    assert(sd_verified::bytes::rindex(n, b'.') == dot);
    assert(n.subrange(dot + 1, n.len() as int) =~= ty);
    let head = n.subrange(0, dot);
    assert(head =~= prefix + seq![b'@'] + instance);
    lemma_index(head, b'@');
    assert(head[at] == b'@');
    assert forall|j: int| 0 <= j < at implies #[trigger] head[j] != b'@' by {
        assert(in_charset_spec(Charset::Plain, prefix[j]));
    }
    assert(sd_verified::bytes::index(head, b'@') == at);
    assert forall|j: int| 0 <= j < head.len() implies crate::resolve::valid_char_spec(#[trigger] head[j]) by {
        if j < at {
            assert(in_charset_spec(Charset::Plain, prefix[j]));
        } else if j > at {
            assert(in_charset_spec(Charset::WithAt, instance[j - at - 1]));
        }
    }
}

/// Every valid name is made by the grammar: it is its prefix, then for a
/// template or instance an `@` and its instance, then a dot and its type,
/// and the three parts are what the grammar says they are.
pub proof fn lemma_grammar_complete(n: Seq<u8>)
    requires
        crate::resolve::parse_spec(n) is Some,
    ensures
        ({
            let p = crate::resolve::parse_spec(n)->0;
            let prefix = to_prefix_spec(n)->0;
            let ty = n.subrange(p.dot + 1, n.len() as int);
            &&& n.len() < 256
            &&& prefix_valid_spec(prefix)
            &&& crate::resolve::type_spec(ty) == Some(p.ty)
            &&& match to_instance_spec(n)->0 {
                None => n == prefix + seq![b'.'] + ty && kind_spec(p) == NameKind::Plain,
                Some(i) => {
                    &&& n == prefix + seq![b'@'] + i + seq![b'.'] + ty
                    &&& all_in_spec(Charset::WithAt, i)
                    &&& kind_spec(p) == if i.len() == 0 {
                        NameKind::Template
                    } else {
                        NameKind::Instance
                    }
                },
            }
        }),
{
    let p = crate::resolve::parse_spec(n)->0;
    let dot = p.dot as int;
    let head = n.subrange(0, dot);
    let prefix = to_prefix_spec(n)->0;
    let ty = n.subrange(dot + 1, n.len() as int);
    lemma_rindex(n, b'.');
    lemma_index(head, b'@');
    assert forall|j: int| 0 <= j < prefix.len() implies in_charset_spec(Charset::Plain, #[trigger] prefix[j]) by {
        assert(crate::resolve::valid_char_spec(head[j]));
        assert(head[j] != b'@');
    }
    match p.at {
        None => {
            assert(n =~= prefix + seq![b'.'] + ty);
        },
        Some(a) => {
            let i = n.subrange(a + 1, dot);
            assert(head[a as int] == b'@');
            assert(n =~= prefix + seq![b'@'] + i + seq![b'.'] + ty);
            assert forall|j: int| 0 <= j < i.len() implies in_charset_spec(Charset::WithAt, #[trigger] i[j]) by {
                assert(crate::resolve::valid_char_spec(head[a + 1 + j]));
            }
        },
    }
}

/// Taking apart a name that `unit_name_build()` made gives back the parts
/// it was made of: the prefix, the instance if there was one, and the
/// suffix at its end.
pub proof fn lemma_build_parts(prefix: Seq<u8>, instance: Option<Seq<u8>>, suffix: Seq<u8>)
    requires
        build_spec(prefix, instance, suffix) is Ok,
    ensures
        ({
            let n = build_spec(prefix, instance, suffix)->Ok_0;
            &&& to_prefix_spec(n) == Some(prefix)
            &&& to_instance_spec(n) == Some(instance)
            &&& suffix_type_spec(suffix) == to_type_spec(n)
            &&& n.len() >= suffix.len()
            &&& n.subrange(n.len() - suffix.len(), n.len() as int) == suffix
        }),
{
    let n = build_spec(prefix, instance, suffix)->Ok_0;
    let ty = suffix.subrange(1, suffix.len() as int);
    assert(suffix =~= seq![b'.'] + ty);
    lemma_grammar_complete(n);
    match instance {
        Some(i) => {
            assert(n =~= prefix + seq![b'@'] + i + seq![b'.'] + ty);
            lemma_grammar_at(prefix, i, ty);
            let p = crate::resolve::parse_spec(n)->0;
            assert(n.subrange(0, prefix.len() as int) =~= prefix);
            assert(n.subrange(prefix.len() as int + 1, p.dot as int) =~= i);
        },
        None => {
            assert(n =~= prefix + seq![b'.'] + ty);
            lemma_grammar_plain(prefix, ty);
            assert(n.subrange(0, prefix.len() as int) =~= prefix);
        },
    }
    assert(n.subrange(n.len() - suffix.len(), n.len() as int) =~= suffix);
}

/// Putting an instance name's own instance back into it changes nothing.
pub proof fn lemma_replace_own_instance(n: Seq<u8>)
    requires
        classify_spec(n) == Some(NameKind::Instance),
    ensures
        to_instance_spec(n) matches Some(Some(i)) && replace_instance_spec(n, i, false) == Ok::<
            Seq<u8>,
            NameError,
        >(n),
{
    lemma_grammar_complete(n);
    let p = crate::resolve::parse_spec(n)->0;
    let a = p.at->0 as int;
    lemma_rindex(n, b'.');
    lemma_index(n.subrange(0, p.dot as int), b'@');
    let i = n.subrange(a + 1, p.dot as int);
    assert(i.len() > 0);
    assert(n.subrange(0, a + 1) + i + n.subrange(p.dot as int, n.len() as int) =~= n);
}

/// An instance name is its template with its instance put in.
pub proof fn lemma_template_instance(n: Seq<u8>)
    requires
        classify_spec(n) == Some(NameKind::Instance),
    ensures
        crate::resolve::template_spec(n) is Some,
        classify_spec(crate::resolve::template_spec(n)->0) == Some(NameKind::Template),
        to_instance_spec(n) matches Some(Some(i)) && replace_instance_spec(
            crate::resolve::template_spec(n)->0,
            i,
            false,
        ) == Ok::<Seq<u8>, NameError>(n),
{
    lemma_grammar_complete(n);
    let p = crate::resolve::parse_spec(n)->0;
    let a = p.at->0 as int;
    lemma_rindex(n, b'.');
    lemma_index(n.subrange(0, p.dot as int), b'@');
    let prefix = n.subrange(0, a);
    let i = n.subrange(a + 1, p.dot as int);
    let ty = n.subrange(p.dot + 1, n.len() as int);
    let t = crate::resolve::template_spec(n)->0;
    let none = Seq::<u8>::empty();
    assert(t =~= prefix + seq![b'@'] + none + seq![b'.'] + ty);
    lemma_grammar_at(prefix, none, ty);
    assert(t.subrange(0, a + 1) + i + t.subrange(a + 1, t.len() as int) =~= n);
}

/// Escaping maps every string but the empty one to a valid unit name
/// prefix: systemd.unit(5) says it maps arbitrary strings "into valid unit
/// names and their restricted character set". Only the length limit of the
/// whole name can still be in the way.
pub proof fn lemma_escape_is_prefix(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        prefix_valid_spec(escape::escape_spec(s, true)),
{
    let e = escape::escape_spec(s, true);
    escape::lemma_escape_charset(s, true);
    escape::lemma_escape_len(s, true);
    assert forall|j: int| 0 <= j < e.len() implies in_charset_spec(Charset::Plain, #[trigger] e[j]) by {
        assert(escape::allowed(e[j]));
    }
}

/// `unit_name_build()` with valid parts fails exactly when the name would
/// be 256 bytes or longer.
pub proof fn lemma_build(prefix: Seq<u8>, instance: Option<Seq<u8>>, suffix: Seq<u8>)
    requires
        suffix_valid_spec(suffix),
        prefix_valid_spec(prefix),
        instance matches Some(i) ==> instance_valid_spec(i),
    ensures
        build_spec(prefix, instance, suffix) is Ok <==> prefix.len() + (match instance {
            Some(i) => 1 + i.len(),
            None => 0,
        }) + suffix.len() < 256,
{
    let ty = suffix.subrange(1, suffix.len() as int);
    assert(suffix =~= seq![b'.'] + ty);
    match instance {
        Some(i) => {
            let s = prefix + seq![b'@'] + i + suffix;
            assert(s =~= prefix + seq![b'@'] + i + seq![b'.'] + ty);
            if s.len() < 256 {
                lemma_grammar_at(prefix, i, ty);
            }
        },
        None => {
            let s = prefix + suffix;
            assert(s =~= prefix + seq![b'.'] + ty);
            if s.len() < 256 {
                lemma_grammar_plain(prefix, ty);
            }
        },
    }
}

/// Mangling a valid unit name returns it unchanged: the decision
/// `unit_name_mangle_with_suffix()` reaches for a name that already parses
/// is to keep it, refusing it only in strict mode when it does not end in
/// the suffix. So for a valid name and a valid suffix (and, in strict mode,
/// a matching suffix), `mangle_head_spec` is `Ok((name, false))` — the name
/// with no change and nothing mangled.
pub proof fn lemma_mangle_valid(name: Seq<u8>, glob: bool, strict: bool, suffix: Seq<u8>)
    requires
        crate::resolve::parse_spec(name) is Some,
        suffix_valid_spec(suffix),
        strict ==> ends_with_spec(name, suffix),
    ensures
        mangle_head_spec(name, glob, strict, suffix) == Some::<Result<(Seq<u8>, bool), NameError>>(
            Ok((name, false)),
        ),
{
    // `parse_spec` is `None` on the empty string, so `name` is not empty.
    assert(name.len() > 0);
}

/// The hex digit of a nibble (a value below 16) is a lowercase hex byte.
proof fn lemma_hexchar_lower(x: u8)
    requires
        x < 16,
    ensures
        lower_hex_spec(sd_verified::hex::hexchar_spec(x)),
{
}

/// Every byte `hex_le_spec` writes is a lowercase hex digit, and it is
/// `2 * k` bytes long.
proof fn lemma_hex_le(h: u64, k: nat)
    ensures
        hex_le_spec(h, k).len() == 2 * k,
        forall|j: int|
            0 <= j < hex_le_spec(h, k).len() ==> lower_hex_spec(#[trigger] hex_le_spec(h, k)[j]),
    decreases k,
{
    if k == 0 {
    } else {
        let b = (h & 0xff) as u8;
        assert(b >> 4 < 16) by (bit_vector);
        assert(b & 15 < 16) by (bit_vector);
        lemma_hexchar_lower(b >> 4);
        lemma_hexchar_lower(b & 15);
        lemma_hex_le(h >> 8, (k - 1) as nat);
        let head = seq![sd_verified::hex::hexchar_spec(b >> 4), sd_verified::hex::hexchar_spec(b & 15)];
        let tail = hex_le_spec(h >> 8, (k - 1) as nat);
        assert(hex_le_spec(h, k) == head + tail);
        assert forall|j: int|
            0 <= j < hex_le_spec(h, k).len() implies lower_hex_spec(#[trigger] (head + tail)[j]) by {
            if j >= 2 {
                assert((head + tail)[j] == tail[j - 2]);
            }
        }
    }
}

/// A name that is too long comes back from hashing as a hashed name: the
/// result of `unit_name_hash_long()` ends in `_`, sixteen lowercase hex
/// digits and the type, which is exactly what `unit_name_is_hashed()`
/// looks for. So `is_hashed_spec` accepts whatever `hash_long_spec`
/// returns.
pub proof fn lemma_hash_long_is_hashed(n: Seq<u8>, h: u64)
    requires
        hash_long_spec(n, h) is Ok,
    ensures
        is_hashed_spec(hash_long_spec(n, h)->Ok_0),
{
    let dot = sd_verified::bytes::rindex(n, b'.');
    lemma_rindex(n, b'.');
    // From the `Ok` branch of `hash_long_spec`.
    assert(n.len() >= 256 && dot >= 0);
    let typ = n.subrange(dot + 1, n.len() as int);
    assert(crate::resolve::type_spec(typ) is Some);
    lemma_type_len(typ);
    lemma_type_no_dot(typ);
    let tl = n.len() - dot - 1;      // the type length, 4..=9
    let len = 255 - tl - 16 - 2;     // 228..=233
    let under = seq![b'_'];
    let hex = hex_le_spec(h, 8);
    let tail = n.subrange(dot, n.len() as int);
    lemma_hex_le(h, 8);
    assert(hex.len() == 16);
    let a = n.subrange(0, len);
    assert(a.len() == len);
    assert(tail.len() == tl + 1);
    let v = a + under + hex + tail;
    // `checked_spec` returned `Ok`, so `v` is the result and parses as plain.
    assert(hash_long_spec(n, h)->Ok_0 == v);
    assert(classify_spec(v) == Some(NameKind::Plain));
    assert(v.len() == 255);

    // The byte that `cg_unescape`'s `_` marker sits at.
    assert(v[len] == b'_') by {
        assert(v[len] == (under + hex + tail)[0]);
    }
    // The sixteen hex bytes come straight out of `hex_le_spec`.
    assert forall|j: int| len + 1 <= j < len + 17 implies lower_hex_spec(#[trigger] v[j]) by {
        assert(v[j] == (hex + tail)[j - len - 1]);
        assert((hex + tail)[j - len - 1] == hex[j - len - 1]);
    }
    // The dot of the type is at `len + 17`, and nothing after it is a dot.
    assert(v[len + 17] == tail[0]);
    assert(tail[0] == n[dot]);
    assert(n[dot] == b'.');
    assert forall|j: int| len + 17 < j < v.len() implies #[trigger] v[j] != b'.' by {
        assert(v[j] == tail[j - len - 17]);
        assert(tail[j - len - 17] == typ[j - len - 18]);
    }
    // Hence the last dot of `v` is exactly at `len + 17`.
    lemma_rindex(v, b'.');
    assert(sd_verified::bytes::rindex(v, b'.') == len + 17) by {
        let r = sd_verified::bytes::rindex(v, b'.');
        assert(v[len + 17] == b'.');
    }
    // `parse_spec(v).dot` is that last dot, and the kind is plain.
    let p = crate::resolve::parse_spec(v)->Some_0;
    assert(p.dot == len + 17);
    assert(p.at is None);
}

// ---------------------------------------------------------------------------
// The code.
// ---------------------------------------------------------------------------

fn in_charset(set: Charset, c: u8) -> (r: bool)
    ensures
        r == in_charset_spec(set, c),
{
    let plain = (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9')
        || c == b':' || c == b'-' || c == b'_' || c == b'.' || c == b'\\';
    match set {
        Charset::Plain => plain,
        Charset::WithAt => plain || c == b'@',
        Charset::Glob => plain || c == b'@' || c == b'[' || c == b']' || c == b'!' || c == b'*'
            || c == b'?',
    }
}

/// `in_charset()`.
// port: src/basic/string-util.h in_charset tested=name_differential
fn all_in(set: Charset, s: &[u8]) -> (r: bool)
    ensures
        r == all_in_spec(set, s@),
{
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> in_charset_spec(set, #[trigger] s[j]),
        decreases s.len() - i,
    {
        if !in_charset(set, s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `string_is_glob()`.
// port: src/basic/glob-util.c string_is_glob tested=name_differential
fn is_glob(s: &[u8]) -> (r: bool)
    ensures
        r == is_glob_spec(s@),
{
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> !glob_char_spec(#[trigger] s[j]),
        decreases s.len() - i,
    {
        if s[i] == b'*' || s[i] == b'?' || s[i] == b'[' {
            assert(glob_char_spec(s@[i as int]));
            return true;
        }
        i += 1;
    }
    false
}

fn ends_with(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == ends_with_spec(a@, b@),
{
    a.len() >= b.len() && tail_eq(a, a.len() - b.len(), b)
}

pub fn kind_of(p: &Parts) -> (k: NameKind)
    ensures
        k == kind_spec(*p),
{
    match p.at {
        None => NameKind::Plain,
        Some(_) => if p.is_template() {
            NameKind::Template
        } else {
            NameKind::Instance
        },
    }
}

/// `unit_name_classify()`.
// port: src/basic/unit-name.h unit_name_classify tested=name_differential
pub fn classify(n: &[u8]) -> (r: Option<NameKind>)
    ensures
        r == classify_spec(n@),
{
    match parse(n) {
        Some(p) => Some(kind_of(&p)),
        None => None,
    }
}

/// `unit_name_is_valid()`.
// port: src/basic/unit-name.c unit_name_is_valid tested=name_differential
pub fn is_valid_bytes(n: &[u8], flags: NameFlags) -> (r: bool)
    ensures
        r == valid_spec(n@, flags),
{
    match classify(n) {
        Some(k) => flags.accepts_kind(k),
        None => false,
    }
}

fn same_kind(a: NameKind, b: NameKind) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (NameKind::Plain, NameKind::Plain) => true,
        (NameKind::Template, NameKind::Template) => true,
        (NameKind::Instance, NameKind::Instance) => true,
        _ => false,
    }
}

/// Whether `n` is a valid name of kind `k`.
fn is_kind(n: &[u8], k: NameKind) -> (r: bool)
    ensures
        r == (classify_spec(n@) == Some(k)),
{
    match classify(n) {
        Some(j) => same_kind(j, k),
        None => false,
    }
}

fn checked(s: Vec<u8>, k: NameKind) -> (r: Result<Vec<u8>, NameError>)
    ensures
        rview(r) == checked_spec(s@, k),
{
    if is_kind(s.as_slice(), k) {
        Ok(s)
    } else {
        Err(NameError::InvalidName)
    }
}

/// `unit_prefix_is_valid()`.
// port: src/basic/unit-name.c unit_prefix_is_valid
pub fn prefix_is_valid_bytes(p: &[u8]) -> (r: bool)
    ensures
        r == prefix_valid_spec(p@),
{
    p.len() > 0 && all_in(Charset::Plain, p)
}

/// `unit_instance_is_valid()`. The length is not checked, since it depends
/// on the rest of the name.
// port: src/basic/unit-name.c unit_instance_is_valid
pub fn instance_is_valid_bytes(i: &[u8]) -> (r: bool)
    ensures
        r == instance_valid_spec(i@),
{
    i.len() > 0 && all_in(Charset::WithAt, i)
}

/// The unit type of a suffix such as `.service`.
pub fn suffix_type(s: &[u8]) -> (r: Option<Ty>)
    ensures
        r == suffix_type_spec(s@),
{
    if s.len() > 0 && s[0] == b'.' {
        type_of(s, 1)
    } else {
        None
    }
}

/// `unit_suffix_is_valid()`.
// port: src/basic/unit-name.c unit_suffix_is_valid
pub fn suffix_is_valid_bytes(s: &[u8]) -> (r: bool)
    ensures
        r == suffix_valid_spec(s@),
{
    suffix_type(s).is_some()
}

/// `unit_name_to_prefix()`: where the prefix of `n` ends.
// port: src/basic/unit-name.c unit_name_to_prefix
pub fn prefix_end(n: &[u8]) -> (r: Option<usize>)
    ensures
        match r {
            Some(e) => e <= n.len() && to_prefix_spec(n@) == Some(n@.subrange(0, e as int)),
            None => to_prefix_spec(n@) is None,
        },
{
    match parse(n) {
        Some(p) => Some(p.prefix_len()),
        None => None,
    }
}

/// `unit_name_to_instance()`: the kind of `n` and where its instance is.
// port: src/basic/unit-name.c unit_name_to_instance tested=name_differential
pub fn instance_range(n: &[u8]) -> (r: Option<(NameKind, Option<(usize, usize)>)>)
    ensures
        match r {
            Some((k, range)) => {
                &&& classify_spec(n@) == Some(k)
                &&& match range {
                    Some((a, b)) => a <= b <= n.len() && to_instance_spec(n@) == Some(
                        Some(n@.subrange(a as int, b as int)),
                    ),
                    None => to_instance_spec(n@) == Some(None::<Seq<u8>>),
                }
            },
            None => to_instance_spec(n@) is None && classify_spec(n@) is None,
        },
{
    match parse(n) {
        Some(p) => {
            let k = kind_of(&p);
            match p.at {
                Some(a) => Some((k, Some((a + 1, p.dot)))),
                None => Some((k, None)),
            }
        },
        None => None,
    }
}

/// `unit_name_to_prefix_and_instance()`: where the type of `n` starts.
// port: src/basic/unit-name.c unit_name_to_prefix_and_instance
pub fn prefix_and_instance_end(n: &[u8]) -> (r: Option<usize>)
    ensures
        match r {
            Some(e) => e <= n.len() && to_prefix_and_instance_spec(n@) == Some(n@.subrange(0, e as int)),
            None => to_prefix_and_instance_spec(n@) is None,
        },
{
    match parse(n) {
        Some(p) => Some(p.dot),
        None => None,
    }
}

/// `unit_name_to_type()`.
// port: src/basic/unit-name.c unit_name_to_type
pub fn type_of_name(n: &[u8]) -> (r: Option<Ty>)
    ensures
        r == to_type_spec(n@),
{
    match parse(n) {
        Some(p) => Some(p.ty),
        None => None,
    }
}

/// `unit_name_change_suffix()`: replace the type. Fails if the result
/// would be too long.
// port: src/basic/unit-name.c unit_name_change_suffix
pub fn change_suffix_bytes(n: &[u8], suffix: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        rview(r) == change_suffix_spec(n@, suffix@),
{
    let p = match parse(n) {
        Some(p) => p,
        None => return Err(NameError::InvalidName),
    };
    if !suffix_is_valid_bytes(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    let mut out = Vec::new();
    append(&mut out, slice_subrange(n, 0, p.dot));
    append(&mut out, suffix);
    assert(out@ =~= n@.subrange(0, p.dot as int) + suffix@);
    if classify(out.as_slice()).is_some() {
        Ok(out)
    } else {
        Err(NameError::InvalidName)
    }
}

/// `unit_name_build()`: `prefix[@instance]suffix`, where `suffix` starts
/// with a dot.
// port: src/basic/unit-name.c unit_name_build
pub fn build_bytes(prefix: &[u8], instance: Option<&[u8]>, suffix: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        rview(r) == build_spec(prefix@, oview(instance), suffix@),
{
    if !suffix_is_valid_bytes(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    if !prefix_is_valid_bytes(prefix) {
        return Err(NameError::InvalidPrefix);
    }
    let mut out = Vec::new();
    append(&mut out, prefix);
    match instance {
        Some(i) => {
            if !instance_is_valid_bytes(i) {
                return Err(NameError::InvalidInstance);
            }
            out.push(b'@');
            append(&mut out, i);
            append(&mut out, suffix);
            assert(out@ =~= prefix@ + seq![b'@'] + i@ + suffix@);
            checked(out, NameKind::Instance)
        },
        None => {
            append(&mut out, suffix);
            assert(out@ =~= prefix@ + suffix@);
            checked(out, NameKind::Plain)
        },
    }
}

/// `unit_name_replace_instance_full()`: put `instance` into a template or
/// instance name. With `accept_glob`, the instance may be a glob, and the
/// result is not checked.
// port: src/basic/unit-name.c unit_name_replace_instance_full tested=name_differential
pub fn replace_instance_bytes(original: &[u8], instance: &[u8], accept_glob: bool) -> (r: Result<
    Vec<u8>,
    NameError,
>)
    ensures
        rview(r) == replace_instance_spec(original@, instance@, accept_glob),
{
    let p = match parse(original) {
        Some(p) => p,
        None => return Err(NameError::InvalidName),
    };
    let a = match p.at {
        Some(a) => a,
        None => return Err(NameError::InvalidName),
    };
    if !instance_is_valid_bytes(instance) && !(accept_glob && all_in(Charset::Glob, instance)) {
        return Err(NameError::InvalidInstance);
    }
    let mut out = Vec::new();
    append(&mut out, slice_subrange(original, 0, a + 1));
    append(&mut out, instance);
    append(&mut out, slice_subrange(original, p.dot, original.len()));
    assert(out@ =~= original@.subrange(0, a + 1) + instance@ + original@.subrange(
        p.dot as int,
        original.len() as int,
    ));
    if accept_glob {
        Ok(out)
    } else {
        checked(out, NameKind::Instance)
    }
}

/// `unit_name_template()`: the name without its instance. Fails for a plain
/// name.
// port: src/basic/unit-name.c unit_name_template tested=name_differential
pub fn template_bytes(n: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        match r {
            Ok(v) => crate::resolve::template_spec(n@) == Some(v@),
            Err(e) => crate::resolve::template_spec(n@) is None && e is InvalidName,
        },
{
    match name_template(n) {
        Some(v) => Ok(v),
        None => Err(NameError::InvalidName),
    }
}

fn lower_hex(c: u8) -> (r: bool)
    ensures
        r == lower_hex_spec(c),
{
    (b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f')
}

/// `unit_name_is_hashed()`.
// port: src/basic/unit-name.c unit_name_is_hashed
pub fn is_hashed_bytes(n: &[u8]) -> (r: bool)
    ensures
        r == is_hashed_spec(n@),
{
    let p = match parse(n) {
        Some(p) => p,
        None => return false,
    };
    if p.at.is_some() || p.dot < 17 {
        return false;
    }
    let start = p.dot - 16;
    if n[start - 1] != b'_' {
        return false;
    }
    let mut i = start;
    while i < p.dot
        invariant
            start <= i <= p.dot < n.len(),
            start == p.dot - 16,
            crate::resolve::parse_spec(n@) == Some(p),
            forall|j: int| start <= j < i ==> lower_hex_spec(#[trigger] n[j]),
        decreases p.dot - i,
    {
        if !lower_hex(n[i]) {
            assert(!lower_hex_spec(n@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

proof fn lemma_byte_nibbles(b: u8)
    ensures
        b >> 4 < 16,
        b & 15 < 16,
{
    assert(b >> 4 < 16) by (bit_vector);
    assert(b & 15 < 16) by (bit_vector);
}

/// `hexmem()` of the eight bytes of `h`, lowest first.
fn push_hex_le(out: &mut Vec<u8>, h: u64)
    ensures
        final(out)@ == old(out)@ + hex_le_spec(h, 8),
{
    let mut k: usize = 0;
    let mut x = h;
    assert(out@ + hex_le_spec(x, 8) == old(out)@ + hex_le_spec(h, 8));
    while k < 8
        invariant
            k <= 8,
            out@ + hex_le_spec(x, (8 - k) as nat) == old(out)@ + hex_le_spec(h, 8),
        decreases 8 - k,
    {
        let b = (x & 0xff) as u8;
        proof {
            lemma_byte_nibbles(b);
        }
        let ghost before = out@;
        let ghost rest = hex_le_spec(x >> 8, (8 - k - 1) as nat);
        out.push(hexchar(b >> 4));
        out.push(hexchar(b & 15));
        assert(out@ + rest =~= before + (seq![sd_verified::hex::hexchar_spec(b >> 4), sd_verified::hex::hexchar_spec(b & 15)] + rest));
        x = x >> 8;
        k += 1;
    }
    assert(out@ + Seq::<u8>::empty() =~= out@);
}

/// A unit type is four to nine bytes long.
proof fn lemma_type_len(s: Seq<u8>)
    requires
        crate::resolve::type_spec(s) is Some,
    ensures
        4 <= s.len() <= 9,
{
}

/// `unit_name_hash_long()`, given the hash `h` of the name: cut the name
/// and append `_`, the hash and the type, to get the longest name that
/// fits.
pub fn hash_long_with(n: &[u8], h: u64) -> (r: Result<Vec<u8>, NameError>)
    ensures
        rview(r) == hash_long_spec(n@, h),
{
    if n.len() < UNIT_NAME_MAX {
        return Err(NameError::HashNotNeeded);
    }
    assert(n@.subrange(0, n.len() as int) =~= n@);
    let dot = match find_last(n, n.len(), b'.') {
        Some(d) => d,
        None => return Err(NameError::InvalidName),
    };
    if type_of(n, dot + 1).is_none() {
        return Err(NameError::InvalidName);
    }
    proof {
        lemma_type_len(n@.subrange(dot + 1, n.len() as int));
    }
    let len = UNIT_NAME_MAX - 1 - (n.len() - dot - 1) - 16 - 2;
    let mut out = Vec::new();
    append(&mut out, slice_subrange(n, 0, len));
    out.push(b'_');
    push_hex_le(&mut out, h);
    append(&mut out, slice_subrange(n, dot, n.len()));
    assert(out@ =~= n@.subrange(0, len as int) + seq![b'_'] + hex_le_spec(h, 8) + n@.subrange(
        dot as int,
        n.len() as int,
    ));
    // Upstream asserts that the result is valid; refuse instead.
    checked(out, NameKind::Plain)
}

/// `unit_name_hash_long()`: shorten a name of `UNIT_NAME_MAX` bytes or more
/// to the longest name that fits, by cutting it and appending `_`, a hash
/// of the whole name, and the type.
// port: src/basic/unit-name.c unit_name_hash_long tested=name_differential
pub fn hash_long_bytes(n: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        r matches Ok(v) ==> classify_spec(v@) == Some(NameKind::Plain),
        n.len() < 256 ==> r is Err,
{
    // LONG_UNIT_NAME_HASH_KEY
    let key: [u8; 16] = [
        0xec, 0xf2, 0x37, 0xfb, 0x58, 0x32, 0x4a, 0x32, 0x84, 0x9f, 0x06, 0x9b, 0x0d, 0x21, 0xeb, 0x9a,
    ];
    hash_long_with(n, siphash24_string(n, &key))
}

/// `unit_name_from_path()`: escape a path and append `suffix`, hashing the
/// name if it gets too long. `/dev/sda` and `.device` give
/// `dev-sda.device`.
// port: src/basic/unit-name.c unit_name_from_path tested=name_differential
pub fn from_path_bytes(path: &[u8], suffix: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        r matches Ok(v) ==> classify_spec(v@) == Some(NameKind::Plain) && suffix_valid_spec(suffix@),
{
    if !suffix_is_valid_bytes(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    let mut s = match escape::path_escape(path) {
        Ok(s) => s,
        Err(e) => return Err(from_escape(e)),
    };
    append(&mut s, suffix);
    if s.len() >= UNIT_NAME_MAX {
        s = match hash_long_bytes(s.as_slice()) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
    }
    // Refuse if this for some other reason didn't result in a valid name
    checked(s, NameKind::Plain)
}

/// `unit_name_from_path_instance()`: `prefix@escaped-path.suffix`. No
/// hashing here: a name that gets too long is refused.
// port: src/basic/unit-name.c unit_name_from_path_instance
pub fn from_path_instance_bytes(prefix: &[u8], path: &[u8], suffix: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        r matches Ok(v) ==> classify_spec(v@) == Some(NameKind::Instance) && prefix_valid_spec(prefix@)
            && suffix_valid_spec(suffix@),
{
    if !prefix_is_valid_bytes(prefix) {
        return Err(NameError::InvalidPrefix);
    }
    if !suffix_is_valid_bytes(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    let p = match escape::path_escape(path) {
        Ok(p) => p,
        Err(e) => return Err(from_escape(e)),
    };
    let mut s = Vec::new();
    append(&mut s, prefix);
    s.push(b'@');
    append(&mut s, p.as_slice());
    append(&mut s, suffix);
    if s.len() >= UNIT_NAME_MAX {
        return Err(NameError::NameTooLong);
    }
    checked(s, NameKind::Instance)
}

/// `unit_name_to_path()`: the path a name stands for. Hashed names cannot
/// be turned back.
// port: src/basic/unit-name.c unit_name_to_path
pub fn to_path_bytes(n: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        match r {
            Ok(q) => to_prefix_spec(n@) matches Some(p) && !is_hashed_spec(n@) && escape::path_unescape_spec(p)
                == Some(q@),
            Err(e) => {
                &&& crate::resolve::parse_spec(n@) is None <==> e is InvalidName
                &&& crate::resolve::parse_spec(n@) is Some && is_hashed_spec(n@) <==> e is NameTooLong
            },
        },
{
    let end = match prefix_end(n) {
        Some(e) => e,
        None => return Err(NameError::InvalidName),
    };
    if is_hashed_bytes(n) {
        return Err(NameError::NameTooLong);
    }
    match escape::path_unescape(slice_subrange(n, 0, end)) {
        Ok(q) => Ok(q),
        Err(e) => Err(from_escape(e)),
    }
}

/// `do_escape_mangle()`: escape only what can't be in a name (or glob).
/// Unlike `escape()`, `-`, `\`, `@` and a leading `.` are kept.
// port: src/basic/unit-name.c do_escape_mangle tested=name_differential
pub fn escape_mangle(f: &[u8], allow_globs: bool) -> (out: Vec<u8>)
    ensures
        out@ == escape_mangle_spec(f@, allow_globs),
{
    let set = if allow_globs {
        Charset::Glob
    } else {
        Charset::WithAt
    };
    let mut out = Vec::new();
    let mut i = 0;
    assert(f@.skip(0) =~= f@);
    while i < f.len()
        invariant
            i <= f.len(),
            set == (if allow_globs {
                Charset::Glob
            } else {
                Charset::WithAt
            }),
            out@ + escape_mangle_spec(f@.skip(i as int), allow_globs) == escape_mangle_spec(f@, allow_globs),
        decreases f.len() - i,
    {
        let c = f[i];
        proof {
            let s = f@.skip(i as int);
            let b = mangle_byte(c, allow_globs);
            let rest = escape_mangle_spec(f@.skip(i + 1), allow_globs);
            lemma_byte_nibbles(c);
            assert(s[0] == c);
            assert(s.skip(1) =~= f@.skip(i + 1));
            assert((out@ + b) + rest =~= out@ + (b + rest));
        }
        let ghost before = out@;
        if c == b'/' {
            out.push(b'-');
        } else if in_charset(set, c) {
            out.push(c);
        } else {
            out.push(b'\\');
            out.push(b'x');
            out.push(hexchar(c >> 4));
            out.push(hexchar(c & 15));
        }
        assert(out@ =~= before + mangle_byte(c, allow_globs));
        i += 1;
    }
    assert(out@ + Seq::<u8>::empty() =~= out@);
    out
}

/// The `.device` or `.mount` name of an absolute path, for
/// `unit_name_mangle_with_suffix()`. `None` when the path gives no name.
fn mangle_path(name: &[u8], strict: bool, suffix: &[u8]) -> (r: Option<Result<Vec<u8>, NameError>>)
    ensures
        match r {
            Some(Ok(v)) => classify_spec(v@) == Some(NameKind::Plain),
            Some(Err(e)) => e is TypeMismatch,
            None => true,
        },
{
    let n = path::simplify(name);
    if path::is_device_path(n.as_slice()) {
        let device: [u8; 7] = [b'.', b'd', b'e', b'v', b'i', b'c', b'e'];
        // Upstream goes on to `.mount` on -EINVAL, which is the only error
        // unit_name_from_path() can return besides -ENOMEM.
        match from_path_bytes(n.as_slice(), &device) {
            Ok(u) => {
                if strict && !bytes_eq(suffix, &device) {
                    return Some(Err(NameError::TypeMismatch));
                }
                return Some(Ok(u));
            },
            Err(_) => {},
        }
    }
    let mount: [u8; 6] = [b'.', b'm', b'o', b'u', b'n', b't'];
    match from_path_bytes(n.as_slice(), &mount) {
        Ok(u) => {
            if strict && !bytes_eq(suffix, &mount) {
                return Some(Err(NameError::TypeMismatch));
            }
            Some(Ok(u))
        },
        Err(_) => None,
    }
}

/// `unit_name_mangle_with_suffix()`: turn a command line argument into a
/// unit name. A valid name is kept. An absolute path becomes a `.device`
/// name if it is below `/dev/` or `/sys/`, a `.mount` name otherwise.
/// Anything else gets its invalid characters escaped and `suffix`
/// appended if it has no valid type. The flag in the result says that the
/// input was changed.
// port: src/basic/unit-name.c unit_name_mangle_with_suffix tested=name_differential
pub fn mangle_bytes(name: &[u8], glob: bool, strict: bool, suffix: &[u8]) -> (r: Result<(Vec<u8>, bool), NameError>)
    ensures
        match mangle_head_spec(name@, glob, strict, suffix@) {
            Some(x) => mview(r) == x,
            None => {
                ||| mview(r) == mangle_rest_spec(name@, glob, suffix@)
                ||| {
                    &&& name@[0] == b'/'
                    &&& match r {
                        Ok((v, changed)) => changed && classify_spec(v@) == Some(NameKind::Plain),
                        Err(e) => e is TypeMismatch,
                    }
                }
            },
        },
        !glob ==> (r matches Ok((v, _)) ==> classify_spec(v@) is Some),
{
    if name.len() == 0 {
        return Err(NameError::InvalidName);
    }
    if !suffix_is_valid_bytes(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    // Already a fully valid unit name? If so, no mangling is necessary...
    if classify(name).is_some() {
        if strict && !ends_with(name, suffix) {
            return Err(NameError::TypeMismatch);
        }
        return Ok((to_vec(name), false));
    }
    // Already a fully valid globbing expression? If so, no mangling is
    // necessary either...
    if glob && is_glob(name) && all_in(Charset::Glob, name) {
        return Ok((to_vec(name), false));
    }
    if name[0] == b'/' {
        match mangle_path(name, strict, suffix) {
            Some(Ok(u)) => return Ok((u, true)),
            Some(Err(e)) => return Err(e),
            None => {},
        }
    }
    // Note that this escapes the input as given, not the simplified path.
    let mut s = escape_mangle(name, glob);
    // Append a suffix if it doesn't have any, but only if this is not a
    // glob, so that "foo.*" is allowed as a valid glob.
    if (!glob || !is_glob(s.as_slice())) && classify(s.as_slice()).is_none() {
        append(&mut s, suffix);
    }
    // Make sure mangling didn't grow this too large (but not if globbing is
    // allowed, since globs generally do not qualify as valid unit names)
    if !glob && classify(s.as_slice()).is_none() {
        return Err(NameError::InvalidName);
    }
    Ok((s, true))
}

/// `slice_name_is_valid()`.
// port: src/basic/unit-name.c slice_name_is_valid
pub fn slice_name_is_valid_bytes(n: &[u8]) -> (r: bool)
    ensures
        r == slice_valid_spec(n@),
{
    if !is_kind(n, NameKind::Plain) {
        return false;
    }
    let root: [u8; 7] = [b'-', b'.', b's', b'l', b'i', b'c', b'e'];
    assert(root@ =~= root_slice_spec());
    if bytes_eq(n, &root) {
        return true;
    }
    let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
    assert(dot_slice@ =~= dot_slice_spec());
    if !ends_with(n, &dot_slice) {
        return false;
    }
    let e = n.len() - 6;
    let ghost p = n@.subrange(0, e as int);
    let mut dash = false;
    let mut i = 0;
    while i < e
        invariant
            i <= e,
            e + 6 == n.len(),
            p == n@.subrange(0, e as int),
            n@ != root_slice_spec(),
            ends_with_spec(n@, dot_slice_spec()),
            classify_spec(n@) == Some(NameKind::Plain),
            dash == (i > 0 && n[i - 1] == b'-'),
            forall|j: int|
                0 <= j < i ==> (#[trigger] p[j] == b'-' ==> j != 0 && (j + 1 < i ==> p[j + 1] != b'-')),
        decreases e - i,
    {
        if n[i] == b'-' {
            // Don't allow initial dash
            if i == 0 {
                assert(p[0] == b'-');
                return false;
            }
            // Don't allow multiple dashes
            if dash {
                assert(p[i - 1] == b'-' && p[(i - 1) + 1] == b'-');
                return false;
            }
            dash = true;
        } else {
            dash = false;
        }
        i += 1;
    }
    // Don't allow trailing dash
    if dash {
        assert(p[e - 1] == b'-');
        return false;
    }
    true
}

/// `slice_build_parent_slice()`: `None` for the root slice.
// port: src/basic/unit-name.c slice_build_parent_slice
pub fn slice_build_parent_bytes(slice: &[u8]) -> (r: Result<Option<Vec<u8>>, NameError>)
    ensures
        pview(r) == slice_parent_spec(slice@),
{
    if !slice_name_is_valid_bytes(slice) {
        return Err(NameError::InvalidName);
    }
    let root: [u8; 7] = [b'-', b'.', b's', b'l', b'i', b'c', b'e'];
    assert(root@ =~= root_slice_spec());
    if bytes_eq(slice, &root) {
        return Ok(None);
    }
    assert(slice@.subrange(0, slice.len() as int) =~= slice@);
    match find_last(slice, slice.len(), b'-') {
        Some(dash) => {
            let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
            assert(dot_slice@ =~= dot_slice_spec());
            let mut out = Vec::new();
            append(&mut out, slice_subrange(slice, 0, dash));
            append(&mut out, &dot_slice);
            assert(out@ =~= slice@.subrange(0, dash as int) + dot_slice_spec());
            Ok(Some(out))
        },
        None => Ok(Some(to_vec(&root))),
    }
}

/// `slice_build_subslice()`. Like upstream, the result's length is not
/// checked.
// port: src/basic/unit-name.c slice_build_subslice
pub fn slice_build_subslice_bytes(slice: &[u8], name: &[u8]) -> (r: Result<Vec<u8>, NameError>)
    ensures
        rview(r) == subslice_spec(slice@, name@),
{
    if !slice_name_is_valid_bytes(slice) {
        return Err(NameError::InvalidName);
    }
    if !prefix_is_valid_bytes(name) {
        return Err(NameError::InvalidPrefix);
    }
    let root: [u8; 7] = [b'-', b'.', b's', b'l', b'i', b'c', b'e'];
    assert(root@ =~= root_slice_spec());
    let dot_slice: [u8; 6] = [b'.', b's', b'l', b'i', b'c', b'e'];
    assert(dot_slice@ =~= dot_slice_spec());
    let mut out = Vec::new();
    if bytes_eq(slice, &root) {
        append(&mut out, name);
        append(&mut out, &dot_slice);
        assert(out@ =~= name@ + dot_slice_spec());
        return Ok(out);
    }
    append(&mut out, slice_subrange(slice, 0, slice.len() - 6));
    out.push(b'-');
    append(&mut out, name);
    append(&mut out, &dot_slice);
    assert(out@ =~= slice@.subrange(0, slice.len() - 6) + seq![b'-'] + name@ + dot_slice_spec());
    Ok(out)
}

/// `unit_name_prefix_equal()`.
// port: src/basic/unit-name.c unit_name_prefix_equal
pub fn prefix_equal_bytes(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == prefix_equal_spec(a@, b@),
{
    match (prefix_end(a), prefix_end(b)) {
        (Some(p), Some(q)) => bytes_eq(slice_subrange(a, 0, p), slice_subrange(b, 0, q)),
        _ => false,
    }
}

} // verus!

// ---------------------------------------------------------------------------
// The `&str` and `String` layer over the verified code above. Not verified:
// it only converts between strings and bytes and cuts strings where the
// verified functions say.
// ---------------------------------------------------------------------------

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            NameError::BadEscape => "invalid \\x escape sequence",
            NameError::PathNotNormalized => "path is not normalized",
            NameError::Empty => "empty string",
            NameError::SlashAtEdge => "unescaped path starts or ends with a slash",
            NameError::InvalidName => "invalid unit name",
            NameError::InvalidPrefix => "invalid unit name prefix",
            NameError::InvalidInstance => "invalid unit name instance",
            NameError::InvalidSuffix => "invalid unit name suffix",
            NameError::NameTooLong => "unit name too long",
            NameError::HashNotNeeded => "unit name is short enough not to be hashed",
            NameError::TypeMismatch => "unit name has a different type than expected",
        })
    }
}

impl std::error::Error for NameError {}

impl From<EscapeError> for NameError {
    fn from(e: EscapeError) -> NameError {
        match e {
            EscapeError::BadEscape => NameError::BadEscape,
            EscapeError::PathNotNormalized => NameError::PathNotNormalized,
            EscapeError::Empty => NameError::Empty,
            EscapeError::SlashAtEdge => NameError::SlashAtEdge,
        }
    }
}

/// Names and escaped strings are ASCII (`escape::lemma_escape_charset`, and
/// the character sets a valid name is made of), so this never has to
/// replace anything.
fn string(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

fn string_result(r: Result<Vec<u8>, NameError>) -> Result<String, NameError> {
    r.map(string)
}

/// `unit_name_escape()`: `/` becomes `-`, a leading `.` and everything
/// outside `[A-Za-z0-9:_.]` becomes `\xNN`.
pub fn escape(input: &[u8]) -> String {
    string(escape::escape(input))
}

/// `unit_name_unescape()`: `-` becomes `/`, `\xNN` becomes that byte.
pub fn unescape(input: &[u8]) -> Result<Vec<u8>, NameError> {
    Ok(escape::unescape(input)?)
}

/// `unit_name_path_escape()`: simplify the path, then escape it without its
/// leading and trailing slashes. The root directory and the empty string
/// both become `-`.
pub fn path_escape(input: &[u8]) -> Result<String, NameError> {
    Ok(string(escape::path_escape(input)?))
}

/// `unit_name_path_unescape()`. The result always starts with `/`.
pub fn path_unescape(input: &[u8]) -> Result<Vec<u8>, NameError> {
    Ok(escape::path_unescape(input)?)
}

/// `SPECIAL_ROOT_SLICE`.
pub const ROOT_SLICE: &str = "-.slice";

impl NameFlags {
    /// `foo.service`
    pub const PLAIN: NameFlags = NameFlags { plain: true, template: false, instance: false };
    /// `foo@.service`
    pub const TEMPLATE: NameFlags = NameFlags { plain: false, template: true, instance: false };
    /// `foo@bar.service`
    pub const INSTANCE: NameFlags = NameFlags { plain: false, template: false, instance: true };
    pub const ANY: NameFlags = NameFlags { plain: true, template: true, instance: true };

    /// The flags, one by one: `UNIT_NAME_PLAIN`, `UNIT_NAME_TEMPLATE` and
    /// `UNIT_NAME_INSTANCE`.
    pub fn new(plain: bool, template: bool, instance: bool) -> NameFlags {
        NameFlags { plain, template, instance }
    }

    pub fn contains(self, other: NameFlags) -> bool {
        (self.plain || !other.plain) && (self.template || !other.template) && (self.instance || !other.instance)
    }
}

impl BitOr for NameFlags {
    type Output = NameFlags;
    fn bitor(self, rhs: NameFlags) -> NameFlags {
        NameFlags {
            plain: self.plain || rhs.plain,
            template: self.template || rhs.template,
            instance: self.instance || rhs.instance,
        }
    }
}

fn unit_type(t: Ty) -> UnitType {
    match t {
        Ty::Service => UnitType::Service,
        Ty::Socket => UnitType::Socket,
        Ty::Target => UnitType::Target,
        Ty::Device => UnitType::Device,
        Ty::Mount => UnitType::Mount,
        Ty::Automount => UnitType::Automount,
        Ty::Swap => UnitType::Swap,
        Ty::Timer => UnitType::Timer,
        Ty::Path => UnitType::Path,
        Ty::Slice => UnitType::Slice,
        Ty::Scope => UnitType::Scope,
    }
}

/// Where the parts of a valid name are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Split {
    /// The first `@`.
    at: Option<usize>,
    /// The last `.`, where the type starts.
    dot: usize,
    unit_type: UnitType,
    kind: NameKind,
}

fn split(n: &[u8]) -> Option<Split> {
    let p = parse(n)?;
    Some(Split { at: p.at, dot: p.dot, unit_type: unit_type(p.ty), kind: kind_of(&p) })
}

/// `unit_name_is_valid()`.
pub fn is_valid(n: &str, flags: NameFlags) -> bool {
    is_valid_bytes(n.as_bytes(), flags)
}

/// `unit_prefix_is_valid()`: non-empty, and no `@`.
pub fn prefix_is_valid(p: &str) -> bool {
    prefix_is_valid_bytes(p.as_bytes())
}

/// `unit_instance_is_valid()`: non-empty; may hold `@`. The length is not
/// checked, since it depends on the rest of the name.
pub fn instance_is_valid(i: &str) -> bool {
    instance_is_valid_bytes(i.as_bytes())
}

/// `unit_suffix_is_valid()`: a dot and a unit type, for example `.service`.
pub fn suffix_is_valid(s: &str) -> bool {
    suffix_is_valid_bytes(s.as_bytes())
}

/// A valid unit name, with its parts located.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnitName {
    name: String,
    split: Split,
}

impl UnitName {
    /// Parse a name of any kind.
    pub fn parse(n: &str) -> Result<UnitName, NameError> {
        let split = split(n.as_bytes()).ok_or(NameError::InvalidName)?;
        Ok(UnitName { name: n.to_owned(), split })
    }

    pub fn as_str(&self) -> &str {
        &self.name
    }

    pub fn kind(&self) -> NameKind {
        self.split.kind
    }

    pub fn unit_type(&self) -> UnitType {
        self.split.unit_type
    }

    /// `unit_name_to_prefix()`: everything before the first `@`, or before
    /// the type when there is none.
    pub fn prefix(&self) -> &str {
        let end = self.split.at.unwrap_or(self.split.dot);
        self.name.get(..end).unwrap_or_default()
    }

    /// `unit_name_to_instance()`: everything after the first `@` and before
    /// the type. `None` for a plain name, `Some("")` for a template.
    pub fn instance(&self) -> Option<&str> {
        let at = self.split.at?;
        self.name.get(at + 1..self.split.dot)
    }

    /// `unit_name_to_prefix_and_instance()`: the name without its type.
    pub fn prefix_and_instance(&self) -> &str {
        self.name.get(..self.split.dot).unwrap_or_default()
    }

    /// `unit_name_template()`: the template of an instance or template
    /// name, `None` for a plain name.
    pub fn template(&self) -> Option<UnitName> {
        UnitName::parse(&template(&self.name).ok()?).ok()
    }
}

impl FromStr for UnitName {
    type Err = NameError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        UnitName::parse(s)
    }
}

impl fmt::Display for UnitName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name)
    }
}

impl AsRef<str> for UnitName {
    fn as_ref(&self) -> &str {
        &self.name
    }
}

/// `unit_name_to_prefix()`.
pub fn to_prefix(n: &str) -> Result<&str, NameError> {
    let end = prefix_end(n.as_bytes()).ok_or(NameError::InvalidName)?;
    n.get(..end).ok_or(NameError::InvalidName)
}

/// `unit_name_to_instance()`, which upstream also uses as
/// `unit_name_classify()`. The instance is `None` for a plain name and
/// `Some("")` for a template.
pub fn to_instance(n: &str) -> Result<(NameKind, Option<&str>), NameError> {
    let (kind, range) = instance_range(n.as_bytes()).ok_or(NameError::InvalidName)?;
    let instance = match range {
        None => None,
        Some((start, end)) => Some(n.get(start..end).ok_or(NameError::InvalidName)?),
    };
    Ok((kind, instance))
}

/// `unit_name_to_prefix_and_instance()`: the name without its type.
pub fn to_prefix_and_instance(n: &str) -> Result<&str, NameError> {
    let end = prefix_and_instance_end(n.as_bytes()).ok_or(NameError::InvalidName)?;
    n.get(..end).ok_or(NameError::InvalidName)
}

/// `unit_name_to_type()`.
pub fn to_type(n: &str) -> Option<UnitType> {
    type_of_name(n.as_bytes()).map(unit_type)
}

/// `unit_name_change_suffix()`: replace the type. Fails if the result
/// would be too long.
pub fn change_suffix(n: &str, suffix: &str) -> Result<String, NameError> {
    string_result(change_suffix_bytes(n.as_bytes(), suffix.as_bytes()))
}

/// `unit_name_build()`: `prefix[@instance]suffix`, where `suffix` starts with
/// a dot.
pub fn build(prefix: &str, instance: Option<&str>, suffix: &str) -> Result<String, NameError> {
    string_result(build_bytes(prefix.as_bytes(), instance.map(str::as_bytes), suffix.as_bytes()))
}

/// `unit_name_build_from_type()`.
// port: src/basic/unit-name.c unit_name_build_from_type
pub fn build_from_type(prefix: &str, instance: Option<&str>, t: UnitType) -> Result<String, NameError> {
    build(prefix, instance, t.suffix())
}

/// `unit_name_replace_instance()`.
// port: src/basic/unit-name.h unit_name_replace_instance tested=name_differential
pub fn replace_instance(original: &str, instance: &str) -> Result<String, NameError> {
    replace_instance_full(original, instance, false)
}

/// `unit_name_replace_instance_full()`: put `instance` into a template or
/// instance name. With `accept_glob`, the instance may be a glob, and the
/// result is not checked.
pub fn replace_instance_full(original: &str, instance: &str, accept_glob: bool) -> Result<String, NameError> {
    string_result(replace_instance_bytes(original.as_bytes(), instance.as_bytes(), accept_glob))
}

/// `unit_name_template()`.
pub fn template(n: &str) -> Result<String, NameError> {
    string_result(template_bytes(n.as_bytes()))
}

/// `unit_name_is_hashed()`: a plain name ending in `_` and sixteen lowercase
/// hex digits before the type.
pub fn is_hashed(n: &str) -> bool {
    is_hashed_bytes(n.as_bytes())
}

/// `unit_name_hash_long()`: shorten a name of `UNIT_NAME_MAX` bytes or more
/// to the longest name that fits, by cutting it and appending `_`, a hash
/// of the whole name, and the type.
pub fn hash_long(n: &str) -> Result<String, NameError> {
    string_result(hash_long_bytes(n.as_bytes()))
}

/// `unit_name_from_path()`: escape a path and append `suffix`, hashing the
/// name if it gets too long. `/dev/sda` and `.device` give
/// `dev-sda.device`.
pub fn from_path(path: &[u8], suffix: &str) -> Result<String, NameError> {
    string_result(from_path_bytes(path, suffix.as_bytes()))
}

/// `unit_name_from_path_instance()`: `prefix@escaped-path.suffix`. No
/// hashing here: a name that gets too long is refused.
pub fn from_path_instance(prefix: &str, path: &[u8], suffix: &str) -> Result<String, NameError> {
    string_result(from_path_instance_bytes(prefix.as_bytes(), path, suffix.as_bytes()))
}

/// `unit_name_to_path()`: the path a name stands for. Hashed names cannot
/// be turned back.
pub fn to_path(n: &str) -> Result<Vec<u8>, NameError> {
    to_path_bytes(n.as_bytes())
}

/// Options for `mangle_with_suffix()`. `UNIT_NAME_MANGLE_WARN` only affects
/// logging upstream and has no counterpart.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MangleFlags {
    /// `UNIT_NAME_MANGLE_GLOB`: keep glob characters.
    pub glob: bool,
    /// `UNIT_NAME_MANGLE_STRICT`: refuse a name or path whose type is not
    /// the one of the requested suffix.
    pub strict: bool,
}

/// The result of mangling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mangled {
    pub name: String,
    /// The input was changed (upstream returns 1), as opposed to being a
    /// valid name or an allowed glob already (upstream returns 0).
    pub changed: bool,
}

/// `unit_name_mangle()`: `unit_name_mangle_with_suffix()` with `.service`.
// port: src/basic/unit-name.h unit_name_mangle tested=name_differential
pub fn mangle(name: &[u8], flags: MangleFlags) -> Result<Mangled, NameError> {
    mangle_with_suffix(name, flags, ".service")
}

/// `unit_name_mangle_with_suffix()`: turn a command line argument into a
/// unit name. A valid name is kept. An absolute path becomes a `.device`
/// name if it is below `/dev/` or `/sys/`, a `.mount` name otherwise.
/// Anything else gets its invalid characters escaped and `suffix`
/// appended if it has no valid type.
pub fn mangle_with_suffix(name: &[u8], flags: MangleFlags, suffix: &str) -> Result<Mangled, NameError> {
    let (name, changed) = mangle_bytes(name, flags.glob, flags.strict, suffix.as_bytes())?;
    Ok(Mangled { name: string(name), changed })
}

/// `slice_name_is_valid()`: a plain `.slice` name whose prefix has no
/// leading, trailing or doubled `-`, or the root slice `-.slice`.
pub fn slice_name_is_valid(n: &str) -> bool {
    slice_name_is_valid_bytes(n.as_bytes())
}

/// `slice_build_parent_slice()`: `None` for the root slice.
pub fn slice_build_parent(slice: &str) -> Result<Option<String>, NameError> {
    Ok(slice_build_parent_bytes(slice.as_bytes())?.map(string))
}

/// `slice_build_subslice()`. Like upstream, the result's length is not
/// checked.
pub fn slice_build_subslice(slice: &str, name: &str) -> Result<String, NameError> {
    string_result(slice_build_subslice_bytes(slice.as_bytes(), name.as_bytes()))
}

/// `unit_name_prefix_equal()`: both are valid and have the same prefix.
pub fn prefix_equal(a: &str, b: &str) -> bool {
    prefix_equal_bytes(a.as_bytes(), b.as_bytes())
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn escape_examples() {
        assert_eq!(escape(b"Hallo Welt"), "Hallo\\x20Welt");
        assert_eq!(escape(b"/dev/sda-1"), "-dev-sda\\x2d1");
        assert_eq!(escape(b".hidden.x"), "\\x2ehidden.x");
        assert_eq!(escape(b"\xc3\xa4@"), "\\xc3\\xa4\\x40");
        assert_eq!(escape(b""), "");
    }

    #[test]
    fn unescape_examples() {
        assert_eq!(unescape(b"a-b\\x2dc\\X").err(), Some(NameError::BadEscape));
        assert_eq!(unescape(b"a-b\\x2Dc"), Ok(b"a/b-c".to_vec()));
        assert_eq!(unescape(b"\\x00").err(), Some(NameError::BadEscape));
        assert_eq!(unescape(b"\\x4").err(), Some(NameError::BadEscape));
    }

    #[test]
    fn path_examples() {
        assert_eq!(path_escape(b"/"), Ok("-".into()));
        assert_eq!(path_escape(b""), Ok("-".into()));
        assert_eq!(path_escape(b"//foo/./bar/"), Ok("foo-bar".into()));
        assert_eq!(path_escape(b"/.dot/x"), Ok("\\x2edot-x".into()));
        assert_eq!(path_escape(b"/a/../b").err(), Some(NameError::PathNotNormalized));
        assert_eq!(path_unescape(b"foo-bar"), Ok(b"/foo/bar".to_vec()));
        assert_eq!(path_unescape(b"-"), Ok(b"/".to_vec()));
        assert_eq!(path_unescape(b"-foo").err(), Some(NameError::SlashAtEdge));
        assert_eq!(path_unescape(b"").err(), Some(NameError::Empty));
    }

    // The cases below are upstream's, from src/test/test-unit-name.c at v263.

    /// What `escape.rs` proves needs "no NUL" and stops short of
    /// `path_is_normalized()`. Both limits are real.
    #[test]
    fn round_trip_limits() {
        // A NUL byte escapes to the one sequence unescaping refuses.
        assert_eq!(escape(b"a\0"), "a\\x00");
        assert_eq!(unescape(b"a\\x00"), Err(NameError::BadEscape));

        // A relative path of PATH_MAX - 1 bytes escapes, but the result does
        // not unescape: the leading slash makes it PATH_MAX bytes long.
        let p = vec!["a".repeat(255); 16].join("/");
        assert_eq!(p.len(), 4095);
        let e = path_escape(p.as_bytes()).unwrap_or_default();
        assert_eq!(e.len(), 4095);
        assert_eq!(path_unescape(e.as_bytes()), Err(NameError::PathNotNormalized));
        // One byte shorter, it comes back with the slash in front.
        let q = p.strip_prefix('a').unwrap_or_default();
        let e = path_escape(q.as_bytes()).unwrap_or_default();
        assert_eq!(path_unescape(e.as_bytes()), Ok(format!("/{q}").into_bytes()));
    }

    fn valid(n: &str, flags: NameFlags, expected: bool) {
        assert_eq!(is_valid(n, flags), expected, "{n} {flags:?}");
    }

    #[test]
    fn is_valid_upstream() {
        use NameFlags as F;
        let it = F::INSTANCE | F::TEMPLATE;
        for (n, any, plain, inst, tmpl, both) in [
            ("foo.service", true, true, false, false, false),
            ("foo@bar.service", true, false, true, false, true),
            ("foo@bar@bar.service", true, false, true, false, true),
            ("foo@.service", true, false, false, true, true),
        ] {
            valid(n, F::ANY, any);
            valid(n, F::PLAIN, plain);
            valid(n, F::INSTANCE, inst);
            valid(n, F::TEMPLATE, tmpl);
            valid(n, it, both);
        }
        valid(".test.service", F::PLAIN, true);
        valid(".test@.service", F::TEMPLATE, true);
        valid("_strange::::.service", F::ANY, true);
        for n in [".service", "", "foo.waldo", "@.service", "@piep.service", "foo@%i.service"] {
            valid(n, F::ANY, false);
        }
        valid("user@1000.slice", F::ANY, true);
        valid("user@1000.slice", F::INSTANCE, true);
        valid("user@1000.slice", F::TEMPLATE, false);
        for n in ["foo@%i.service", "foo@%%i.service", "foo@%%i%f.service", "foo@%F.service"] {
            valid(n, F::INSTANCE, false);
        }
        for n in [
            "foo.target.wants/plain.service",
            "foo.target.conf/foo.conf",
            "foo.target.requires/plain.socket",
        ] {
            valid(n, F::ANY, false);
        }
        // FALLBACK_DEFAULT_TARGET in meson_options.txt.
        valid("graphical.target", F::PLAIN, true);
    }

    #[test]
    fn length_limit() {
        let base = "a".repeat(UNIT_NAME_MAX - 1 - ".service".len());
        valid(&format!("{base}.service"), NameFlags::ANY, true);
        valid(&format!("{base}a.service"), NameFlags::ANY, false);
    }

    #[test]
    fn replace_instance_upstream() {
        assert_eq!(replace_instance("foo@.service", "waldo").as_deref(), Ok("foo@waldo.service"));
        assert_eq!(replace_instance("foo@xyz.service", "waldo").as_deref(), Ok("foo@waldo.service"));
        for n in ["xyz", "", "foo.service", ".service", "foo@", "@bar"] {
            assert!(replace_instance(n, "waldo").is_err(), "{n}");
        }
        assert!(replace_instance("foo@.service", "a*b").is_err());
        assert_eq!(replace_instance_full("foo@.service", "a*b", true).as_deref(), Ok("foo@a*b.service"));
    }

    /// The long path from upstream's test, and the hashed name it gives.
    fn long_path() -> String {
        format!("/waldo{}", "a".repeat(246))
    }
    fn long_hashed() -> String {
        format!("waldo{}_7736d9ed33c2ec55.mount", "a".repeat(227))
    }

    #[test]
    fn hashing_upstream() {
        let hashed = long_hashed();
        assert!(is_hashed(&hashed));
        assert!(!is_hashed(""));
        assert!(!is_hashed("foo@bar.service"));
        assert!(!is_hashed("foo@.service"));
        assert!(!is_hashed(&hashed.replace("7736d9ed33c2ec55", "7736D9ED33C2EC55")));
        assert!(!is_hashed(&hashed.replace("_7736", "!7736")));
        assert!(!is_hashed(&hashed.replace("7736d9ed", "7736d9gd")));
        assert!(!is_hashed(&hashed.replace("_7736d9ed33c2ec55", "_")));
        assert_eq!(hash_long("foo.service").err(), Some(NameError::HashNotNeeded));
    }

    #[test]
    fn from_path_upstream() {
        for (path, name) in [
            ("/waldo", "waldo.mount"),
            ("/waldo/quuix", "waldo-quuix.mount"),
            ("/waldo/quuix/", "waldo-quuix.mount"),
            ("", "-.mount"),
            ("/", "-.mount"),
            ("///", "-.mount"),
            ("/foo/./bar", "foo-bar.mount"),
        ] {
            assert_eq!(from_path(path.as_bytes(), ".mount").as_deref(), Ok(name), "{path}");
            let back = to_path(name).unwrap();
            assert_eq!(path::simplify(&back), path::simplify(if path.is_empty() { b"/" } else { path.as_bytes() }));
        }
        assert!(from_path(b"/foo/../bar", ".mount").is_err());
        let hashed = from_path(long_path().as_bytes(), ".mount").unwrap();
        assert_eq!(hashed, long_hashed());
        assert_eq!(to_path(&hashed).err(), Some(NameError::NameTooLong));
    }

    #[test]
    fn from_path_instance_upstream() {
        for (path, name) in [
            ("/waldo", "waldo@waldo.mount"),
            ("/waldo////quuix////", "waldo@waldo-quuix.mount"),
            ("/", "waldo@-.mount"),
            ("", "waldo@-.mount"),
            ("///", "waldo@-.mount"),
        ] {
            assert_eq!(from_path_instance("waldo", path.as_bytes(), ".mount").as_deref(), Ok(name));
        }
        assert!(from_path_instance("waldo", b"..", ".mount").is_err());
        assert!(from_path_instance("waldo", b"/foo", ".waldi").is_err());
        assert_eq!(
            from_path_instance("wa--ldo", b"/--", ".mount").as_deref(),
            Ok("wa--ldo@\\x2d\\x2d.mount")
        );
    }

    #[test]
    fn to_path_upstream() {
        assert_eq!(to_path("home.mount"), Ok(b"/home".to_vec()));
        assert_eq!(to_path("home-lennart.mount"), Ok(b"/home/lennart".to_vec()));
        for n in ["home-lennart-.mount", "-home-lennart.mount", "-home--lennart.mount", "home-..-lennart.mount", "", "home/foo"] {
            assert!(to_path(n).is_err(), "{n}");
        }
    }

    fn mangled(name: &str, glob: bool) -> Result<(String, bool), NameError> {
        mangle(name.as_bytes(), MangleFlags { glob, strict: false }).map(|m| (m.name, m.changed))
    }

    #[test]
    fn mangle_upstream() {
        for (glob, input, out, changed) in [
            (false, "foo.service", "foo.service", false),
            (false, "/home", "home.mount", true),
            (false, "/dev/sda", "dev-sda.device", true),
            (false, "üxknürz.service", "\\xc3\\xbcxkn\\xc3\\xbcrz.service", true),
            (false, "foobar-meh...waldi.service", "foobar-meh...waldi.service", false),
            (false, "_____####----.....service", "_____\\x23\\x23\\x23\\x23----.....service", true),
            (
                false,
                "_____##@;;;,,,##----.....service",
                "_____\\x23\\x23@\\x3b\\x3b\\x3b\\x2c\\x2c\\x2c\\x23\\x23----.....service",
                true,
            ),
            (false, "xxx@@@@/////\\\\\\\\\\yyy.service", "xxx@@@@-----\\\\\\\\\\yyy.service", true),
            (true, "foo.service", "foo.service", false),
            (true, "foo", "foo.service", true),
            (true, "foo*", "foo*", false),
            (true, "ü*", "\\xc3\\xbc*", true),
        ] {
            assert_eq!(mangled(input, glob), Ok((out.to_owned(), changed)), "{input}");
            // Mangling is idempotent.
            assert_eq!(mangled(out, glob), Ok((out.to_owned(), false)), "{out}");
        }
        assert!(mangled("", false).is_err());

        for (input, out) in [
            ("/dev", "dev.mount"),
            ("/../dev", "dev.mount"),
            ("/../dev/.", "dev.mount"),
            ("/.././dev/..", "-..-.-dev-...service"),
            ("/.././dev", "dev.mount"),
            ("/./.././../dev/", "dev.mount"),
            ("/dev/sda", "dev-sda.device"),
            ("/dev/sda5", "dev-sda5.device"),
            ("/sys", "sys.mount"),
            ("/.././sys/..", "-..-.-sys-...service"),
            ("/./.././../sys/", "sys.mount"),
            ("/proc", "proc.mount"),
            ("/.././proc/..", "-..-.-proc-...service"),
        ] {
            assert_eq!(mangled(input, false).map(|m| m.0).as_deref(), Ok(out), "{input}");
        }
    }

    #[test]
    fn mangle_strict_upstream() {
        let strict = MangleFlags { glob: false, strict: true };
        let m = |n: &str, suffix: &str| mangle_with_suffix(n.as_bytes(), strict, suffix).map(|m| m.name);
        for (n, suffix, out) in [
            ("foo.service", ".service", "foo.service"),
            ("foo.mount", ".mount", "foo.mount"),
            ("/home", ".mount", "home.mount"),
            ("/dev/sda", ".device", "dev-sda.device"),
            ("foo@bar.service", ".service", "foo@bar.service"),
            ("a.timer.service", ".service", "a.timer.service"),
            ("foo", ".service", "foo.service"),
        ] {
            assert_eq!(m(n, suffix).as_deref(), Ok(out), "{n}");
        }
        for (n, suffix) in [
            ("foo.mount", ".service"),
            ("foo.service", ".scope"),
            ("/home", ".service"),
            ("/dev/sda", ".service"),
            ("foo.automount", ".mount"),
            ("foo.mount", ".automount"),
            ("foo@bar.timer", ".service"),
        ] {
            assert_eq!(m(n, suffix).err(), Some(NameError::TypeMismatch), "{n}");
        }
    }

    #[test]
    fn prefix_and_instance_validity_upstream() {
        for p in ["fooBar", "foo-bar", "foo.stUff", "fOo123.stuff", "foo123.Stuff"] {
            assert!(prefix_is_valid(p), "{p}");
        }
        for p in ["$¢£", "", "foo bar", "foo/bar", "@foo-bar"] {
            assert!(!prefix_is_valid(p), "{p}");
        }
        for i in ["fooBar", "foo-bar", "foo.stUff", "fOo123.stuff", "@f_oo123.Stuff"] {
            assert!(instance_is_valid(i), "{i}");
        }
        for i in ["$¢£", "", "foo bar", "foo/bar"] {
            assert!(!instance_is_valid(i), "{i}");
        }
    }

    #[test]
    fn build_and_change_suffix_upstream() {
        assert_eq!(change_suffix("foo.mount", ".service").as_deref(), Ok("foo.service"));
        assert_eq!(change_suffix("foo@stuff.service", ".socket").as_deref(), Ok("foo@stuff.socket"));
        assert_eq!(build("foo", Some("bar"), ".service").as_deref(), Ok("foo@bar.service"));
        assert_eq!(build("fo0-stUff_b", Some("bar"), ".mount").as_deref(), Ok("fo0-stUff_b@bar.mount"));
        assert_eq!(build("foo", None, ".service").as_deref(), Ok("foo.service"));
        // The longer type no longer fits.
        let n = format!("{}.swap", "a".repeat(UNIT_NAME_MAX - 1 - ".swap".len()));
        assert_eq!(change_suffix(&n, ".automount").err(), Some(NameError::InvalidName));
    }

    #[test]
    fn slices_upstream() {
        for n in [ROOT_SLICE, "foo.slice", "foo-bar.slice", "foo-bar-baz.slice"] {
            assert!(slice_name_is_valid(n), "{n}");
        }
        for n in [
            "-foo-bar-baz.slice", "foo-bar-baz-.slice", "-foo-bar-baz-.slice", "foo-bar--baz.slice",
            "foo--bar--baz.slice", ".slice", "", "foo.service", "foo@.slice", "foo@bar.slice",
            "foo-bar@baz.slice", "foo@bar@baz.slice", "foo@bar-baz.slice", "-foo-bar-baz@.slice",
            "foo-bar-baz@-.slice", "foo-bar-baz@a--b.slice", "-foo-bar-baz@-.slice",
            "foo-bar--baz@.slice", "foo--bar--baz@.slice", "@.slice", "foo@bar.service",
        ] {
            assert!(!slice_name_is_valid(n), "{n}");
        }

        let mut s = slice_build_subslice(ROOT_SLICE, "foo").unwrap();
        for part in ["bar", "barfoo", "foobar"] {
            s = slice_build_subslice(&s, part).unwrap();
        }
        assert_eq!(s, "foo-bar-barfoo-foobar.slice");
        assert!(slice_build_subslice("foo.service", "bar").is_err());
        assert!(slice_build_subslice("foo", "bar").is_err());

        assert_eq!(slice_build_parent(ROOT_SLICE), Ok(None));
        assert_eq!(slice_build_parent("foo.slice"), Ok(Some(ROOT_SLICE.to_owned())));
        assert_eq!(slice_build_parent("foo-bar.slice"), Ok(Some("foo.slice".to_owned())));
        assert_eq!(slice_build_parent("foo-bar-baz.slice"), Ok(Some("foo-bar.slice".to_owned())));
        for n in [
            "foo-bar--baz.slice", "-foo-bar.slice", "foo-bar-.slice", "foo-bar.service", ".slice",
            "foo@bar.slice", "foo-bar@baz.slice", "foo-bar--@baz.slice", "-foo-bar@bar.slice",
            "foo-bar@-.slice", "foo@bar.service", "@.slice",
        ] {
            assert!(slice_build_parent(n).is_err(), "{n}");
        }
    }

    #[test]
    fn instances_and_templates_upstream() {
        assert_eq!(to_instance("foo@bar.service"), Ok((NameKind::Instance, Some("bar"))));
        assert_eq!(to_instance("foo@.service"), Ok((NameKind::Template, Some(""))));
        assert_eq!(to_instance("fo0-stUff_b@b.service"), Ok((NameKind::Instance, Some("b"))));
        assert_eq!(to_instance("foo.service"), Ok((NameKind::Plain, None)));
        assert!(to_instance("fooj@unk").is_err());
        assert!(to_instance("foo@").is_err());

        assert_eq!(template("foo@bar.service").as_deref(), Ok("foo@.service"));
        assert!(template("foo.mount").is_err());

        assert_eq!(to_prefix("foobar.service"), Ok("foobar"));
        assert_eq!(to_prefix("quux.mount"), Ok("quux"));
        assert_eq!(to_prefix("quux-quux.mount"), Ok("quux-quux"));
        assert_eq!(to_prefix("quux@bar.mount"), Ok("quux"));
        assert_eq!(to_prefix("quux-@.mount"), Ok("quux-"));
        for n in ["", "foobar", ".service", "quux.quux", "@.mount"] {
            assert!(to_prefix(n).is_err(), "{n}");
        }

        assert_eq!(escape(b"ab+-c.a/bc@foo.service"), "ab\\x2b\\x2dc.a-bc\\x40foo.service");
    }

    #[test]
    fn prefix_equal_upstream() {
        assert!(prefix_equal("a.service", "a.service"));
        assert!(prefix_equal("a.service", "a.mount"));
        assert!(prefix_equal("a@b.service", "a.service"));
        assert!(prefix_equal("a@b.service", "a@c.service"));
        assert!(!prefix_equal("a.service", "b.service"));
        assert!(!prefix_equal("a.service", "b.mount"));
        assert!(!prefix_equal("a@a.service", "b.service"));
        assert!(!prefix_equal("a@a.service", "b@a.service"));
        assert!(!prefix_equal("a", "b"));
        assert!(!prefix_equal("a", "a"));
    }

    #[test]
    fn unit_name_type() {
        let n: UnitName = "getty@tty1.service".parse().unwrap();
        assert_eq!(n.kind(), NameKind::Instance);
        assert_eq!(n.unit_type(), UnitType::Service);
        assert_eq!(n.prefix(), "getty");
        assert_eq!(n.instance(), Some("tty1"));
        assert_eq!(n.prefix_and_instance(), "getty@tty1");
        assert_eq!(n.template().unwrap().as_str(), "getty@.service");
        let t: UnitName = "a.b@c@d.socket".parse().unwrap();
        assert_eq!((t.prefix(), t.instance()), ("a.b", Some("c@d")));
        let p: UnitName = "foo.service".parse().unwrap();
        assert_eq!((p.instance(), p.template()), (None, None));
        assert!("foo".parse::<UnitName>().is_err());
    }
}
