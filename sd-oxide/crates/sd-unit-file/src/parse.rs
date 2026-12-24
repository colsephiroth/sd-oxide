// SPDX-License-Identifier: LGPL-2.1-or-later
//! The parsers for single values that unit settings are made of, ported from
//! systemd v263 and kept free of anything but bytes and numbers:
//!
//! - `parse_boolean()` in `src/basic/parse-util.c` ([`parse_boolean`]);
//! - `safe_atou_full()`, `safe_atollu_full()` and their fixed width
//!   variants ([`safe_atou`]), `safe_atoi()` and its variants
//!   ([`safe_atoi`]), `parse_mode()` ([`parse_mode`]), all in
//!   `src/basic/parse-util.c`;
//! - `parse_time()`, `parse_sec()` and `parse_sec_fix_0()` in
//!   `src/basic/time-util.c` ([`parse_time`], [`parse_sec`],
//!   [`parse_sec_fix_0`]), with `extract_multiplier()` ([`multiplier`]);
//! - `parse_size()` in `src/basic/parse-util.c` ([`parse_size`]);
//! - the prefixes of an `ExecStart=` command line, from
//!   `config_parse_exec()` in `src/core/load-fragment.c` ([`exec_prefix`]),
//!   and its test for a `;` or `\;` that stands alone ([`exec_separator`]);
//! - the `|` and `!` prefixes of a condition, from
//!   `config_parse_unit_condition_path()` and
//!   `config_parse_unit_condition_string()` ([`condition_prefix`]);
//! - `parse_uid()` and the rule for user and group names in
//!   `src/basic/user-util.c` ([`parse_uid`], [`valid_user_group_name`]);
//! - `hostname_is_valid()` without flags in `src/basic/hostname-util.c`
//!   ([`hostname_is_valid`]).
//!
//! The loops over bytes and numbers this is built from (character classes,
//! literal prefixes, `strtoull()`) are in the `sd-verified` crate, proved
//! there.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`parse_boolean`] returns exactly `parse_boolean_spec()`: the twelve
//!   words, compared without regard to ASCII case;
//! - [`parse_time`] returns exactly `time_spec()`, which is written with
//!   unbounded integers: `infinity`, or a sum of terms, each a decimal
//!   number with an optional fraction and an optional unit, `-ERANGE` where
//!   upstream's 64 bit arithmetic would not hold the number, the product or
//!   the sum, and `-EINVAL` for the malformed cases. [`multiplier`] returns
//!   exactly `multiplier_spec()`, the table of units in upstream's order;
//! - [`parse_size`] returns exactly `size_spec()`: terms of a decimal
//!   number, an optional fraction and a suffix of strictly falling
//!   magnitude, with base 1024 or 1000, and the same overflow rules. The
//!   one thing the specification leaves open is the value of a fraction:
//!   upstream computes it in floating point, and `fraction_spec()` is an
//!   uninterpreted function of the fraction's digits and the factor;
//! - [`exec_prefix`] returns exactly `exec_prefix_spec()`: each of `-`, `@`,
//!   `:`, `|`, `+`, `!` is taken once, `+` and `!` exclude each other, and a
//!   second `!` is the retired `!!` that turns the first one off again;
//! - [`exec_separator`] and [`condition_prefix`] return exactly their
//!   specifications;
//! - [`parse_uid`] never returns one of the two ids that mean "none";
//! - a name that [`hostname_is_valid`] accepts has 1 to 64 bytes, does not
//!   start with a dot and has no slash.
//!
//! Those specifications follow the C code step by step. Beside them stand
//! properties that say what is true of the results, taken from the manual
//! pages where they say something (`man/systemd.syntax.xml`,
//! `man/systemd.time.xml`, `man/systemd.resource-control.xml`,
//! `man/systemd.service.xml`) and proved of the specifications:
//!
//! - booleans (systemd.syntax(7)): a word that is taken has one to five
//!   bytes and starts with one of `1 0 y n t f o`, so nothing is skipped or
//!   trimmed; and case never matters (`lemma_boolean_length`,
//!   `lemma_boolean_first_byte`, `lemma_boolean_case`). The page names
//!   eight words, the code takes twelve (docs/upstream-issues.md, 22);
//! - time spans (systemd.time(7), "the values are added up"): what a
//!   successful parse returns is at least what the terms before came to and
//!   less than `USEC_INFINITY`, so the word `infinity` is the only way to
//!   infinity and nothing wraps around (`lemma_terms_bounds`,
//!   `lemma_time_infinity`); and a plain number N is exactly N units, or
//!   `-ERANGE` (`lemma_time_plain_number`; "a stand-alone number specifies
//!   a time in seconds");
//! - the `format_timespan()` round trip (systemd.time(7), Description, and the
//!   comment "The result of this function can be parsed with parse_sec"): a
//!   declarative model of what `format_timespan()` prints at an accuracy of 0
//!   (`format_timespan_spec()`, built from the place-value decomposition
//!   `span_terms()`) is read back by `parse_sec()`/`parse_time()` as the same
//!   number of microseconds, for `1 <= t < span_round_trip_max()`
//!   (`lemma_format_timespan_round_trip`, through the term-list parse lemma
//!   `lemma_time_spec_terms`). The bound is not cosmetic: at and above it the
//!   printed year count reaches `u64::MAX / USEC_PER_YEAR`, which the parser
//!   itself rejects with `-ERANGE` (e.g. `584542y`), so the round trip fails
//!   there — the documented claim is false at the very top of the range;
//! - sizes (systemd.resource-control(5), "with the base 1024"): digits with
//!   one suffix, or none, are the number times the suffix's factor exactly
//!   when that fits 64 bits, and `-ERANGE` when it does not
//!   (`lemma_size_plain`);
//! - command prefixes (systemd.service(5), "Special executable prefixes"):
//!   only prefix characters are taken, at most six, one per prefix that is
//!   set; `+`, `!` and `!!` exclude each other; where the rest still starts
//!   with a prefix character it is a repeated or excluded one
//!   (`lemma_exec_prefix`); and the prefixes of a state, written out and
//!   followed by a path, are read back as that state
//!   (`lemma_exec_prefix_round_trip`);
//! - conditions and separators: the parameter starts within the value
//!   after at most `|` and `!` in that order (`lemma_condition_prefix`); a
//!   separator is only found where the bytes `;` or `\;` are
//!   (`lemma_exec_separator`).
//!
//! Not proved:
//!
//! - that the declarative `format_timespan_spec()` is the byte-for-byte output
//!   of the executable `timestamp::format_timespan` (the round trip above is
//!   proved of the model, not yet linked to the formatter's own bytes); that
//!   the prefixes may come in any order, as the manual page says, with the
//!   same result;
//! - sizes with a fraction or a sign: there upstream does wrap around
//!   (docs/upstream-issues.md, 17 and 18), and the specification says so;
//! - `fraction()`, the floating point computation of `parse_size()`'s
//!   fraction. It is plain Rust outside the proofs (`external_body`); the
//!   specification only names its result;
//! - [`safe_atou`], [`safe_atoi`] and [`parse_mode`] have no functional
//!   specification beyond what `strtoull()` gives them: they are proved not
//!   to panic, and to return a number within the bounds they were given.
//!   Only for a plain decimal number is it said that [`safe_atou`] returns
//!   what the digits spell (`plain_decimal()`);
//! - that [`hostname_is_valid`] accepts exactly the names upstream does;
//! - that the specifications say what upstream does. They are a reading of
//!   the C code; the differential test (`tests/settings_differential.rs`)
//!   compares the results with v263.
//!
//! Strings are byte strings without NUL, as upstream's are C strings.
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
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::manual_is_ascii_check,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::question_mark
)]

use sd_verified::ascii::*;
use sd_verified::num::*;
use vstd::prelude::*;

verus! {

pub const EINVAL: i32 = 22;

pub const ERANGE: i32 = 34;

pub const ENXIO: i32 = 6;

/// `USEC_INFINITY`
pub const USEC_INFINITY: u64 = u64::MAX;

pub const USEC_PER_MSEC: u64 = 1000;

pub const USEC_PER_SEC: u64 = 1000000;

pub const USEC_PER_MINUTE: u64 = 60 * 1000000;

pub const USEC_PER_HOUR: u64 = 60 * 60 * 1000000;

pub const USEC_PER_DAY: u64 = 24 * 60 * 60 * 1000000;

pub const USEC_PER_WEEK: u64 = 7 * 24 * 60 * 60 * 1000000;

/// 30.44 days
pub const USEC_PER_MONTH: u64 = 2629800 * 1000000;

/// 365.25 days
pub const USEC_PER_YEAR: u64 = 31557600 * 1000000;

// ---------------------------------------------------------------------------
// Specification: parse_boolean().
// ---------------------------------------------------------------------------
pub open spec fn parse_boolean_spec(s: Seq<u8>) -> Option<bool> {
    if eq_nocase_spec(s, seq![b'1']) || eq_nocase_spec(s, seq![b'y', b'e', b's']) || eq_nocase_spec(
        s,
        seq![b'y'],
    ) || eq_nocase_spec(s, seq![b't', b'r', b'u', b'e']) || eq_nocase_spec(s, seq![b't'])
        || eq_nocase_spec(s, seq![b'o', b'n']) {
        Some(true)
    } else if eq_nocase_spec(s, seq![b'0']) || eq_nocase_spec(s, seq![b'n', b'o']) || eq_nocase_spec(
        s,
        seq![b'n'],
    ) || eq_nocase_spec(s, seq![b'f', b'a', b'l', b's', b'e']) || eq_nocase_spec(s, seq![b'f'])
        || eq_nocase_spec(s, seq![b'o', b'f', b'f']) {
        Some(false)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// The code: booleans.
// ---------------------------------------------------------------------------
/// `parse_boolean()`
// port: src/basic/parse-util.c parse_boolean tested=settings_differential
pub fn parse_boolean(s: &[u8]) -> (r: Option<bool>)
    ensures
        r == parse_boolean_spec(s@),
{
    let l1 = [b'1'];
    let l2 = [b'y', b'e', b's'];
    let l3 = [b'y'];
    let l4 = [b't', b'r', b'u', b'e'];
    let l5 = [b't'];
    let l6 = [b'o', b'n'];
    let l7 = [b'0'];
    let l8 = [b'n', b'o'];
    let l9 = [b'n'];
    let l10 = [b'f', b'a', b'l', b's', b'e'];
    let l11 = [b'f'];
    let l12 = [b'o', b'f', b'f'];
    proof {
        assert(l1@ =~= seq![b'1']);
        assert(l2@ =~= seq![b'y', b'e', b's']);
        assert(l3@ =~= seq![b'y']);
        assert(l4@ =~= seq![b't', b'r', b'u', b'e']);
        assert(l5@ =~= seq![b't']);
        assert(l6@ =~= seq![b'o', b'n']);
        assert(l7@ =~= seq![b'0']);
        assert(l8@ =~= seq![b'n', b'o']);
        assert(l9@ =~= seq![b'n']);
        assert(l10@ =~= seq![b'f', b'a', b'l', b's', b'e']);
        assert(l11@ =~= seq![b'f']);
        assert(l12@ =~= seq![b'o', b'f', b'f']);
    }
    if eq_nocase(s, &l1) || eq_nocase(s, &l2) || eq_nocase(s, &l3) || eq_nocase(s, &l4) || eq_nocase(s, &l5)
        || eq_nocase(s, &l6) {
        Some(true)
    } else if eq_nocase(s, &l7) || eq_nocase(s, &l8) || eq_nocase(s, &l9) || eq_nocase(s, &l10) || eq_nocase(
        s,
        &l11,
    ) || eq_nocase(s, &l12) {
        Some(false)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Time spans: parse_time().
// ---------------------------------------------------------------------------
/// `extract_multiplier()`: the unit at `s[p..]`, as where it ends and what it
/// is worth in microseconds; `(p, unit)` when there is none. The table is
/// upstream's, in its order. The last two are `μs` (U+03BC) and `µs` (U+00B5).
#[verifier::opaque]
pub open spec fn multiplier_spec(s: Seq<u8>, p: int, unit: int) -> (int, int) {
    if has_prefix(s, p, seq![b's', b'e', b'c', b'o', b'n', b'd', b's']) {
        (p + 7, USEC_PER_SEC as int)
    }     else if has_prefix(s, p, seq![b's', b'e', b'c', b'o', b'n', b'd']) {
        (p + 6, USEC_PER_SEC as int)
    }     else if has_prefix(s, p, seq![b's', b'e', b'c']) {
        (p + 3, USEC_PER_SEC as int)
    }     else if has_prefix(s, p, seq![b's']) {
        (p + 1, USEC_PER_SEC as int)
    }     else if has_prefix(s, p, seq![b'm', b'i', b'n', b'u', b't', b'e', b's']) {
        (p + 7, USEC_PER_MINUTE as int)
    }     else if has_prefix(s, p, seq![b'm', b'i', b'n', b'u', b't', b'e']) {
        (p + 6, USEC_PER_MINUTE as int)
    }     else if has_prefix(s, p, seq![b'm', b'i', b'n']) {
        (p + 3, USEC_PER_MINUTE as int)
    }     else if has_prefix(s, p, seq![b'm', b'o', b'n', b't', b'h', b's']) {
        (p + 6, USEC_PER_MONTH as int)
    }     else if has_prefix(s, p, seq![b'm', b'o', b'n', b't', b'h']) {
        (p + 5, USEC_PER_MONTH as int)
    }     else if has_prefix(s, p, seq![b'M']) {
        (p + 1, USEC_PER_MONTH as int)
    }     else if has_prefix(s, p, seq![b'm', b's', b'e', b'c']) {
        (p + 4, USEC_PER_MSEC as int)
    }     else if has_prefix(s, p, seq![b'm', b's']) {
        (p + 2, USEC_PER_MSEC as int)
    }     else if has_prefix(s, p, seq![b'm']) {
        (p + 1, USEC_PER_MINUTE as int)
    }     else if has_prefix(s, p, seq![b'h', b'o', b'u', b'r', b's']) {
        (p + 5, USEC_PER_HOUR as int)
    }     else if has_prefix(s, p, seq![b'h', b'o', b'u', b'r']) {
        (p + 4, USEC_PER_HOUR as int)
    }     else if has_prefix(s, p, seq![b'h', b'r']) {
        (p + 2, USEC_PER_HOUR as int)
    }     else if has_prefix(s, p, seq![b'h']) {
        (p + 1, USEC_PER_HOUR as int)
    }     else if has_prefix(s, p, seq![b'd', b'a', b'y', b's']) {
        (p + 4, USEC_PER_DAY as int)
    }     else if has_prefix(s, p, seq![b'd', b'a', b'y']) {
        (p + 3, USEC_PER_DAY as int)
    }     else if has_prefix(s, p, seq![b'd']) {
        (p + 1, USEC_PER_DAY as int)
    }     else if has_prefix(s, p, seq![b'w', b'e', b'e', b'k', b's']) {
        (p + 5, USEC_PER_WEEK as int)
    }     else if has_prefix(s, p, seq![b'w', b'e', b'e', b'k']) {
        (p + 4, USEC_PER_WEEK as int)
    }     else if has_prefix(s, p, seq![b'w']) {
        (p + 1, USEC_PER_WEEK as int)
    }     else if has_prefix(s, p, seq![b'y', b'e', b'a', b'r', b's']) {
        (p + 5, USEC_PER_YEAR as int)
    }     else if has_prefix(s, p, seq![b'y', b'e', b'a', b'r']) {
        (p + 4, USEC_PER_YEAR as int)
    }     else if has_prefix(s, p, seq![b'y']) {
        (p + 1, USEC_PER_YEAR as int)
    }     else if has_prefix(s, p, seq![b'u', b's', b'e', b'c']) {
        (p + 4, 1 as int)
    }     else if has_prefix(s, p, seq![b'u', b's']) {
        (p + 2, 1 as int)
    }     else if has_prefix(s, p, seq![0xce, 0xbc, b's']) {
        (p + 3, 1 as int)
    }     else if has_prefix(s, p, seq![0xc2, 0xb5, b's']) {
        (p + 3, 1 as int)
    } else {
        (p, unit)
    }
}

/// `extract_multiplier()`
// port: src/basic/time-util.c extract_multiplier tested=settings_differential
pub fn multiplier(s: &[u8], p: usize, unit: u64) -> (r: (usize, u64))
    requires
        p <= s.len(),
        unit > 0,
    ensures
        (r.0 as int, r.1 as int) == multiplier_spec(s@, p as int, unit as int),
        p <= r.0 <= s.len(),
        r.1 > 0,
        r.1 == unit || r.1 <= USEC_PER_YEAR,
{
    reveal(multiplier_spec);
    let l0 = [b's', b'e', b'c', b'o', b'n', b'd', b's'];
    assert(l0@ =~= seq![b's', b'e', b'c', b'o', b'n', b'd', b's']);
    if starts_with(s, p, &l0) {
        return (p + 7, USEC_PER_SEC);
    }
    let l1 = [b's', b'e', b'c', b'o', b'n', b'd'];
    assert(l1@ =~= seq![b's', b'e', b'c', b'o', b'n', b'd']);
    if starts_with(s, p, &l1) {
        return (p + 6, USEC_PER_SEC);
    }
    let l2 = [b's', b'e', b'c'];
    assert(l2@ =~= seq![b's', b'e', b'c']);
    if starts_with(s, p, &l2) {
        return (p + 3, USEC_PER_SEC);
    }
    let l3 = [b's'];
    assert(l3@ =~= seq![b's']);
    if starts_with(s, p, &l3) {
        return (p + 1, USEC_PER_SEC);
    }
    let l4 = [b'm', b'i', b'n', b'u', b't', b'e', b's'];
    assert(l4@ =~= seq![b'm', b'i', b'n', b'u', b't', b'e', b's']);
    if starts_with(s, p, &l4) {
        return (p + 7, USEC_PER_MINUTE);
    }
    let l5 = [b'm', b'i', b'n', b'u', b't', b'e'];
    assert(l5@ =~= seq![b'm', b'i', b'n', b'u', b't', b'e']);
    if starts_with(s, p, &l5) {
        return (p + 6, USEC_PER_MINUTE);
    }
    let l6 = [b'm', b'i', b'n'];
    assert(l6@ =~= seq![b'm', b'i', b'n']);
    if starts_with(s, p, &l6) {
        return (p + 3, USEC_PER_MINUTE);
    }
    let l7 = [b'm', b'o', b'n', b't', b'h', b's'];
    assert(l7@ =~= seq![b'm', b'o', b'n', b't', b'h', b's']);
    if starts_with(s, p, &l7) {
        return (p + 6, USEC_PER_MONTH);
    }
    let l8 = [b'm', b'o', b'n', b't', b'h'];
    assert(l8@ =~= seq![b'm', b'o', b'n', b't', b'h']);
    if starts_with(s, p, &l8) {
        return (p + 5, USEC_PER_MONTH);
    }
    let l9 = [b'M'];
    assert(l9@ =~= seq![b'M']);
    if starts_with(s, p, &l9) {
        return (p + 1, USEC_PER_MONTH);
    }
    let l10 = [b'm', b's', b'e', b'c'];
    assert(l10@ =~= seq![b'm', b's', b'e', b'c']);
    if starts_with(s, p, &l10) {
        return (p + 4, USEC_PER_MSEC);
    }
    let l11 = [b'm', b's'];
    assert(l11@ =~= seq![b'm', b's']);
    if starts_with(s, p, &l11) {
        return (p + 2, USEC_PER_MSEC);
    }
    let l12 = [b'm'];
    assert(l12@ =~= seq![b'm']);
    if starts_with(s, p, &l12) {
        return (p + 1, USEC_PER_MINUTE);
    }
    let l13 = [b'h', b'o', b'u', b'r', b's'];
    assert(l13@ =~= seq![b'h', b'o', b'u', b'r', b's']);
    if starts_with(s, p, &l13) {
        return (p + 5, USEC_PER_HOUR);
    }
    let l14 = [b'h', b'o', b'u', b'r'];
    assert(l14@ =~= seq![b'h', b'o', b'u', b'r']);
    if starts_with(s, p, &l14) {
        return (p + 4, USEC_PER_HOUR);
    }
    let l15 = [b'h', b'r'];
    assert(l15@ =~= seq![b'h', b'r']);
    if starts_with(s, p, &l15) {
        return (p + 2, USEC_PER_HOUR);
    }
    let l16 = [b'h'];
    assert(l16@ =~= seq![b'h']);
    if starts_with(s, p, &l16) {
        return (p + 1, USEC_PER_HOUR);
    }
    let l17 = [b'd', b'a', b'y', b's'];
    assert(l17@ =~= seq![b'd', b'a', b'y', b's']);
    if starts_with(s, p, &l17) {
        return (p + 4, USEC_PER_DAY);
    }
    let l18 = [b'd', b'a', b'y'];
    assert(l18@ =~= seq![b'd', b'a', b'y']);
    if starts_with(s, p, &l18) {
        return (p + 3, USEC_PER_DAY);
    }
    let l19 = [b'd'];
    assert(l19@ =~= seq![b'd']);
    if starts_with(s, p, &l19) {
        return (p + 1, USEC_PER_DAY);
    }
    let l20 = [b'w', b'e', b'e', b'k', b's'];
    assert(l20@ =~= seq![b'w', b'e', b'e', b'k', b's']);
    if starts_with(s, p, &l20) {
        return (p + 5, USEC_PER_WEEK);
    }
    let l21 = [b'w', b'e', b'e', b'k'];
    assert(l21@ =~= seq![b'w', b'e', b'e', b'k']);
    if starts_with(s, p, &l21) {
        return (p + 4, USEC_PER_WEEK);
    }
    let l22 = [b'w'];
    assert(l22@ =~= seq![b'w']);
    if starts_with(s, p, &l22) {
        return (p + 1, USEC_PER_WEEK);
    }
    let l23 = [b'y', b'e', b'a', b'r', b's'];
    assert(l23@ =~= seq![b'y', b'e', b'a', b'r', b's']);
    if starts_with(s, p, &l23) {
        return (p + 5, USEC_PER_YEAR);
    }
    let l24 = [b'y', b'e', b'a', b'r'];
    assert(l24@ =~= seq![b'y', b'e', b'a', b'r']);
    if starts_with(s, p, &l24) {
        return (p + 4, USEC_PER_YEAR);
    }
    let l25 = [b'y'];
    assert(l25@ =~= seq![b'y']);
    if starts_with(s, p, &l25) {
        return (p + 1, USEC_PER_YEAR);
    }
    let l26 = [b'u', b's', b'e', b'c'];
    assert(l26@ =~= seq![b'u', b's', b'e', b'c']);
    if starts_with(s, p, &l26) {
        return (p + 4, 1);
    }
    let l27 = [b'u', b's'];
    assert(l27@ =~= seq![b'u', b's']);
    if starts_with(s, p, &l27) {
        return (p + 2, 1);
    }
    let l28 = [0xce, 0xbc, b's'];
    assert(l28@ =~= seq![0xce, 0xbc, b's']);
    if starts_with(s, p, &l28) {
        return (p + 3, 1);
    }
    let l29 = [0xc2, 0xb5, b's'];
    assert(l29@ =~= seq![0xc2, 0xb5, b's']);
    if starts_with(s, p, &l29) {
        return (p + 3, 1);
    }
    (p, unit)
}

/// The digits of a fraction, `s[b..end]`, each worth a tenth of the one
/// before: `m` for the first. Added to `usec`.
pub open spec fn fraction_sum_spec(s: Seq<u8>, b: int, end: int, m: int, usec: int) -> Result<int, i32>
    decreases end - b,
{
    if b >= end || b < 0 || b >= s.len() {
        Ok(usec)
    } else {
        let k = (s[b] - b'0') * m;
        if k >= u64::MAX - usec {
            Err(ERANGE)
        } else {
            fraction_sum_spec(s, b + 1, end, m / 10, usec + k)
        }
    }
}

/// The terms of a time span from `s[p0..]` on, added to `usec`.
/// `something` says that there was a term already. A term is a decimal
/// number, optionally a `.` and more digits, optionally blanks, and
/// optionally a unit, without which it counts in `unit`.
pub open spec fn terms_spec(s: Seq<u8>, p0: int, usec: int, something: bool, unit: int) -> Result<int, i32>
    decreases s.len() - p0,
{
    let p = skip_blank(s, p0);
    if p >= s.len() || p < 0 {
        if something {
            Ok(usec)
        } else {
            Err(EINVAL)
        }
    } else if s[p] == b'-' {
        // Don't allow "-0"
        Err(ERANGE)
    } else {
        // strtoll()
        let (d, b, negative) = scan_spec(s, p, 10);
        let de = digits_end(s, d, 10);
        let l = digits_value(s, d, de, 10);
        let e = if de == d {
            p
        } else {
            de
        };
        if l > i64::MAX || (negative && l > 0) {
            Err(ERANGE)
        } else {
            let dot = e < s.len() && s[e] == b'.';
            if !dot && e == p {
                Err(EINVAL)
            } else {
                let p1 = if dot {
                    digits_end(s, e + 1, 10)
                } else {
                    e
                };
                let (next, mult) = multiplier_spec(s, skip_blank(s, p1), unit);
                if next == p1 && next < s.len() {
                    // Don't allow '12.34.56', but accept '12.34 .56' or '12.34s.56'
                    Err(EINVAL)
                } else if l >= u64::MAX as int / mult {
                    Err(ERANGE)
                } else if l * mult >= u64::MAX - usec {
                    Err(ERANGE)
                } else {
                    let sum = if dot {
                        fraction_sum_spec(s, e + 1, p1, mult / 10, usec + l * mult)
                    } else {
                        Ok(usec + l * mult)
                    };
                    match sum {
                        Err(x) => Err(x),
                        Ok(u) => if dot && p1 == e + 1 {
                            // Don't allow "0.-0", "3.+1", "3. 1", "3.sec" or "3.hoge"
                            Err(EINVAL)
                        } else if p0 < next <= s.len() {
                            terms_spec(s, next, u, true, unit)
                        } else {
                            // Never: a term is not empty.
                            Err(EINVAL)
                        },
                    }
                }
            }
        }
    }
}

/// `parse_time()`: a time span in microseconds, `unit` being what a number
/// without unit counts in.
pub open spec fn time_spec(s: Seq<u8>, unit: int) -> Result<int, i32> {
    let p = skip_blank(s, 0);
    if has_prefix(s, p, seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y']) {
        if skip_blank(s, p + 8) >= s.len() {
            Ok(u64::MAX as int)
        } else {
            Err(EINVAL)
        }
    } else {
        terms_spec(s, p, 0, false, unit)
    }
}

pub open spec fn number_view(r: Result<u64, i32>) -> Result<int, i32> {
    match r {
        Ok(v) => Ok(v as int),
        Err(e) => Err(e),
    }
}

fn digits_end_exec(s: &[u8], i: usize) -> (r: usize)
    requires
        i <= s.len(),
    ensures
        r == digits_end(s@, i as int, 10),
        i <= r <= s.len(),
        forall|j: int| i <= j < r ==> b'0' <= #[trigger] s[j] && s[j] <= b'9',
    decreases s.len() - i,
{
    if i < s.len() && digit(s[i]) < 10 {
        digits_end_exec(s, i + 1)
    } else {
        i
    }
}

proof fn lemma_fits(l: int, m: int)
    requires
        m > 0,
        0 <= l < u64::MAX as int / m,
        m <= u64::MAX,
    ensures
        l * m <= u64::MAX,
{
    let q = u64::MAX as int / m;
    assert(q * m <= u64::MAX) by (nonlinear_arith)
        requires
            m > 0,
            q == u64::MAX as int / m,
    ;
    assert(l * m <= q * m) by (nonlinear_arith)
        requires
            0 <= l < q,
            m > 0,
    ;
}

/// `parse_time()`
// port: src/basic/time-util.c parse_time tested=settings_differential
pub fn parse_time(s: &[u8], unit: u64) -> (r: Result<u64, i32>)
    requires
        unit > 0,
    ensures
        number_view(r) == time_spec(s@, unit as int),
{
    let first = skip_blanks(s, 0);
    let infinity = [b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'];
    assert(infinity@ =~= seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y']);
    if starts_with(s, first, &infinity) {
        if skip_blanks(s, first + 8) >= s.len() {
            return Ok(USEC_INFINITY);
        }
        return Err(EINVAL);
    }
    let ghost whole = time_spec(s@, unit as int);
    let mut p = first;
    let mut usec: u64 = 0;
    let mut something = false;
    loop
        invariant
            p <= s.len(),
            unit > 0,
            whole == time_spec(s@, unit as int),
            whole == terms_spec(s@, p as int, usec as int, something, unit as int),
        decreases s.len() - p,
    {
        let p0 = p;
        let q0 = skip_blanks(s, p0);
        if q0 >= s.len() {
            if something {
                return Ok(usec);
            }
            return Err(EINVAL);
        }
        if s[q0] == b'-' {
            return Err(ERANGE);
        }
        let n = strtoull(s, q0, 10);
        if n.overflow || n.value > i64::MAX as u64 || (n.negative && n.value > 0) {
            return Err(ERANGE);
        }
        let l = n.value;
        let e = n.end;
        let dot = e < s.len() && s[e] == b'.';
        if !dot && e == q0 {
            return Err(EINVAL);
        }
        let p1 = if dot {
            digits_end_exec(s, e + 1)
        } else {
            e
        };
        let (next, mult) = multiplier(s, skip_blanks(s, p1), unit);
        if next == p1 && next < s.len() {
            return Err(EINVAL);
        }
        if l >= USEC_INFINITY / mult {
            return Err(ERANGE);
        }
        proof {
            lemma_fits(l as int, mult as int);
        }
        let k = l * mult;
        if k >= USEC_INFINITY - usec {
            return Err(ERANGE);
        }
        let ghost before = usec;
        usec += k;
        let ghost sum = if dot {
            fraction_sum_spec(s@, e + 1, p1 as int, mult as int / 10, usec as int)
        } else {
            Ok(usec as int)
        };
        assert(whole == match sum {
            Err(x) => Err(x),
            Ok(u) => if dot && p1 == e + 1 {
                Err(EINVAL)
            } else {
                terms_spec(s@, next as int, u, true, unit as int)
            },
        });
        if dot {
            let mut m = mult / 10;
            let mut b = e + 1;
            while b < p1
                invariant
                    e + 1 <= b <= p1 <= s.len(),
                    forall|j: int| e + 1 <= j < p1 ==> b'0' <= #[trigger] s[j] && s[j] <= b'9',
                    sum == fraction_sum_spec(s@, b as int, p1 as int, m as int, usec as int),
                    m <= u64::MAX / 10,
                    whole == time_spec(s@, unit as int),
                    sum is Err ==> whole == Err::<int, i32>(sum->Err_0),
                decreases p1 - b,
            {
                let c = (s[b] - b'0') as u64;
                assert(c * m <= 9 * m) by (nonlinear_arith)
                    requires
                        c <= 9,
                ;
                let k = c * m;
                if k >= USEC_INFINITY - usec {
                    return Err(ERANGE);
                }
                usec += k;
                m /= 10;
                b += 1;
            }
            if p1 == e + 1 {
                return Err(EINVAL);
            }
        }
        something = true;
        p = next;
    }
}

/// `parse_sec()`
// port: src/basic/time-util.c parse_sec tested=settings_differential
pub fn parse_sec(s: &[u8]) -> (r: Result<u64, i32>)
    ensures
        number_view(r) == time_spec(s@, USEC_PER_SEC as int),
{
    parse_time(s, USEC_PER_SEC)
}

/// `parse_sec_def_infinity()`: nothing at all is no limit.
// port: src/basic/time-util.c parse_sec_def_infinity tested=settings_differential
pub fn parse_sec_def_infinity(s: &[u8]) -> (r: Result<u64, i32>)
    ensures
        number_view(r) == if s.len() == 0 {
            Ok(u64::MAX as int)
        } else {
            time_spec(s@, USEC_PER_SEC as int)
        },
{
    if s.len() == 0 {
        return Ok(USEC_INFINITY);
    }
    parse_time(s, USEC_PER_SEC)
}

/// `parse_sec_fix_0()`: 0 means no limit.
// port: src/basic/time-util.c parse_sec_fix_0 tested=settings_differential
pub fn parse_sec_fix_0(s: &[u8]) -> (r: Result<u64, i32>)
    ensures
        number_view(r) == match time_spec(s@, USEC_PER_SEC as int) {
            Ok(v) => Ok(
                if v == 0 {
                    u64::MAX as int
                } else {
                    v
                },
            ),
            Err(e) => Err(e),
        },
{
    match parse_time(s, USEC_PER_SEC) {
        Ok(0) => Ok(USEC_INFINITY),
        r => r,
    }
}

// ---------------------------------------------------------------------------
// Sizes: parse_size().
// ---------------------------------------------------------------------------
/// The factor of the `i`th suffix of upstream's tables: `E P T G M K B` and
/// none, with powers of 1024 (`iec`) or of 1000.
pub open spec fn factor_spec(i: int, iec: bool) -> u64 {
    if iec {
        if i == 0 {
            0x1000_0000_0000_0000u64
        } else if i == 1 {
            0x4_0000_0000_0000u64
        } else if i == 2 {
            0x100_0000_0000u64
        } else if i == 3 {
            0x4000_0000u64
        } else if i == 4 {
            0x10_0000u64
        } else if i == 5 {
            0x400u64
        } else {
            1u64
        }
    } else {
        if i == 0 {
            1_000_000_000_000_000_000u64
        } else if i == 1 {
            1_000_000_000_000_000u64
        } else if i == 2 {
            1_000_000_000_000u64
        } else if i == 3 {
            1_000_000_000u64
        } else if i == 4 {
            1_000_000u64
        } else if i == 5 {
            1_000u64
        } else {
            1u64
        }
    }
}

pub open spec fn suffix_letter(i: int) -> u8 {
    if i == 0 {
        b'E'
    } else if i == 1 {
        b'P'
    } else if i == 2 {
        b'T'
    } else if i == 3 {
        b'G'
    } else if i == 4 {
        b'M'
    } else if i == 5 {
        b'K'
    } else {
        b'B'
    }
}

/// The first suffix from the `start`th on that `s[e..]` starts with: its
/// index and its length. The eighth, the empty one, always matches.
pub open spec fn suffix_spec(s: Seq<u8>, e: int, start: int) -> Option<(int, int)>
    decreases 8 - start,
{
    if start >= 8 || start < 0 {
        None
    } else if start == 7 {
        Some((7, 0))
    } else if 0 <= e < s.len() && s[e] == suffix_letter(start) {
        Some((start, 1))
    } else {
        suffix_spec(s, e, start + 1)
    }
}

/// What upstream's floating point arithmetic makes of a fraction: whether
/// `digits` digits that spell `l2`, read as `l2 / 10^digits`, are more
/// than zero, and the whole part of that times `factor`.
pub uninterp spec fn fraction_spec(l2: u64, digits: usize, factor: u64) -> (bool, u64);

/// The terms of a size from `s[p0..]` on, added to `r`. Only suffixes from
/// the `start`th on may follow. Where upstream's unsigned arithmetic wraps
/// around, this does too.
pub open spec fn size_terms_spec(s: Seq<u8>, p0: int, r: int, start: int, iec: bool) -> Result<int, i32>
    decreases s.len() - p0,
{
    let p = skip_blank(s, p0);
    // strtoull()
    let (d, b, negative) = scan_spec(s, p, 10);
    let de = digits_end(s, d, 10);
    let v = digits_value(s, d, de, 10);
    if v > u64::MAX {
        Err(ERANGE)
    } else if de == d {
        Err(EINVAL)
    } else if 0 <= p < s.len() && s[p] == b'-' {
        Err(ERANGE)
    } else {
        // A minus sign after white space that strspn() does not skip.
        let l = if negative {
            0u64.wrapping_sub(v as u64)
        } else {
            v as u64
        };
        let dot = de < s.len() && s[de] == b'.';
        let has_fraction = dot && de + 1 < s.len() && digit_spec(s[de + 1]) < 10;
        let fe = if has_fraction {
            digits_end(s, de + 1, 10)
        } else if dot {
            de + 1
        } else {
            de
        };
        let v2 = digits_value(s, de + 1, fe, 10);
        if has_fraction && v2 > u64::MAX {
            Err(ERANGE)
        } else {
            let e = skip_blank(s, fe);
            match suffix_spec(s, e, start) {
                None => Err(EINVAL),
                Some((i, n)) => {
                    let factor = factor_spec(i, iec);
                    let (positive, part) = if has_fraction {
                        fraction_spec(v2 as u64, (fe - de - 1) as usize, factor)
                    } else {
                        (false, 0u64)
                    };
                    let rounded = if positive {
                        l.wrapping_add(1)
                    } else {
                        l
                    };
                    if rounded > u64::MAX / factor {
                        Err(ERANGE)
                    } else {
                        let tmp = l.wrapping_mul(factor).wrapping_add(part);
                        if tmp > u64::MAX - r {
                            Err(ERANGE)
                        } else if e + n >= s.len() {
                            Ok(r + tmp)
                        } else if p0 < e + n {
                            size_terms_spec(s, e + n, r + tmp, i + 1, iec)
                        } else {
                            // Never: a term is not empty.
                            Err(EINVAL)
                        }
                    }
                },
            }
        }
    }
}

/// `parse_size()` with base 1024 (`iec`) or 1000.
pub open spec fn size_spec(s: Seq<u8>, iec: bool) -> Result<int, i32> {
    size_terms_spec(s, 0, 0, 0, iec)
}

fn factor(i: usize, iec: bool) -> (r: u64)
    ensures
        r == factor_spec(i as int, iec),
        r >= 1,
{
    if iec {
        if i == 0 {
            0x1000_0000_0000_0000u64
        } else if i == 1 {
            0x4_0000_0000_0000u64
        } else if i == 2 {
            0x100_0000_0000u64
        } else if i == 3 {
            0x4000_0000u64
        } else if i == 4 {
            0x10_0000u64
        } else if i == 5 {
            0x400u64
        } else {
            1u64
        }
    } else {
        if i == 0 {
            1_000_000_000_000_000_000u64
        } else if i == 1 {
            1_000_000_000_000_000u64
        } else if i == 2 {
            1_000_000_000_000u64
        } else if i == 3 {
            1_000_000_000u64
        } else if i == 4 {
            1_000_000u64
        } else if i == 5 {
            1_000u64
        } else {
            1u64
        }
    }
}

fn letter(i: usize) -> (r: u8)
    ensures
        r == suffix_letter(i as int),
{
    if i == 0 {
        b'E'
    } else if i == 1 {
        b'P'
    } else if i == 2 {
        b'T'
    } else if i == 3 {
        b'G'
    } else if i == 4 {
        b'M'
    } else if i == 5 {
        b'K'
    } else {
        b'B'
    }
}

fn suffix(s: &[u8], e: usize, start: usize) -> (r: Option<(usize, usize)>)
    requires
        e <= s.len(),
    ensures
        match r {
            Some((i, n)) => suffix_spec(s@, e as int, start as int) == Some((i as int, n as int)) && start <= i
                < 8 && e + n <= s.len(),
            None => suffix_spec(s@, e as int, start as int).is_none(),
        },
    decreases 8 - start,
{
    if start >= 8 {
        None
    } else if start == 7 {
        Some((7, 0))
    } else if e < s.len() && s[e] == letter(start) {
        Some((start, 1))
    } else {
        suffix(s, e, start + 1)
    }
}

/// The fraction of a size, the way upstream computes it:
/// `frac = l2; for each digit: frac /= 10;` in `double`, then
/// `frac > 0` and `(unsigned long long) (frac * factor)`.
#[verifier::external_body]
fn fraction(l2: u64, digits: usize, factor: u64) -> (r: (bool, u64))
    ensures
        r == fraction_spec(l2, digits, factor),
{
    let mut frac = l2 as f64;
    let mut i = 0;
    // Past 400 divisions the value is zero whatever it began as.
    while i < digits && i < 400 {
        frac /= 10.0;
        i += 1;
    }
    (frac > 0.0, (frac * factor as f64) as u64)
}

/// `parse_size()` with base 1024 (`iec`) or 1000.
// port: src/basic/parse-util.c parse_size tested=settings_differential
pub fn parse_size(s: &[u8], iec: bool) -> (r: Result<u64, i32>)
    ensures
        number_view(r) == size_spec(s@, iec),
{
    let ghost whole = size_spec(s@, iec);
    let mut p: usize = 0;
    let mut sum: u64 = 0;
    let mut start: usize = 0;
    loop
        invariant
            p <= s.len(),
            whole == size_spec(s@, iec),
            whole == size_terms_spec(s@, p as int, sum as int, start as int, iec),
        decreases s.len() - p,
    {
        let q = skip_blanks(s, p);
        let n = strtoull(s, q, 10);
        if n.overflow {
            return Err(ERANGE);
        }
        if n.end == q {
            return Err(EINVAL);
        }
        if q < s.len() && s[q] == b'-' {
            return Err(ERANGE);
        }
        let l = if n.negative {
            0u64.wrapping_sub(n.value)
        } else {
            n.value
        };
        let de = n.end;
        let dot = de < s.len() && s[de] == b'.';
        let has_fraction = dot && de + 1 < s.len() && digit(s[de + 1]) < 10;
        let mut l2: u64 = 0;
        let fe = if has_fraction {
            let n2 = strtoull(s, de + 1, 10);
            assert(skip_space(s@, de + 1) == de + 1);
            if n2.overflow {
                return Err(ERANGE);
            }
            l2 = n2.value;
            n2.end
        } else if dot {
            de + 1
        } else {
            de
        };
        let e = skip_blanks(s, fe);
        let (i, len) = match suffix(s, e, start) {
            None => {
                return Err(EINVAL);
            },
            Some(f) => f,
        };
        let f = factor(i, iec);
        let (positive, part) = if has_fraction {
            fraction(l2, fe - de - 1, f)
        } else {
            (false, 0)
        };
        let rounded = if positive {
            l.wrapping_add(1)
        } else {
            l
        };
        if rounded > u64::MAX / f {
            return Err(ERANGE);
        }
        let tmp = l.wrapping_mul(f).wrapping_add(part);
        if tmp > u64::MAX - sum {
            return Err(ERANGE);
        }
        sum += tmp;
        if e + len >= s.len() {
            return Ok(sum);
        }
        p = e + len;
        start = i + 1;
    }
}

// ---------------------------------------------------------------------------
// Integers: safe_atou_full(), safe_atoi(), parse_mode().
// ---------------------------------------------------------------------------
/// The `SAFE_ATO_*` flags.
pub struct AtoFlags {
    pub refuse_plus_minus: bool,
    pub refuse_leading_zero: bool,
    pub refuse_leading_whitespace: bool,
}

/// `mangle_base()`: Python's `0b` and `0o` prefixes, when the base is open.
// port: src/basic/parse-util.c mangle_base tested=settings_differential
fn mangle_base(s: &[u8], i: usize, base: u64) -> (r: (usize, u64))
    requires
        i <= s.len(),
        base == 0 || base == 2 || base == 8 || base == 10 || base == 16,
    ensures
        i <= r.0 <= s.len(),
        r.1 == 0 || r.1 == 2 || r.1 == 8 || r.1 == 10 || r.1 == 16,
        s.len() - i < 2 || s[i as int] != b'0' ==> r == (i, base),
{
    if base != 0 || s.len() - i < 2 || s[i] != b'0' {
        (i, base)
    } else if s[i + 1] == b'b' || s[i + 1] == b'B' {
        (i + 2, 2)
    } else if s[i + 1] == b'o' || s[i + 1] == b'O' {
        (i + 2, 8)
    } else {
        (i, base)
    }
}

/// A number as it is mostly written: decimal digits, the first of them not
/// `0` unless it is the only one.
pub open spec fn plain_decimal(s: Seq<u8>) -> bool {
    &&& s.len() > 0
    &&& forall|i: int| 0 <= i < s.len() ==> b'0' <= #[trigger] s[i] && s[i] <= b'9'
    &&& s[0] != b'0' || s.len() == 1
}

/// A plain decimal is read as what it spells, in C's guess of the base as
/// in base 10.
proof fn lemma_plain_decimal(s: Seq<u8>, base: int)
    requires
        plain_decimal(s),
        base == 0 || base == 10,
    ensures
        skip_space(s, 0) == 0,
        ({
            let (d, b, negative) = scan_spec(s, 0, base);
            &&& d == 0
            &&& !negative
            &&& digits_end(s, 0, b) == s.len()
            &&& digits_value(s, 0, s.len() as int, b) == digits_value(s, 0, s.len() as int, 10)
        }),
{
    assert(b'0' <= s[0] && s[0] <= b'9');
    let b = scan_spec(s, 0, base).1;
    if b == 8 {
        assert(s.len() == 1);
        assert(digits_value(s, 0, 0, 8) == 0 && digits_value(s, 0, 0, 10) == 0);
    } else {
        assert(b == 10);
    }
    lemma_digits_end(s, 0, s.len() as int, b);
}

/// `safe_atou_full()`, `safe_atollu_full()` and the variants for narrower
/// types: an unsigned number of at most `max`, in `base` (0 for C's
/// guess).
// port: src/basic/parse-util.c safe_atou_full tested=settings_differential
// port: src/basic/parse-util.c safe_atollu_full tested=settings_differential
pub fn safe_atou(s: &[u8], base: u64, flags: &AtoFlags, max: u64) -> (r: Result<u64, i32>)
    requires
        base == 0 || base == 2 || base == 8 || base == 10 || base == 16,
    ensures
        match r {
            Ok(v) => v <= max,
            Err(e) => e == EINVAL || e == ERANGE,
        },
        (base == 0 || base == 10) && plain_decimal(s@) ==> r == {
            let v = digits_value(s@, 0, s.len() as int, 10);
            if v <= max {
                Ok(v as u64)
            } else {
                Err(ERANGE)
            }
        },
{
    proof {
        if (base == 0 || base == 10) && plain_decimal(s@) {
            lemma_plain_decimal(s@, base as int);
        }
    }
    if flags.refuse_leading_whitespace && s.len() > 0 && space(s[0]) {
        return Err(EINVAL);
    }
    let i = skip_spaces(s, 0);
    if flags.refuse_plus_minus && i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        return Err(EINVAL);
    }
    if flags.refuse_leading_zero && i < s.len() && s[i] == b'0' && i + 1 != s.len() {
        return Err(EINVAL);
    }
    let (j, b) = mangle_base(s, i, base);
    let n = strtoull(s, j, b);
    if n.overflow {
        return Err(ERANGE);
    }
    if n.end == j || n.end != s.len() {
        return Err(EINVAL);
    }
    // strtoul() negates what follows a minus sign. A sign that is not the
    // first character, as in "0b -1", passes the check for one.
    let value = if n.negative {
        0u64.wrapping_sub(n.value)
    } else {
        n.value
    };
    if value != 0 && s[j] == b'-' {
        return Err(ERANGE);
    }
    if value > max {
        return Err(ERANGE);
    }
    Ok(value)
}

/// `safe_atoi()` and its variants: a signed number from `min` to `max`.
// port: src/basic/parse-util.c safe_atoi tested=settings_differential
pub fn safe_atoi(s: &[u8], min: i64, max: i64) -> (r: Result<i64, i32>)
    requires
        min <= 0 <= max,
    ensures
        r matches Ok(v) ==> min <= v <= max,
{
    let i = skip_blanks(s, 0);
    let (j, b) = mangle_base(s, i, 0);
    let n = strtoull(s, j, b);
    // strtol()
    if n.overflow || (!n.negative && n.value > i64::MAX as u64) || (n.negative && n.value > 0x8000_0000_0000_0000) {
        return Err(ERANGE);
    }
    if n.end == j || n.end != s.len() {
        return Err(EINVAL);
    }
    let v: i64 = if n.negative {
        if n.value == 0x8000_0000_0000_0000 {
            i64::MIN
        } else {
            -(n.value as i64)
        }
    } else {
        n.value as i64
    };
    if v < min || v > max {
        return Err(ERANGE);
    }
    Ok(v)
}

/// `parse_mode()`: an octal access mode.
// port: src/basic/parse-util.c parse_mode tested=settings_differential
pub fn parse_mode(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r matches Ok(v) ==> v <= 0o7777,
{
    let flags = AtoFlags { refuse_plus_minus: true, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match safe_atou(s, 8, &flags, u32::MAX as u64) {
        Err(e) => Err(e),
        Ok(m) => if m > 0o7777 {
            Err(ERANGE)
        } else {
            Ok(m as u32)
        },
    }
}

// ---------------------------------------------------------------------------
// Command lines: the prefixes of config_parse_exec().
// ---------------------------------------------------------------------------
/// What stands before the executable of a command line.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExecPrefix {
    /// How many bytes the prefixes take.
    pub len: usize,
    /// `-`: `EXEC_COMMAND_IGNORE_FAILURE`
    pub ignore_failure: bool,
    /// `@`: the first argument is `argv[0]`
    pub separate_argv0: bool,
    /// `:`: `EXEC_COMMAND_NO_ENV_EXPAND`
    pub no_env_expand: bool,
    /// `|`: `EXEC_COMMAND_VIA_SHELL`
    pub via_shell: bool,
    /// `+`: `EXEC_COMMAND_FULLY_PRIVILEGED`
    pub fully_privileged: bool,
    /// `!`: `EXEC_COMMAND_NO_SETUID`
    pub no_setuid: bool,
    /// `!!`, which upstream no longer supports, warns about, and treats as
    /// no prefix.
    pub ambient_hack: bool,
}

/// The state after one more prefix character, or `None` if `c` is none, or
/// one that may not follow what there is.
pub open spec fn exec_prefix_step(c: u8, st: ExecPrefix) -> Option<ExecPrefix> {
    if c == b'-' && !st.ignore_failure {
        Some(ExecPrefix { ignore_failure: true, ..st })
    } else if c == b'@' && !st.separate_argv0 {
        Some(ExecPrefix { separate_argv0: true, ..st })
    } else if c == b':' && !st.no_env_expand {
        Some(ExecPrefix { no_env_expand: true, ..st })
    } else if c == b'|' && !st.via_shell {
        Some(ExecPrefix { via_shell: true, ..st })
    } else if c == b'+' && !st.fully_privileged && !st.no_setuid && !st.ambient_hack {
        Some(ExecPrefix { fully_privileged: true, ..st })
    } else if c == b'!' && !st.fully_privileged && !st.no_setuid && !st.ambient_hack {
        Some(ExecPrefix { no_setuid: true, ..st })
    } else if c == b'!' && !st.fully_privileged && !st.ambient_hack {
        Some(ExecPrefix { no_setuid: false, ambient_hack: true, ..st })
    } else {
        None
    }
}

/// The prefixes from `s[i..]` on, after those in `st`: where they end and
/// what they are. `len` is not kept up here.
pub open spec fn exec_prefix_from(s: Seq<u8>, i: int, st: ExecPrefix) -> (int, ExecPrefix)
    decreases s.len() - i,
{
    if 0 <= i < s.len() {
        match exec_prefix_step(s[i], st) {
            Some(next) => exec_prefix_from(s, i + 1, next),
            None => (i, st),
        }
    } else {
        (i, st)
    }
}

/// The prefixes of the first word of a command line: how many bytes they
/// take, and what they are (with a `len` of 0).
pub open spec fn exec_prefix_spec(s: Seq<u8>) -> (int, ExecPrefix) {
    exec_prefix_from(
        s,
        0,
        ExecPrefix {
            len: 0,
            ignore_failure: false,
            separate_argv0: false,
            no_env_expand: false,
            via_shell: false,
            fully_privileged: false,
            no_setuid: false,
            ambient_hack: false,
        },
    )
}

fn exec_prefix_one(c: u8, st: ExecPrefix) -> (r: Option<ExecPrefix>)
    ensures
        r == exec_prefix_step(c, st),
{
    if c == b'-' && !st.ignore_failure {
        Some(ExecPrefix { ignore_failure: true, ..st })
    } else if c == b'@' && !st.separate_argv0 {
        Some(ExecPrefix { separate_argv0: true, ..st })
    } else if c == b':' && !st.no_env_expand {
        Some(ExecPrefix { no_env_expand: true, ..st })
    } else if c == b'|' && !st.via_shell {
        Some(ExecPrefix { via_shell: true, ..st })
    } else if c == b'+' && !st.fully_privileged && !st.no_setuid && !st.ambient_hack {
        Some(ExecPrefix { fully_privileged: true, ..st })
    } else if c == b'!' && !st.fully_privileged && !st.no_setuid && !st.ambient_hack {
        Some(ExecPrefix { no_setuid: true, ..st })
    } else if c == b'!' && !st.fully_privileged && !st.ambient_hack {
        Some(ExecPrefix { no_setuid: false, ambient_hack: true, ..st })
    } else {
        None
    }
}

/// The prefixes of `word`, the first word of a command line.
pub fn exec_prefix(word: &[u8]) -> (r: ExecPrefix)
    ensures
        exec_prefix_spec(word@) == (r.len as int, ExecPrefix { len: 0, ..r }),
        r.len <= word.len(),
{
    let mut st = ExecPrefix {
        len: 0,
        ignore_failure: false,
        separate_argv0: false,
        no_env_expand: false,
        via_shell: false,
        fully_privileged: false,
        no_setuid: false,
        ambient_hack: false,
    };
    let mut i: usize = 0;
    while i < word.len()
        invariant
            i <= word.len(),
            st.len == 0,
            exec_prefix_spec(word@) == exec_prefix_from(word@, i as int, st),
        decreases word.len() - i,
    {
        match exec_prefix_one(word[i], st) {
            Some(next) => {
                st = next;
                i += 1;
            },
            None => {
                return ExecPrefix { len: i, ..st };
            },
        }
    }
    ExecPrefix { len: i, ..st }
}

/// What kind of separator a command line has at `s[p..]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Separator {
    /// None.
    No,
    /// A `;` that stands alone: the next command follows.
    Semicolon,
    /// A `\;` that stands alone: the argument `;`.
    Escaped,
}

pub open spec fn exec_separator_spec(s: Seq<u8>, p: int) -> Separator {
    if 0 <= p < s.len() && s[p] == b';' && (p + 1 == s.len() || blank_spec(s[p + 1])) {
        Separator::Semicolon
    } else if 0 <= p && p + 1 < s.len() && s[p] == b'\\' && s[p + 1] == b';' && (p + 2 == s.len() || blank_spec(
        s[p + 2],
    )) {
        Separator::Escaped
    } else {
        Separator::No
    }
}

/// `config_parse_exec()`'s test for an unquoted `;` or `\;`.
pub fn exec_separator(s: &[u8], p: usize) -> (r: Separator)
    ensures
        r == exec_separator_spec(s@, p as int),
{
    if p < s.len() && s[p] == b';' && (p + 1 == s.len() || blank(s[p + 1])) {
        Separator::Semicolon
    } else if p < s.len() && s.len() - p > 1 && s[p] == b'\\' && s[p + 1] == b';' && (p + 2 == s.len() || blank(
        s[p + 2],
    )) {
        Separator::Escaped
    } else {
        Separator::No
    }
}

// ---------------------------------------------------------------------------
// Conditions: the prefixes of ConditionPathExists= and friends.
// ---------------------------------------------------------------------------
/// `(trigger, negate, where the parameter starts)`: an optional `|`, then
/// an optional `!`. With `blanks`, as for the conditions that take a
/// string, blanks after either are skipped.
pub open spec fn condition_prefix_spec(s: Seq<u8>, blanks: bool) -> (bool, bool, int) {
    let trigger = s.len() > 0 && s[0] == b'|';
    let i = if !trigger {
        0
    } else if blanks {
        skip_blank(s, 1)
    } else {
        1
    };
    let negate = 0 <= i < s.len() && s[i] == b'!';
    let j = if !negate {
        i
    } else if blanks {
        skip_blank(s, i + 1)
    } else {
        i + 1
    };
    (trigger, negate, j)
}

pub fn condition_prefix(s: &[u8], blanks: bool) -> (r: (bool, bool, usize))
    ensures
        (r.0, r.1, r.2 as int) == condition_prefix_spec(s@, blanks),
        r.2 <= s.len(),
{
    let trigger = s.len() > 0 && s[0] == b'|';
    let i = if !trigger {
        0
    } else if blanks {
        skip_blanks(s, 1)
    } else {
        1
    };
    let negate = i < s.len() && s[i] == b'!';
    let j = if !negate {
        i
    } else if blanks {
        skip_blanks(s, i + 1)
    } else {
        i + 1
    };
    (trigger, negate, j)
}

// ---------------------------------------------------------------------------
// Properties. What follows does not say how the parsers work but what is
// true of their results; each lemma is about a specification above, which
// the parser next to it is proved to return.
// ---------------------------------------------------------------------------
/// Booleans: a word that is taken has one to five bytes.
pub proof fn lemma_boolean_length(s: Seq<u8>)
    ensures
        parse_boolean_spec(s).is_some() ==> 1 <= s.len() <= 5,
{
}

proof fn lemma_eq_nocase_same(s: Seq<u8>, t: Seq<u8>, lit: Seq<u8>)
    requires
        s.len() == t.len(),
        forall|i: int| 0 <= i < s.len() ==> lower_spec(s[i]) == lower_spec(t[i]),
    ensures
        eq_nocase_spec(s, lit) == eq_nocase_spec(t, lit),
{
}

/// Booleans: ASCII case makes no difference. Two words that are the same
/// once upper case letters are lowered are read the same.
pub proof fn lemma_boolean_case(s: Seq<u8>, t: Seq<u8>)
    requires
        s.len() == t.len(),
        forall|i: int| 0 <= i < s.len() ==> lower_spec(s[i]) == lower_spec(t[i]),
    ensures
        parse_boolean_spec(s) == parse_boolean_spec(t),
{
    lemma_eq_nocase_same(s, t, seq![b'1']);
    lemma_eq_nocase_same(s, t, seq![b'y', b'e', b's']);
    lemma_eq_nocase_same(s, t, seq![b'y']);
    lemma_eq_nocase_same(s, t, seq![b't', b'r', b'u', b'e']);
    lemma_eq_nocase_same(s, t, seq![b't']);
    lemma_eq_nocase_same(s, t, seq![b'o', b'n']);
    lemma_eq_nocase_same(s, t, seq![b'0']);
    lemma_eq_nocase_same(s, t, seq![b'n', b'o']);
    lemma_eq_nocase_same(s, t, seq![b'n']);
    lemma_eq_nocase_same(s, t, seq![b'f', b'a', b'l', b's', b'e']);
    lemma_eq_nocase_same(s, t, seq![b'f']);
    lemma_eq_nocase_same(s, t, seq![b'o', b'f', b'f']);
}

/// Booleans: nothing but the listed words. A word that is taken starts
/// with one of `1 0 y n t f o`, in either case, so white space around a
/// word is not skipped; and a word for "yes" does not start like one for
/// "no" unless it is `on`.
pub proof fn lemma_boolean_first_byte(s: Seq<u8>)
    ensures
        parse_boolean_spec(s).is_some() ==> {
            let c = lower_spec(s[0]);
            c == b'1' || c == b'0' || c == b'y' || c == b'n' || c == b't' || c == b'f' || c == b'o'
        },
        parse_boolean_spec(s) == Some(true) ==> lower_spec(s[0]) != b'0' && lower_spec(s[0]) != b'n' && lower_spec(
            s[0],
        ) != b'f',
        parse_boolean_spec(s) == Some(false) ==> lower_spec(s[0]) != b'1' && lower_spec(s[0]) != b'y'
            && lower_spec(s[0]) != b't',
{
    lemma_eq_nocase_first(s, seq![b'1']);
    lemma_eq_nocase_first(s, seq![b'y', b'e', b's']);
    lemma_eq_nocase_first(s, seq![b'y']);
    lemma_eq_nocase_first(s, seq![b't', b'r', b'u', b'e']);
    lemma_eq_nocase_first(s, seq![b't']);
    lemma_eq_nocase_first(s, seq![b'o', b'n']);
    lemma_eq_nocase_first(s, seq![b'0']);
    lemma_eq_nocase_first(s, seq![b'n', b'o']);
    lemma_eq_nocase_first(s, seq![b'n']);
    lemma_eq_nocase_first(s, seq![b'f', b'a', b'l', b's', b'e']);
    lemma_eq_nocase_first(s, seq![b'f']);
    lemma_eq_nocase_first(s, seq![b'o', b'f', b'f']);
}

proof fn lemma_eq_nocase_first(s: Seq<u8>, lit: Seq<u8>)
    requires
        lit.len() > 0,
    ensures
        eq_nocase_spec(s, lit) ==> lower_spec(s[0]) == lit[0],
{
}

/// Time spans: a unit is worth at least a microsecond, and at the end of
/// the string there is none.
proof fn lemma_multiplier(s: Seq<u8>, p: int, unit: int)
    requires
        unit >= 1,
    ensures
        multiplier_spec(s, p, unit).1 >= 1,
        p >= s.len() ==> multiplier_spec(s, p, unit) == (p, unit),
{
    reveal(multiplier_spec);
}

proof fn lemma_fraction_bounds(s: Seq<u8>, b: int, end: int, m: int, usec: int)
    requires
        m >= 0,
        0 <= usec < u64::MAX,
        forall|j: int| b <= j < end && 0 <= j < s.len() ==> s[j] >= b'0',
    ensures
        fraction_sum_spec(s, b, end, m, usec) matches Ok(v) ==> usec <= v < u64::MAX,
    decreases end - b,
{
    if b >= end || b < 0 || b >= s.len() {
    } else {
        let d = (s[b] - b'0') as int;
        let k = d * m;
        assert(k >= 0) by (nonlinear_arith)
            requires
                d >= 0,
                m >= 0,
                k == d * m,
        ;
        if k < u64::MAX - usec {
            lemma_fraction_bounds(s, b + 1, end, m / 10, usec + k);
        }
    }
}

proof fn lemma_digits_end_digits(s: Seq<u8>, i: int, base: int)
    requires
        0 <= i,
    ensures
        i <= digits_end(s, i, base),
        digits_end(s, i, base) <= s.len() || digits_end(s, i, base) == i,
        forall|j: int| i <= j < digits_end(s, i, base) ==> digit_spec(#[trigger] s[j]) < base,
    decreases s.len() - i,
{
    if i < s.len() && digit_spec(s[i]) < base {
        lemma_digits_end_digits(s, i + 1, base);
    }
}

/// Time spans: the terms only add up. What a successful parse returns is
/// at least what the terms before came to, and less than infinity.
pub proof fn lemma_terms_bounds(s: Seq<u8>, p0: int, usec: int, something: bool, unit: int)
    requires
        unit >= 1,
        0 <= usec < u64::MAX,
        0 <= p0,
    ensures
        terms_spec(s, p0, usec, something, unit) matches Ok(v) ==> usec <= v < u64::MAX,
    decreases s.len() - p0,
{
    let p = skip_blank(s, p0);
    if p >= s.len() || p < 0 {
    } else if s[p] == b'-' {
    } else {
        let (d, b, negative) = scan_spec(s, p, 10);
        let de = digits_end(s, d, 10);
        let l = digits_value(s, d, de, 10);
        lemma_digits_value_nonneg(s, d, de, 10);
        let e = if de == d {
            p
        } else {
            de
        };
        let dot = e < s.len() && s[e] == b'.';
        let p1 = if dot {
            digits_end(s, e + 1, 10)
        } else {
            e
        };
        let (next, mult) = multiplier_spec(s, skip_blank(s, p1), unit);
        lemma_multiplier(s, skip_blank(s, p1), unit);
        if l > i64::MAX || (negative && l > 0) {
        } else if !dot && e == p {
        } else if next == p1 && next < s.len() {
        } else if l >= u64::MAX as int / mult {
        } else if l * mult >= u64::MAX - usec {
        } else {
            assert(l * mult >= 0) by (nonlinear_arith)
                requires
                    l >= 0,
                    mult >= 1,
            ;
            if dot {
                if e + 1 >= 0 {
                    lemma_digits_end_digits(s, e + 1, 10);
                }
                lemma_fraction_bounds(s, e + 1, p1, mult / 10, usec + l * mult);
            }
            let sum = if dot {
                fraction_sum_spec(s, e + 1, p1, mult / 10, usec + l * mult)
            } else {
                Ok(usec + l * mult)
            };
            match sum {
                Err(_) => {},
                Ok(u) => {
                    if dot && p1 == e + 1 {
                    } else if p0 < next <= s.len() {
                        lemma_terms_bounds(s, next, u, true, unit);
                    }
                },
            }
        }
    }
}

proof fn lemma_skip_blank_from(s: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        i <= skip_blank(s, i),
        i <= s.len() ==> skip_blank(s, i) <= s.len(),
        i < s.len() && !blank_spec(s[i]) ==> skip_blank(s, i) == i,
        i >= s.len() ==> skip_blank(s, i) == i,
    decreases s.len() - i,
{
    if i < s.len() && blank_spec(s[i]) {
        lemma_skip_blank_from(s, i + 1);
    }
}

proof fn lemma_skip_space_from(s: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        i < s.len() && !space_spec(s[i]) ==> skip_space(s, i) == i,
        i >= s.len() ==> skip_space(s, i) == i,
{
}

/// Time spans: the word `infinity` is the only way to infinity. Whatever
/// else parses gives a finite number of microseconds, however large its
/// numbers are; too large is `-ERANGE`, never a wrapped value and never
/// `USEC_INFINITY`.
pub proof fn lemma_time_infinity(s: Seq<u8>, unit: int)
    requires
        unit >= 1,
    ensures
        time_spec(s, unit) matches Ok(v) ==> 0 <= v <= u64::MAX,
        time_spec(s, unit) == Ok::<int, i32>(u64::MAX as int) ==> has_prefix(
            s,
            skip_blank(s, 0),
            seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'],
        ),
{
    lemma_skip_blank_from(s, 0);
    lemma_terms_bounds(s, skip_blank(s, 0), 0, false, unit);
}

/// The first `n` bytes of `s` are decimal digits, and there is one at least.
pub open spec fn all_digits(s: Seq<u8>, n: int) -> bool {
    1 <= n <= s.len() && forall|j: int| 0 <= j < n ==> b'0' <= #[trigger] s[j] <= b'9'
}

/// Time spans: a plain decimal number N is N units, exactly. It is
/// refused with `-ERANGE`, and not wrapped around, when N is at or beyond
/// the largest multiple of the unit that 64 bits hold (or beyond
/// `INT64_MAX`, which upstream's `strtoll()` cannot read).
pub proof fn lemma_time_plain_number(s: Seq<u8>, unit: int)
    requires
        1 <= unit <= u64::MAX,
        all_digits(s, s.len() as int),
    ensures
        ({
            let n = digits_value(s, 0, s.len() as int, 10);
            &&& time_spec(s, unit) == if n <= i64::MAX && n < u64::MAX as int / unit {
                Ok::<int, i32>(n * unit)
            } else {
                Err::<int, i32>(ERANGE)
            }
            &&& n < u64::MAX as int / unit ==> n * unit < u64::MAX
        }),
{
    let len = s.len() as int;
    let n = digits_value(s, 0, len, 10);
    lemma_digits_value_nonneg(s, 0, len, 10);
    lemma_skip_blank_from(s, 0);
    lemma_skip_blank_from(s, len);
    lemma_skip_space_from(s, 0);
    lemma_digits_end(s, 0, len, 10);
    lemma_multiplier(s, len, unit);
    assert(!has_prefix(s, 0, seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'])) by {
        if has_prefix(s, 0, seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y']) {
            assert(s[0int + 0] == seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'][0]);
        }
    }
    assert(scan_spec(s, 0, 10) == (0int, 10int, false));
    if n < u64::MAX as int / unit {
        let q = u64::MAX as int / unit;
        assert((n + 1) * unit <= u64::MAX) by (nonlinear_arith)
            requires
                unit >= 1,
                0 <= n < q,
                q == u64::MAX as int / unit,
        ;
        assert(n * unit < u64::MAX) by (nonlinear_arith)
            requires
                (n + 1) * unit <= u64::MAX,
                unit >= 1,
        ;
        assert(terms_spec(s, len, n * unit, true, unit) == Ok::<int, i32>(n * unit));
    }
}

/// Sizes: digits and one suffix are the number times the suffix's factor,
/// exactly, when that fits 64 bits, and `-ERANGE` when it does not. There
/// is no wrapping around. (`i` is the suffix: 0 to 6 for `E P T G M K B`,
/// 7 for none.)
pub proof fn lemma_size_plain(s: Seq<u8>, k: int, i: int, iec: bool)
    requires
        all_digits(s, k),
        0 <= i <= 7,
        i == 7 ==> s.len() == k,
        i < 7 ==> s.len() == k + 1 && s[k] == suffix_letter(i),
    ensures
        ({
            let n = digits_value(s, 0, k, 10);
            let factor = factor_spec(i, iec) as int;
            size_spec(s, iec) == if n * factor <= u64::MAX {
                Ok::<int, i32>(n * factor)
            } else {
                Err::<int, i32>(ERANGE)
            }
        }),
{
    let n = digits_value(s, 0, k, 10);
    let factor = factor_spec(i, iec) as int;
    lemma_digits_value_nonneg(s, 0, k, 10);
    lemma_skip_blank_from(s, 0);
    lemma_skip_blank_from(s, k);
    lemma_skip_space_from(s, 0);
    lemma_digits_end(s, 0, k, 10);
    assert(scan_spec(s, 0, 10) == (0int, 10int, false));
    reveal_with_fuel(suffix_spec, 9);
    assert(suffix_spec(s, k, 0) == Some((i, if i == 7 { 0int } else { 1int })));
    assert(factor >= 1);
    if n <= u64::MAX {
        let q = u64::MAX as int / factor;
        if n <= q {
            assert(n * factor <= u64::MAX) by (nonlinear_arith)
                requires
                    0 <= n <= q,
                    q == u64::MAX as int / factor,
                    factor >= 1,
            ;
            assert((n as u64).wrapping_mul(factor as u64) == n * factor);
        } else {
            assert(n * factor > u64::MAX) by (nonlinear_arith)
                requires
                    n > q,
                    q == u64::MAX as int / factor,
                    factor >= 1,
            ;
        }
    } else {
        assert(n * factor > u64::MAX) by (nonlinear_arith)
            requires
                n > u64::MAX,
                factor >= 1,
        ;
    }
}

/// How many prefix characters a state stands for: each of `-@:|` counts
/// once, `+` or `!` once, the retired `!!` twice.
pub open spec fn exec_prefix_count(st: ExecPrefix) -> int {
    (if st.ignore_failure { 1int } else { 0 }) + (if st.separate_argv0 { 1int } else { 0 }) + (if st.no_env_expand { 1int } else { 0 }) + (if st.via_shell { 1int } else { 0 }) + (if st.ambient_hack { 2int } else if st.fully_privileged || st.no_setuid { 1 } else { 0 })
}

/// `+`, `!` and `!!` exclude each other.
pub open spec fn exec_prefix_consistent(st: ExecPrefix) -> bool {
    !(st.fully_privileged && st.no_setuid) && !(st.ambient_hack && (st.fully_privileged || st.no_setuid))
}

pub open spec fn exec_prefix_char(c: u8) -> bool {
    c == b'-' || c == b'@' || c == b':' || c == b'|' || c == b'+' || c == b'!'
}

pub open spec fn exec_prefix_none() -> ExecPrefix {
    ExecPrefix {
        len: 0,
        ignore_failure: false,
        separate_argv0: false,
        no_env_expand: false,
        via_shell: false,
        fully_privileged: false,
        no_setuid: false,
        ambient_hack: false,
    }
}

proof fn lemma_exec_prefix_from(s: Seq<u8>, i: int, st: ExecPrefix)
    requires
        0 <= i <= s.len(),
        exec_prefix_consistent(st),
    ensures
        ({
            let (j, end) = exec_prefix_from(s, i, st);
            &&& i <= j <= s.len()
            &&& j - i == exec_prefix_count(end) - exec_prefix_count(st)
            &&& exec_prefix_consistent(end)
            &&& end.len == st.len
            &&& forall|k: int| i <= k < j ==> exec_prefix_char(#[trigger] s[k])
            &&& j < s.len() ==> exec_prefix_step(s[j], end).is_none()
        }),
    decreases s.len() - i,
{
    if i < s.len() {
        match exec_prefix_step(s[i], st) {
            Some(next) => {
                lemma_exec_prefix_from(s, i + 1, next);
            },
            None => {},
        }
    }
}

/// Command prefixes: what is taken off the front of a command are prefix
/// characters and nothing else, at most six of them, one for every prefix
/// that is set (two for `!!`), so none is set twice; `+`, `!` and `!!`
/// never come together; and where the rest starts with a prefix character
/// at all, it is one that is set already or excluded by one that is.
pub proof fn lemma_exec_prefix(s: Seq<u8>)
    ensures
        ({
            let (j, st) = exec_prefix_spec(s);
            &&& 0 <= j <= s.len()
            &&& j == exec_prefix_count(st)
            &&& j <= 6
            &&& exec_prefix_consistent(st)
            &&& forall|k: int| 0 <= k < j ==> exec_prefix_char(#[trigger] s[k])
            &&& j < s.len() ==> exec_prefix_step(s[j], st).is_none()
        }),
{
    lemma_exec_prefix_from(s, 0, exec_prefix_none());
}

/// A prefix character, or none, as a string.
pub open spec fn opt_char(b: bool, c: u8) -> Seq<u8> {
    if b {
        seq![c]
    } else {
        Seq::empty()
    }
}

/// `+`, `!` or `!!`, or nothing.
pub open spec fn exec_privilege_string(st: ExecPrefix) -> Seq<u8> {
    if st.ambient_hack {
        seq![b'!', b'!']
    } else if st.fully_privileged {
        seq![b'+']
    } else if st.no_setuid {
        seq![b'!']
    } else {
        Seq::empty()
    }
}

/// The prefixes of `st` written out in the order `-@:|` and then `+`, `!`
/// or `!!`.
pub open spec fn exec_prefix_string(st: ExecPrefix) -> Seq<u8> {
    opt_char(st.ignore_failure, b'-') + opt_char(st.separate_argv0, b'@') + opt_char(st.no_env_expand, b':')
        + opt_char(st.via_shell, b'|') + exec_privilege_string(st)
}

proof fn lemma_exec_prefix_opt(s: Seq<u8>, i: int, b: bool, c: u8, st: ExecPrefix, next: ExecPrefix)
    requires
        0 <= i,
        b ==> i < s.len() && s[i] == c && exec_prefix_step(c, st) == Some(next),
        !b ==> next == st,
    ensures
        exec_prefix_from(s, i, st) == exec_prefix_from(s, i + opt_char(b, c).len(), next),
{
}

/// Where the prefixes of `st` stand in what was written: each that is set
/// at the place that those before it leave, then `rest`.
proof fn lemma_exec_prefix_string_bytes(st: ExecPrefix, rest: Seq<u8>)
    ensures
        ({
            let s = exec_prefix_string(st) + rest;
            let i1 = opt_char(st.ignore_failure, b'-').len();
            let i2 = i1 + opt_char(st.separate_argv0, b'@').len();
            let i3 = i2 + opt_char(st.no_env_expand, b':').len();
            let i4 = i3 + opt_char(st.via_shell, b'|').len();
            let i5 = i4 + exec_privilege_string(st).len();
            &&& exec_prefix_string(st).len() == i5
            &&& s.len() == i5 + rest.len()
            &&& st.ignore_failure ==> s[0] == b'-'
            &&& st.separate_argv0 ==> s[i1 as int] == b'@'
            &&& st.no_env_expand ==> s[i2 as int] == b':'
            &&& st.via_shell ==> s[i3 as int] == b'|'
            &&& forall|k: int| 0 <= k < i5 - i4 ==> s[i4 + k] == #[trigger] exec_privilege_string(st)[k]
            &&& rest.len() > 0 ==> s[i5 as int] == rest[0]
        }),
{
    let a = opt_char(st.ignore_failure, b'-');
    let b = opt_char(st.separate_argv0, b'@');
    let c = opt_char(st.no_env_expand, b':');
    let d = opt_char(st.via_shell, b'|');
    let e = exec_privilege_string(st);
    let s = exec_prefix_string(st) + rest;
    let i1 = a.len() as int;
    let i2 = i1 + b.len();
    let i3 = i2 + c.len();
    let i4 = i3 + d.len();
    let i5 = i4 + e.len();
    if st.ignore_failure {
        assert(s[0] == a[0]);
    }
    if st.separate_argv0 {
        assert(s[i1 + 0int] == b[0]);
    }
    if st.no_env_expand {
        assert(s[i2 + 0int] == c[0]);
    }
    if st.via_shell {
        assert(s[i3 + 0int] == d[0]);
    }
    if rest.len() > 0 {
        assert(s[i5 + 0int] == rest[0]);
    }
}

/// The last of the prefixes, `+`, `!` or `!!`, read from `s[i]` on where
/// the other four are read already, as `st` has them.
proof fn lemma_exec_prefix_privilege(s: Seq<u8>, i: int, before: ExecPrefix, st: ExecPrefix)
    requires
        exec_prefix_consistent(st),
        before == (ExecPrefix { fully_privileged: false, no_setuid: false, ambient_hack: false, ..st }),
        0 <= i,
        i + exec_privilege_string(st).len() <= s.len(),
        forall|k: int| 0 <= k < exec_privilege_string(st).len() ==> s[i + k] == #[trigger] exec_privilege_string(st)[k],
    ensures
        exec_prefix_from(s, i, before) == exec_prefix_from(s, i + exec_privilege_string(st).len(), st),
{
    let e = exec_privilege_string(st);
    if st.ambient_hack {
        let half = ExecPrefix { no_setuid: true, ..before };
        assert(s[i + 0int] == e[0] && s[i + 1] == e[1]);
        lemma_exec_prefix_opt(s, i, true, b'!', before, half);
        lemma_exec_prefix_opt(s, i + 1, true, b'!', half, st);
    } else if st.fully_privileged {
        assert(s[i + 0int] == e[0]);
        lemma_exec_prefix_opt(s, i, true, b'+', before, st);
    } else if st.no_setuid {
        assert(s[i + 0int] == e[0]);
        lemma_exec_prefix_opt(s, i, true, b'!', before, st);
    } else {
        assert(before == st);
    }
}

/// Command prefixes: reading back what was written. The prefixes of a
/// consistent state, written out and followed by anything that does not
/// start with a prefix character, are read as that state and that length.
pub proof fn lemma_exec_prefix_round_trip(st: ExecPrefix, rest: Seq<u8>)
    requires
        exec_prefix_consistent(st),
        st.len == 0,
        rest.len() == 0 || !exec_prefix_char(rest[0]),
    ensures
        exec_prefix_spec(exec_prefix_string(st) + rest) == (exec_prefix_string(st).len() as int, st),
{
    let s = exec_prefix_string(st) + rest;
    let s0 = exec_prefix_none();
    let s1 = ExecPrefix { ignore_failure: st.ignore_failure, ..s0 };
    let s2 = ExecPrefix { separate_argv0: st.separate_argv0, ..s1 };
    let s3 = ExecPrefix { no_env_expand: st.no_env_expand, ..s2 };
    let s4 = ExecPrefix { via_shell: st.via_shell, ..s3 };
    let i1 = opt_char(st.ignore_failure, b'-').len() as int;
    let i2 = i1 + opt_char(st.separate_argv0, b'@').len();
    let i3 = i2 + opt_char(st.no_env_expand, b':').len();
    let i4 = i3 + opt_char(st.via_shell, b'|').len();
    let i5 = i4 + exec_privilege_string(st).len();
    lemma_exec_prefix_string_bytes(st, rest);
    lemma_exec_prefix_opt(s, 0, st.ignore_failure, b'-', s0, s1);
    lemma_exec_prefix_opt(s, i1, st.separate_argv0, b'@', s1, s2);
    lemma_exec_prefix_opt(s, i2, st.no_env_expand, b':', s2, s3);
    lemma_exec_prefix_opt(s, i3, st.via_shell, b'|', s3, s4);
    lemma_exec_prefix_privilege(s, i4, s4, st);
    assert(exec_prefix_spec(s) == exec_prefix_from(s, i5, st));
    if i5 < s.len() {
        assert(exec_prefix_step(s[i5], st).is_none());
    }
}

/// Conditions: the parameter starts within the value, after at most a `|`
/// and a `!` in that order; without either, it is the whole value.
pub proof fn lemma_condition_prefix(s: Seq<u8>, blanks: bool)
    ensures
        ({
            let (trigger, negate, j) = condition_prefix_spec(s, blanks);
            &&& 0 <= j <= s.len()
            &&& !trigger && !negate ==> j == 0
            &&& trigger ==> s[0] == b'|'
            &&& !blanks ==> j == (if trigger { 1int } else { 0 }) + (if negate { 1int } else { 0 })
            &&& !blanks && negate ==> s[j - 1] == b'!'
        }),
{
    lemma_skip_blank_from(s, 1);
    let trigger = s.len() > 0 && s[0] == b'|';
    let i = if !trigger {
        0
    } else if blanks {
        skip_blank(s, 1)
    } else {
        1
    };
    lemma_skip_blank_from(s, i + 1);
}

/// Separators: a `;` or `\;` counts only where the value has those bytes,
/// and nothing that starts otherwise is taken for one.
pub proof fn lemma_exec_separator(s: Seq<u8>, p: int)
    ensures
        exec_separator_spec(s, p) == Separator::Semicolon ==> s[p] == b';',
        exec_separator_spec(s, p) == Separator::Escaped ==> s[p] == b'\\' && s[p + 1] == b';',
        0 <= p < s.len() && s[p] != b';' && s[p] != b'\\' ==> exec_separator_spec(s, p) == Separator::No,
{
}

/// `parse_uid()`: decimal, no sign, no leading zero or white space, and
/// neither of the two IDs that mean "none".
// port: src/basic/user-util.c parse_uid tested=settings_differential
pub fn parse_uid(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        match r {
            Ok(uid) => uid != 0xFFFF_FFFF && uid != 0xFFFF,
            Err(e) => e == EINVAL || e == ERANGE || e == ENXIO,
        },
{
    let flags = AtoFlags { refuse_plus_minus: true, refuse_leading_zero: true, refuse_leading_whitespace: true };
    match safe_atou(s, 10, &flags, 0xFFFF_FFFF) {
        Err(e) => Err(e),
        Ok(v) => {
            if v == 0xFFFF_FFFF || v == 0xFFFF {
                Err(ENXIO)
            } else {
                Ok(v as u32)
            }
        },
    }
}

fn alpha(c: u8) -> (r: bool)
    ensures
        r ==> c != b'/' && c != b'.',
{
    (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z')
}

/// `LINUX_HOST_NAME_MAX`
pub const HOST_NAME_MAX: usize = 64;

/// `hostname_is_valid()` without flags: labels of letters, digits and
/// hyphens, with single dots between, no hyphen at either end of a label,
/// and at most 64 bytes.
// port: src/basic/hostname-util.c hostname_is_valid partial
// port: src/basic/hostname-util.c valid_ldh_char tested=login_differential
pub fn hostname_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r ==> 0 < s.len() <= HOST_NAME_MAX && s[0] != b'.' && (forall|k: int|
            0 <= k < s.len() ==> s[k] != b'/'),
{
    if s.len() == 0 {
        return false;
    }
    let mut dot = true;
    let mut hyphen = true;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i == 0 ==> dot,
            i > 0 ==> s[0] != b'.',
            forall|k: int| 0 <= k < i ==> s[k] != b'/',
        decreases s.len() - i,
    {
        let c = s[i];
        if c == b'.' {
            if dot || hyphen {
                return false;
            }
            dot = true;
            hyphen = false;
        } else if c == b'-' {
            if dot {
                return false;
            }
            dot = false;
            hyphen = true;
        } else {
            if !(alpha(c) || (c >= b'0' && c <= b'9')) {
                return false;
            }
            dot = false;
            hyphen = false;
        }
        i += 1;
    }
    if dot || hyphen {
        return false;
    }
    s.len() <= HOST_NAME_MAX
}

/// Every byte of `s` from `from` on is an ASCII digit: `in_charset(s,
/// DIGITS)`, which holds for the empty string.
fn all_digits_from(s: &[u8], from: usize) -> bool
{
    let mut i = from;
    while i < s.len()
        invariant
            from <= i,
        decreases s.len() - i,
    {
        if !(s[i] >= b'0' && s[i] <= b'9') {
            return false;
        }
        i += 1;
    }
    true
}

/// `valid_user_group_name()`. `allow_numeric` is `VALID_USER_ALLOW_NUMERIC`
/// and `relax` is `VALID_USER_RELAX`; `VALID_USER_WARN` only logs. The
/// strict rule's three length limits come to the smallest, the 31 bytes
/// that fit `ut_user`.
// port: src/basic/user-util.c valid_user_group_name tested=settings_differential
pub fn valid_user_group_name(u: &[u8], allow_numeric: bool, relax: bool) -> bool
{
    let n = u.len();
    if n == 0 {
        return false;
    }
    if parse_uid(u).is_ok() {
        return allow_numeric;
    }
    if relax {
        if u[0] == b' ' || u[n - 1] == b' ' {
            return false;
        }
        if !sd_verified::utf8::utf8_valid(u) {
            return false;
        }
        let mut i = 0;
        while i < n
            invariant
                i <= n,
                n == u.len(),
            decreases n - i,
        {
            // string_has_cc(), and the separators of /etc/passwd and of paths
            if u[i] < 32 || u[i] == 127 || u[i] == b':' || u[i] == b'/' {
                return false;
            }
            i += 1;
        }
        if all_digits_from(u, 0) {
            return false;
        }
        if u[0] == b'-' && all_digits_from(u, 1) {
            return false;
        }
        if (n == 1 && u[0] == b'.') || (n == 2 && u[0] == b'.' && u[1] == b'.') {
            return false;
        }
        true
    } else {
        if !(alpha(u[0]) || u[0] == b'_') {
            return false;
        }
        let mut i = 1;
        while i < n
            invariant
                1 <= i <= n,
                n == u.len(),
            decreases n - i,
        {
            let c = u[i];
            if !(alpha(c) || (c >= b'0' && c <= b'9') || c == b'_' || c == b'-') {
                return false;
            }
            i += 1;
        }
        n <= 31
    }
}

// ===========================================================================
// format_timespan() ↔ parse_sec()/parse_time() round trip.
//
// A declarative description of what `format_timespan()` prints at an accuracy
// of 0 (`timestamp::format_timespan_spec`, built from the same unit
// decomposition), and a proof that `parse_time()` reads it back as the same
// number of microseconds: `time_spec(format_timespan_spec(t), unit) == Ok(t)`
// for every finite `t` and every `unit`. This is the round trip the comment
// in upstream's `format_timespan()` promises ("The result of this function can
// be parsed with parse_sec").
// ===========================================================================

/// The microseconds a run of fraction digits `s[b..end]` spells, each digit
/// worth a tenth of the one before it and the first worth `m`. The value
/// [`fraction_sum_spec`] adds to `usec` when nothing overflows, written on its
/// own so a term's value can be stated without the `Result`.
pub open spec fn frac_val(s: Seq<u8>, b: int, end: int, m: int) -> int
    decreases end - b,
{
    if b >= end || b < 0 || b >= s.len() {
        0
    } else {
        (s[b] - b'0') * m + frac_val(s, b + 1, end, m / 10)
    }
}

/// `frac_val()` is never negative when the field is digits and `m >= 0`.
pub proof fn lemma_frac_val_nonneg(s: Seq<u8>, b: int, end: int, m: int)
    requires
        m >= 0,
        forall|i: int| b <= i < end ==> b'0' <= #[trigger] s[i] <= b'9',
    ensures
        frac_val(s, b, end, m) >= 0,
    decreases end - b,
{
    if b >= end || b < 0 || b >= s.len() {
    } else {
        lemma_frac_val_nonneg(s, b + 1, end, m / 10);
        assert((s[b] - b'0') * m >= 0) by (nonlinear_arith)
            requires
                s[b] >= b'0',
                m >= 0,
        ;
    }
}

/// When the whole run fits, [`fraction_sum_spec`] is exactly `usec + frac_val`.
pub proof fn lemma_fraction_sum(s: Seq<u8>, b: int, end: int, m: int, usec: int)
    requires
        0 <= b <= end <= s.len(),
        0 <= usec,
        0 <= m,
        forall|i: int| b <= i < end ==> b'0' <= #[trigger] s[i] <= b'9',
        usec + frac_val(s, b, end, m) < u64::MAX,
    ensures
        fraction_sum_spec(s, b, end, m, usec) == Ok::<int, i32>(usec + frac_val(s, b, end, m)),
    decreases end - b,
{
    if b >= end || b < 0 || b >= s.len() {
    } else {
        assert(b'0' <= s[b] <= b'9');
        let k = (s[b] - b'0') * m;
        assert((s[b] - b'0') * m >= 0) by (nonlinear_arith)
            requires
                s[b] >= b'0',
                m >= 0,
        ;
        lemma_frac_val_nonneg(s, b + 1, end, m / 10);
        // k <= frac_val(s, b, end, m), so k fits and the recursion's input
        // usec + k still leaves the rest below u64::MAX.
        lemma_fraction_sum(s, b + 1, end, m / 10, usec + k);
    }
}

/// Ten to the `n`.
pub open spec fn pow10(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * pow10((n - 1) as nat)
    }
}

/// `pow10` is positive, so dividing it by ten undoes a step.
pub proof fn lemma_pow10_step(n: nat)
    ensures
        pow10(n) >= 1,
        n >= 1 ==> pow10(n) / 10 == pow10((n - 1) as nat),
{
    lemma_pow10_pos(n);
    if n >= 1 {
        assert(pow10(n) == 10 * pow10((n - 1) as nat));
        lemma_pow10_pos((n - 1) as nat);
    }
}

/// `pow10` is strictly increasing, hence injective.
pub proof fn lemma_pow10_strict(a: nat, b: nat)
    requires
        a < b,
    ensures
        pow10(a) < pow10(b),
    decreases b,
{
    lemma_pow10_pos(a);
    if a + 1 == b {
        assert(pow10(b) == 10 * pow10((b - 1) as nat));
    } else {
        lemma_pow10_strict(a, (b - 1) as nat);
        assert(pow10(b) == 10 * pow10((b - 1) as nat));
        lemma_pow10_pos((b - 1) as nat);
    }
}

/// `pow10` takes each exponent to a distinct value.
pub proof fn lemma_pow10_inj(a: nat, b: nat)
    requires
        pow10(a) == pow10(b),
    ensures
        a == b,
{
    if a < b {
        lemma_pow10_strict(a, b);
    } else if b < a {
        lemma_pow10_strict(b, a);
    }
}

proof fn lemma_pow10_pos(n: nat)
    ensures
        pow10(n) >= 1,
    decreases n,
{
    if n == 0 {
    } else {
        lemma_pow10_pos((n - 1) as nat);
    }
}

/// A number's leading digit is worth its place value: the standard way to
/// peel the first digit off `digits_value()`.
pub proof fn lemma_digits_value_front(s: Seq<u8>, b: int, end: int)
    requires
        0 <= b < end <= s.len(),
    ensures
        digits_value(s, b, end, 10) == digit_spec(s[b]) * pow10((end - 1 - b) as nat) + digits_value(
            s,
            b + 1,
            end,
            10,
        ),
    decreases end - b,
{
    if end - b == 1 {
        assert(digits_value(s, b, b, 10) == 0);
        assert(digits_value(s, b + 1, end, 10) == 0);
        assert(pow10(0) == 1);
    } else {
        lemma_digits_value_front(s, b, end - 1);
        lemma_pow10_step((end - 1 - b) as nat);
        // digits_value(s, b, end, 10) == digits_value(s, b, end-1, 10) * 10 + digit(s[end-1])
        assert(digit_spec(s[b]) * pow10((end - 1 - b) as nat) == digit_spec(s[b]) * (10 * pow10(
            (end - 2 - b) as nat,
        ))) by {
            assert(pow10((end - 1 - b) as nat) == 10 * pow10((end - 2 - b) as nat));
        }
        assert(digit_spec(s[b]) * (10 * pow10((end - 2 - b) as nat)) == (digit_spec(s[b]) * pow10(
            (end - 2 - b) as nat,
        )) * 10) by (nonlinear_arith);
        assert(digits_value(s, b, end, 10) == digits_value(s, b, end - 1, 10) * 10 + digit_spec(s[end - 1]));
        assert(digits_value(s, b + 1, end, 10) == digits_value(s, b + 1, end - 1, 10) * 10 + digit_spec(s[end - 1]));
    }
}

/// A run of digits read as a positional number (`frac_val` with the first
/// digit worth `10^(width-1)`) spells the same value as `digits_value()`.
pub proof fn lemma_frac_val_eq_digits_value(s: Seq<u8>, b: int, end: int)
    requires
        0 <= b <= end <= s.len(),
        forall|i: int| b <= i < end ==> b'0' <= #[trigger] s[i] <= b'9',
    ensures
        frac_val(s, b, end, pow10((end - 1 - b) as nat)) == digits_value(s, b, end, 10),
    decreases end - b,
{
    if b >= end {
        assert(digits_value(s, b, end, 10) == 0);
    } else {
        let n = (end - 1 - b) as nat;
        let m = pow10(n);
        lemma_pow10_step(n);
        lemma_frac_val_eq_digits_value(s, b + 1, end);
        lemma_digits_value_front(s, b, end);
        assert(b'0' <= s[b] <= b'9');
        assert(digit_spec(s[b]) == s[b] - b'0');
        // frac_val peels its first digit with weight m, recursing on m / 10.
        assert(frac_val(s, b, end, m) == (s[b] - b'0') * m + frac_val(s, b + 1, end, m / 10));
        if b + 1 < end {
            // n >= 1, so m / 10 == pow10(n - 1) == pow10((end - 1 - (b + 1)) as nat).
            assert(m / 10 == pow10((end - 1 - (b + 1)) as nat));
        } else {
            // The tail is empty: frac_val is 0 whatever the weight.
            assert(frac_val(s, b + 1, end, m / 10) == 0);
            assert(frac_val(s, b + 1, end, pow10((end - 1 - (b + 1)) as nat)) == 0);
        }
    }
}

/// The nine unit suffixes `format_timespan()` prints, each paired with the
/// microseconds it stands for: `y month w d h min s ms us`.
pub open spec fn valid_suffix(suf: Seq<u8>, mult: int) -> bool {
    (suf == seq![b'y'] && mult == USEC_PER_YEAR) || (suf == seq![b'm', b'o', b'n', b't', b'h']
        && mult == USEC_PER_MONTH) || (suf == seq![b'w'] && mult == USEC_PER_WEEK) || (suf == seq![
        b'd',
    ] && mult == USEC_PER_DAY) || (suf == seq![b'h'] && mult == USEC_PER_HOUR) || (suf == seq![
        b'm',
        b'i',
        b'n',
    ] && mult == USEC_PER_MINUTE) || (suf == seq![b's'] && mult == USEC_PER_SEC) || (suf == seq![
        b'm',
        b's',
    ] && mult == USEC_PER_MSEC) || (suf == seq![b'u', b's'] && mult == 1)
}

/// A literal whose byte `k` differs from the prefix actually present does not
/// match there.
proof fn lemma_no_match(s: Seq<u8>, p1: int, suf: Seq<u8>, lit: Seq<u8>, k: int)
    requires
        has_prefix(s, p1, suf),
        0 <= k < suf.len(),
        k < lit.len(),
        lit[k] != suf[k],
    ensures
        !has_prefix(s, p1, lit),
{
    if has_prefix(s, p1, lit) {
        assert(s[p1 + k] == lit[k]);
        assert(s[p1 + k] == suf[k]);
    }
}

/// A literal that extends `suf` by one or more letters does not match when a
/// blank or the end of the string follows `suf`.
proof fn lemma_no_extend(s: Seq<u8>, p1: int, suf: Seq<u8>, lit: Seq<u8>)
    requires
        has_prefix(s, p1, suf),
        p1 + suf.len() == s.len() || blank_spec(s[p1 + suf.len()]),
        suf.len() < lit.len(),
        forall|i: int| 0 <= i < suf.len() ==> lit[i] == suf[i],
        !blank_spec(lit[suf.len() as int]),
    ensures
        !has_prefix(s, p1, lit),
{
    if has_prefix(s, p1, lit) {
        assert(p1 + lit.len() <= s.len());
        assert(s[p1 + suf.len()] == lit[suf.len() as int]);
    }
}

/// `extract_multiplier()` reads one of the nine canonical suffixes back as the
/// unit it prints, when a blank or the end of the string follows it (so no
/// longer suffix can match). The default `unit` is never used.
pub proof fn lemma_multiplier_exact(s: Seq<u8>, p1: int, suf: Seq<u8>, mult: int, unit: int)
    requires
        valid_suffix(suf, mult),
        0 <= p1,
        p1 + suf.len() <= s.len(),
        has_prefix(s, p1, suf),
        p1 + suf.len() == s.len() || blank_spec(s[p1 + suf.len()]),
        unit > 0,
    ensures
        multiplier_spec(s, p1, unit) == (p1 + suf.len() as int, mult),
{
    // Make the first byte concrete; refute every earlier branch of the
    // chain; then the if-else resolves to this suffix.
    reveal(multiplier_spec);
    assert(s[p1] == suf[0]);
    if suf == seq![b's'] {
        lemma_no_extend(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's']);
        lemma_no_extend(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd']);
        lemma_no_extend(s, p1, suf, seq![b's', b'e', b'c']);
    } else if suf == seq![b'm', b'i', b'n'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_extend(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's']);
        lemma_no_extend(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e']);
    } else if suf == seq![b'm', b'o', b'n', b't', b'h'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 1);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 1);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 1);
        lemma_no_extend(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's']);
    } else if suf == seq![b'm', b's'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 1);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 1);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 1);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's'], 1);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h'], 1);
        lemma_no_match(s, p1, suf, seq![b'M'], 0);
        lemma_no_extend(s, p1, suf, seq![b'm', b's', b'e', b'c']);
    } else if suf == seq![b'h'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'M'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm'], 0);
        lemma_no_extend(s, p1, suf, seq![b'h', b'o', b'u', b'r', b's']);
        lemma_no_extend(s, p1, suf, seq![b'h', b'o', b'u', b'r']);
        lemma_no_extend(s, p1, suf, seq![b'h', b'r']);
    } else if suf == seq![b'd'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'M'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h'], 0);
        lemma_no_extend(s, p1, suf, seq![b'd', b'a', b'y', b's']);
        lemma_no_extend(s, p1, suf, seq![b'd', b'a', b'y']);
    } else if suf == seq![b'w'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'M'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'd', b'a', b'y', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'd', b'a', b'y'], 0);
        lemma_no_match(s, p1, suf, seq![b'd'], 0);
        lemma_no_extend(s, p1, suf, seq![b'w', b'e', b'e', b'k', b's']);
        lemma_no_extend(s, p1, suf, seq![b'w', b'e', b'e', b'k']);
    } else if suf == seq![b'y'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'M'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'd', b'a', b'y', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'd', b'a', b'y'], 0);
        lemma_no_match(s, p1, suf, seq![b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b'w', b'e', b'e', b'k', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'w', b'e', b'e', b'k'], 0);
        lemma_no_match(s, p1, suf, seq![b'w'], 0);
        lemma_no_extend(s, p1, suf, seq![b'y', b'e', b'a', b'r', b's']);
        lemma_no_extend(s, p1, suf, seq![b'y', b'e', b'a', b'r']);
    } else if suf == seq![b'u', b's'] {
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c', b'o', b'n', b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n', b'u', b't', b'e'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'i', b'n'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b'o', b'n', b't', b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'M'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's', b'e', b'c'], 0);
        lemma_no_match(s, p1, suf, seq![b'm', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'm'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'o', b'u', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'h'], 0);
        lemma_no_match(s, p1, suf, seq![b'd', b'a', b'y', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'd', b'a', b'y'], 0);
        lemma_no_match(s, p1, suf, seq![b'd'], 0);
        lemma_no_match(s, p1, suf, seq![b'w', b'e', b'e', b'k', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'w', b'e', b'e', b'k'], 0);
        lemma_no_match(s, p1, suf, seq![b'w'], 0);
        lemma_no_match(s, p1, suf, seq![b'y', b'e', b'a', b'r', b's'], 0);
        lemma_no_match(s, p1, suf, seq![b'y', b'e', b'a', b'r'], 0);
        lemma_no_match(s, p1, suf, seq![b'y'], 0);
        lemma_no_extend(s, p1, suf, seq![b'u', b's', b'e', b'c']);
    }
}

/// `skip_blank()` never moves backwards and never past the end.
pub proof fn lemma_skip_blank_bound(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= skip_blank(s, i) <= s.len(),
    decreases s.len() - i,
{
    if 0 <= i < s.len() && blank_spec(s[i]) {
        lemma_skip_blank_bound(s, i + 1);
    }
}

/// The digits of the whole-number part of a term: `a` printed in base ten.
pub open spec fn ipart(a: nat) -> Seq<u8> {
    digits_spec(a as int, 10)
}

/// The bytes one term of a time span prints as: the whole-number part, an
/// optional `.` and fraction digits, then the unit suffix.
pub open spec fn term_render(a: nat, frac: Seq<u8>, suf: Seq<u8>) -> Seq<u8> {
    ipart(a) + (if frac.len() > 0 {
        seq![b'.'] + frac
    } else {
        Seq::<u8>::empty()
    }) + suf
}

/// The microseconds one term is worth: `a` units plus the fraction.
pub open spec fn term_value(a: nat, frac: Seq<u8>, mult: int) -> int {
    a * mult + frac_val(frac, 0, frac.len() as int, mult / 10)
}

/// Every byte of a term is a digit, a `.`, or a letter of a suffix: in
/// particular never a blank, so a blank or the end of the string is enough to
/// tell one term from the next.
pub open spec fn wf_term(a: nat, frac: Seq<u8>, mult: int, suf: Seq<u8>) -> bool {
    &&& valid_suffix(suf, mult)
    &&& 1 <= a <= i64::MAX
    &&& a < u64::MAX as int / mult
    &&& (forall|i: int| 0 <= i < frac.len() ==> b'0' <= #[trigger] frac[i] <= b'9')
    &&& (frac.len() > 0 ==> mult / 10 == pow10((frac.len() - 1) as nat))
}

/// One term of [`terms_spec`]: when `s`, from the first non-blank at or after
/// `p`, holds a well-formed term `term_render(a, frac, suf)` and then a blank
/// or the end of the string, `terms_spec()` consumes it, adding its value, and
/// carries on from just after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_terms_step(
    s: Seq<u8>,
    p: int,
    a: nat,
    frac: Seq<u8>,
    mult: int,
    suf: Seq<u8>,
    usec: int,
    sth: bool,
    unit: int,
)
    requires
        0 <= p <= s.len(),
        wf_term(a, frac, mult, suf),
        unit > 0,
        0 <= usec,
        usec + term_value(a, frac, mult) < u64::MAX,
        ({
            let pd = skip_blank(s, p);
            let r = term_render(a, frac, suf);
            &&& pd + r.len() <= s.len()
            &&& s.subrange(pd, pd + r.len()) == r
            &&& (pd + r.len() == s.len() || blank_spec(s[pd + r.len()]))
        }),
    ensures
        ({
            let pd = skip_blank(s, p);
            let r = term_render(a, frac, suf);
            terms_spec(s, p, usec, sth, unit) == terms_spec(
                s,
                pd + r.len(),
                usec + term_value(a, frac, mult),
                true,
                unit,
            )
        }),
{
    let pd = skip_blank(s, p);
    let da = ipart(a);
    let r = term_render(a, frac, suf);
    let dot = frac.len() > 0;
    let la = da.len() as int;
    let flen = frac.len() as int;
    let suflen = suf.len() as int;
    let mid: Seq<u8> = if dot {
        seq![b'.'] + frac
    } else {
        Seq::<u8>::empty()
    };
    let midlen = if dot {
        1 + flen
    } else {
        0int
    };
    // Positions: integer digits [pd, pd+la); then the fraction (with its dot);
    // the suffix starts at p1 and ends at next.
    let e = pd + la;
    let p1 = pd + la + midlen;
    let next = p1 + suflen;
    // The whole-number part reads back as `a`, with no leading zero.
    lemma_digits_round_trip(a as int, 10);
    assert(la >= 1);
    assert(da[0] != b'0');
    assert(digit_spec(da[0]) < 10);
    assert(da[0] != b'-');
    assert(da[0] != b'.');
    assert(digits_value(da, 0, la, 10) == a);
    // `r == da + mid + suf`, `r.len() == la + midlen + suflen`.
    assert(r =~= da + mid + suf);
    assert(r.len() == la + midlen + suflen);
    assert(next == pd + r.len());
    // Each byte of `s` across the term equals the matching byte of `r`.
    lemma_skip_blank_bound(s, p);
    assert(pd + r.len() <= s.len());
    assert(0 <= pd);
    assert(s.subrange(pd, pd + r.len()) == r);
    assert forall|k: int| 0 <= k < r.len() implies s[pd + k] == r[k] by {
        assert(s.subrange(pd, pd + r.len())[k] == s[pd + k]);
    }
    // Segment equalities of `r`, then of `s`.
    assert(r.subrange(0, la) =~= da);
    assert(s.subrange(pd, e) =~= da) by {
        assert forall|k: int| 0 <= k < la implies s.subrange(pd, e)[k] == da[k] by {
            assert(s[pd + k] == r[k]);
            assert(r[k] == (da + mid + suf)[k]);
        }
    }
    assert(r.subrange(la + midlen, la + midlen + suflen) =~= suf);
    assert(s.subrange(p1, next) =~= suf) by {
        assert forall|k: int| 0 <= k < suflen implies s.subrange(p1, next)[k] == suf[k] by {
            assert(s[pd + (la + midlen + k)] == r[la + midlen + k]);
            assert(r[la + midlen + k] == (da + mid + suf)[la + midlen + k]);
        }
    }
    // `digit_spec` of the suffix's first letter and of `.` are ≥ 10.
    assert(valid_suffix(suf, mult));
    assert(digit_spec(suf[0]) >= 10);
    // The byte just past the integer digits: `.` when there is a fraction,
    // else the suffix's first letter — never another digit.
    if dot {
        assert(s[e] == r[la]);
        assert(r[la] == (da + mid + suf)[la]);
        assert((da + mid + suf)[la] == mid[0]);
        assert(mid[0] == b'.');
        assert(s[e] == b'.');
        // The fraction digits, at [e+1, p1).
        assert(frac =~= mid.subrange(1, 1 + flen));
        assert(s.subrange(e + 1, p1) =~= frac) by {
            assert forall|k: int| 0 <= k < flen implies s.subrange(e + 1, p1)[k] == frac[k] by {
                assert(s[pd + (la + 1 + k)] == r[la + 1 + k]);
                assert(r[la + 1 + k] == (da + mid + suf)[la + 1 + k]);
                assert((da + mid + suf)[la + 1 + k] == mid[1 + k]);
            }
        }
    } else {
        assert(s[e] == r[la]);
        assert(r[la] == (da + mid + suf)[la]);
        assert((da + mid + suf)[la] == suf[0]);
        assert(digit_spec(s[e]) >= 10);
    }
    // --- Now follow terms_spec through this one term. ---
    // skip_blank lands on the first digit.
    assert(skip_blank(s, p) == pd);
    assert(pd < s.len());
    assert(s[pd] == da[0]);
    // strtoll: no sign, base ten, digits [pd, e), value a.
    assert(scan_spec(s, pd, 10) == (pd, 10 as int, false)) by {
        assert(skip_space(s, pd) == pd);
    }
    assert(digits_end(s, pd, 10) == e) by {
        assert forall|j: int| pd <= j < e implies digit_spec(s[j]) < 10 by {
            assert(s.subrange(pd, e)[j - pd] == s[j]);
            assert(s.subrange(pd, e)[j - pd] == da[j - pd]);
        }
        assert(digit_spec(s[e]) >= 10) by {
            if dot {
                assert(s[e] == b'.');
            }
        }
        lemma_digits_end(s, pd, e, 10);
    }
    lemma_digits_value_part(s, pd, e, da, 10);
    assert(digits_value(s, pd, e, 10) == a);
    // The suffix is read back as `mult`, ending at `next`.
    assert(skip_blank(s, p1) == p1) by {
        assert(s[p1] == suf[0]);
        assert(!blank_spec(suf[0]));
    }
    assert(has_prefix(s, p1, suf)) by {
        assert forall|i: int| 0 <= i < suflen implies s[p1 + i] == suf[i] by {
            assert(s.subrange(p1, next)[i] == s[p1 + i]);
        }
    }
    lemma_multiplier_exact(s, p1, suf, mult, unit);
    assert(multiplier_spec(s, p1, unit) == (next, mult));
    // The term's value fits; neither parser guard trips.
    lemma_frac_val_nonneg(frac, 0, flen, mult / 10);
    assert(a * mult <= usec + term_value(a, frac, mult)) by {
        assert(frac_val(frac, 0, flen, mult / 10) >= 0);
    }
    assert(a < u64::MAX as int / mult);
    // The fraction, when present, adds exactly its value.
    if dot {
        // The fraction field is all digits.
        assert forall|j: int| e + 1 <= j < p1 implies b'0' <= #[trigger] s[j] <= b'9' by {
            assert(s.subrange(e + 1, p1)[j - (e + 1)] == s[j]);
            assert(s.subrange(e + 1, p1)[j - (e + 1)] == frac[j - (e + 1)]);
        }
        assert(digits_end(s, e + 1, 10) == p1) by {
            assert(digit_spec(s[p1]) >= 10) by {
                assert(s[p1] == suf[0]);
            }
            lemma_digits_end(s, e + 1, p1, 10);
        }
        // frac_val over s equals frac_val over `frac` (both are digits_value).
        assert(mult / 10 == pow10((flen - 1) as nat));
        assert(p1 - 1 - (e + 1) == flen - 1);
        assert((flen - 1) as nat == (p1 - 1 - (e + 1)) as nat);
        lemma_frac_val_eq_digits_value(s, e + 1, p1);
        lemma_frac_val_eq_digits_value(frac, 0, flen);
        lemma_digits_value_part(s, e + 1, p1, frac, 10);
        assert(frac_val(s, e + 1, p1, mult / 10) == frac_val(frac, 0, flen, mult / 10));
        assert((usec + a * mult) + frac_val(s, e + 1, p1, mult / 10) < u64::MAX);
        lemma_fraction_sum(s, e + 1, p1, mult / 10, usec + a * mult);
        assert(fraction_sum_spec(s, e + 1, p1, mult / 10, usec + a * mult) == Ok::<int, i32>(
            usec + term_value(a, frac, mult),
        ));
        assert(p1 != e + 1);
    } else {
        assert(frac_val(frac, 0, flen, mult / 10) == 0);
        assert(usec + a * mult == usec + term_value(a, frac, mult));
    }
    assert(p < next <= s.len());
    assert(terms_spec(s, p, usec, sth, unit) == terms_spec(
        s,
        next,
        usec + term_value(a, frac, mult),
        true,
        unit,
    ));
}

/// One term of a formatted time span: a whole number `a` of `mult`
/// microseconds each, an optional fraction, and the unit suffix.
pub struct FmtTerm {
    pub a: nat,
    pub frac: Seq<u8>,
    pub mult: int,
    pub suf: Seq<u8>,
}

/// The bytes a term prints as.
pub open spec fn trender(t: FmtTerm) -> Seq<u8> {
    term_render(t.a, t.frac, t.suf)
}

/// The microseconds a term is worth.
pub open spec fn tvalue(t: FmtTerm) -> int {
    term_value(t.a, t.frac, t.mult)
}

/// A term is well formed.
pub open spec fn twf(t: FmtTerm) -> bool {
    wf_term(t.a, t.frac, t.mult, t.suf)
}

/// The bytes a list of terms prints as, one blank between each.
pub open spec fn render_terms(ts: Seq<FmtTerm>) -> Seq<u8>
    decreases ts.len(),
{
    if ts.len() == 0 {
        Seq::<u8>::empty()
    } else if ts.len() == 1 {
        trender(ts[0])
    } else {
        trender(ts[0]) + seq![b' '] + render_terms(ts.subrange(1, ts.len() as int))
    }
}

/// The microseconds a list of terms is worth.
pub open spec fn value_terms(ts: Seq<FmtTerm>) -> int
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        tvalue(ts[0]) + value_terms(ts.subrange(1, ts.len() as int))
    }
}

/// Every term of the list is well formed.
pub open spec fn all_wf(ts: Seq<FmtTerm>) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> twf(#[trigger] ts[i])
}

/// A well-formed term is worth at least zero microseconds.
pub proof fn lemma_tvalue_nonneg(t: FmtTerm)
    requires
        twf(t),
    ensures
        tvalue(t) >= 0,
{
    lemma_frac_val_nonneg(t.frac, 0, t.frac.len() as int, t.mult / 10);
    assert(t.a * t.mult >= 0) by (nonlinear_arith)
        requires
            t.a >= 0,
            t.mult > 0,
    ;
}

/// A list of well-formed terms is worth at least zero microseconds.
pub proof fn lemma_value_terms_nonneg(ts: Seq<FmtTerm>)
    requires
        all_wf(ts),
    ensures
        value_terms(ts) >= 0,
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_tvalue_nonneg(ts[0]);
        assert(all_wf(ts.subrange(1, ts.len() as int))) by {
            assert forall|i: int| 0 <= i < ts.len() - 1 implies twf(
                #[trigger] ts.subrange(1, ts.len() as int)[i],
            ) by {
                assert(ts.subrange(1, ts.len() as int)[i] == ts[i + 1]);
            }
        }
        lemma_value_terms_nonneg(ts.subrange(1, ts.len() as int));
    }
}

/// [`terms_spec`] reads a whole list of well-formed terms, printed one blank
/// apart and filling the rest of `s`, back as the sum of their values. The
/// heart of the `format_timespan()` round trip.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_parse_terms(s: Seq<u8>, p: int, ts: Seq<FmtTerm>, usec: int, sth: bool, unit: int)
    requires
        0 <= p <= s.len(),
        unit > 0,
        0 <= usec,
        ts.len() >= 1,
        all_wf(ts),
        usec + value_terms(ts) < u64::MAX,
        ({
            let pd = skip_blank(s, p);
            &&& pd + render_terms(ts).len() == s.len()
            &&& s.subrange(pd, s.len() as int) == render_terms(ts)
        }),
    ensures
        terms_spec(s, p, usec, sth, unit) == Ok::<int, i32>(usec + value_terms(ts)),
    decreases ts.len(),
{
    lemma_skip_blank_bound(s, p);
    let pd = skip_blank(s, p);
    let t0 = ts[0];
    let r0 = trender(t0);
    let rt = render_terms(ts);
    lemma_value_terms_nonneg(ts);
    // ts[0] is well formed.
    assert(twf(t0));
    // `s` from `pd` is `r0` followed by the rest.
    assert(s.subrange(pd, pd + r0.len()) =~= r0) by {
        assert forall|k: int| 0 <= k < r0.len() implies s.subrange(pd, pd + r0.len())[k] == r0[k] by {
            assert(s.subrange(pd, s.len() as int)[k] == rt[k]);
            assert(rt[k] == r0[k]);
        }
    }
    let next = pd + r0.len();
    assert(value_terms(ts) == tvalue(t0) + value_terms(ts.subrange(1, ts.len() as int)));
    lemma_tvalue_nonneg(t0);
    if ts.len() == 1 {
        // Single term: it fills `s` to the end.
        assert(rt == r0);
        assert(next == s.len());
        assert(value_terms(ts.subrange(1, ts.len() as int)) == 0);
        assert(usec + tvalue(t0) < u64::MAX);
        lemma_terms_step(s, p, t0.a, t0.frac, t0.mult, t0.suf, usec, sth, unit);
        // terms_spec at the end returns the running total.
        assert(skip_blank(s, next) == next);
        assert(terms_spec(s, next, usec + tvalue(t0), true, unit) == Ok::<int, i32>(
            usec + tvalue(t0),
        ));
    } else {
        // More terms follow after one blank.
        let tail = ts.subrange(1, ts.len() as int);
        let tr = render_terms(tail);
        assert(rt =~= r0 + seq![b' '] + tr);
        // The blank after term 0, then term 1's first digit.
        assert(s[next] == b' ') by {
            assert(s.subrange(pd, s.len() as int)[r0.len() as int] == s[next]);
            assert(rt[r0.len() as int] == b' ');
        }
        assert(all_wf(tail)) by {
            assert forall|i: int| 0 <= i < tail.len() implies twf(#[trigger] tail[i]) by {
                assert(tail[i] == ts[i + 1]);
            }
        }
        lemma_value_terms_nonneg(tail);
        // The next term's first byte is a digit, so skip_blank clears exactly
        // the one blank.
        assert(s[next + 1] == tr[0]) by {
            assert(s.subrange(pd, s.len() as int)[r0.len() as int + 1] == s[next + 1]);
            assert(rt[r0.len() as int + 1] == tr[0]);
        }
        // tr[0] is term 1's first digit: nonzero, hence not a blank.
        assert(twf(tail[0]));
        lemma_digits_round_trip(tail[0].a as int, 10);
        let d1 = ipart(tail[0].a);
        assert(d1.len() >= 1 && d1[0] != b'0' && digit_spec(d1[0]) < 10);
        assert(trender(tail[0]).len() >= 1);
        assert(trender(tail[0])[0] == d1[0]);
        assert(render_terms(tail)[0] == trender(tail[0])[0]);
        assert(tr[0] == d1[0]);
        assert(b'1' <= s[next + 1] <= b'9');
        assert(!blank_spec(s[next + 1]));
        assert(next < s.len());
        assert(blank_spec(s[next]));
        assert(skip_blank(s, next) == skip_blank(s, next + 1));
        assert(skip_blank(s, next + 1) == next + 1);
        assert(skip_blank(s, next) == next + 1);
        // One step of terms_spec consumes term 0.
        lemma_terms_step(s, p, t0.a, t0.frac, t0.mult, t0.suf, usec, sth, unit);
        // The rest of `s` is the tail's rendering, filling to the end.
        assert(s.subrange(next + 1, s.len() as int) =~= tr) by {
            assert forall|k: int| 0 <= k < tr.len() implies s.subrange(next + 1, s.len() as int)[k]
                == tr[k] by {
                assert(s.subrange(pd, s.len() as int)[r0.len() as int + 1 + k] == s[next + 1 + k]);
                assert(rt[r0.len() as int + 1 + k] == tr[k]);
            }
        }
        assert(next + 1 + tr.len() == s.len());
        lemma_parse_terms(s, next, tail, usec + tvalue(t0), true, unit);
        assert(value_terms(ts) == tvalue(t0) + value_terms(tail));
    }
}

/// [`parse_time`]/[`parse_sec`] (through [`time_spec`]) read a rendered list of
/// well-formed terms back as the sum of their values. The default `unit` never
/// matters, since every term carries its own suffix. This is the parse side of
/// the `format_timespan()` round trip: whatever `format_timespan()` prints at
/// an accuracy of 0 is such a rendered term list.
pub proof fn lemma_time_spec_terms(s: Seq<u8>, ts: Seq<FmtTerm>, unit: int)
    requires
        unit > 0,
        ts.len() >= 1,
        all_wf(ts),
        value_terms(ts) < u64::MAX,
        s == render_terms(ts),
    ensures
        time_spec(s, unit) == Ok::<int, i32>(value_terms(ts)),
{
    // The string starts with a digit, so it is neither blank nor `infinity`.
    let t0 = ts[0];
    assert(twf(t0));
    lemma_digits_round_trip(t0.a as int, 10);
    let d0 = ipart(t0.a);
    assert(d0.len() >= 1 && d0[0] != b'0' && digit_spec(d0[0]) < 10);
    assert(trender(t0).len() >= 1 && trender(t0)[0] == d0[0]);
    assert(render_terms(ts)[0] == trender(t0)[0]);
    assert(s.len() >= 1 && b'1' <= s[0] <= b'9');
    assert(skip_blank(s, 0) == 0) by {
        assert(!blank_spec(s[0]));
    }
    assert(!has_prefix(s, 0, seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'])) by {
        if has_prefix(s, 0, seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y']) {
            assert(s[0] == b'i');
        }
    }
    lemma_value_terms_nonneg(ts);
    assert(s.subrange(0, s.len() as int) =~= s);
    assert(render_terms(ts).len() == s.len());
    lemma_parse_terms(s, 0, ts, 0, false, unit);
}

/// The value of a concatenation of term lists is the sum of their values.
pub proof fn lemma_value_terms_concat(a: Seq<FmtTerm>, b: Seq<FmtTerm>)
    ensures
        value_terms(a + b) == value_terms(a) + value_terms(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a.subrange(1, a.len() as int) + b);
        lemma_value_terms_concat(a.subrange(1, a.len() as int), b);
    }
}

/// `n` copies of the digit `0`.
pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| b'0')
}

/// The value of a run of digits does not change when zeros are put in front.
pub proof fn lemma_zeros_value(k: nat, d: Seq<u8>)
    ensures
        digits_value(zeros(k) + d, 0, (k + d.len()) as int, 10) == digits_value(d, 0, d.len() as int, 10),
    decreases k,
{
    if k == 0 {
        assert(zeros(0) + d =~= d);
    } else {
        let z = zeros(k) + d;
        assert(z[0] == b'0') by {
            assert(zeros(k)[0] == b'0');
        }
        lemma_digits_value_leading_zero(z, 0, (k + d.len()) as int, 10);
        assert(z.subrange(1, (k + d.len()) as int) =~= zeros((k - 1) as nat) + d);
        lemma_digits_value_part(z, 1, (k + d.len()) as int, zeros((k - 1) as nat) + d, 10);
        lemma_zeros_value((k - 1) as nat, d);
    }
}

/// `f`, printed as a fixed field of `w` digits, zero-padded on the left.
pub open spec fn frac_field(f: nat, w: nat) -> Seq<u8> {
    zeros((w - digits_spec(f as int, 10).len()) as nat) + digits_spec(f as int, 10)
}

/// A zero-padded field of `w` digits for `f < 10^w` is `w` digits long, is all
/// digits, and reads back as `f` under [`frac_val`] with first weight `10^(w-1)`.
pub proof fn lemma_frac_field(f: nat, w: nat)
    requires
        w >= 1,
        f < pow10(w),
    ensures
        frac_field(f, w).len() == w,
        forall|i: int| 0 <= i < w ==> b'0' <= #[trigger] frac_field(f, w)[i] <= b'9',
        frac_val(frac_field(f, w), 0, w as int, pow10((w - 1) as nat)) == f,
{
    lemma_digits_round_trip(f as int, 10);
    let d = digits_spec(f as int, 10);
    lemma_digits_spec_len_bound(f, w);
    let k = (w - d.len()) as nat;
    let field = frac_field(f, w);
    assert(field == zeros(k) + d);
    assert(field.len() == w);
    assert forall|i: int| 0 <= i < w implies b'0' <= #[trigger] field[i] <= b'9' by {
        if i < k {
            assert(field[i] == zeros(k)[i]);
            assert(zeros(k)[i] == b'0');
        } else {
            assert(field[i] == d[i - k]);
            assert(digit_spec(d[i - k]) < 10);
        }
    }
    // digits_value(field) == digits_value(d) == f.
    lemma_zeros_value(k, d);
    assert(digits_value(field, 0, w as int, 10) == digits_value(d, 0, d.len() as int, 10));
    assert(digits_value(field, 0, w as int, 10) == f);
    // frac_val with weight 10^(w-1) equals digits_value.
    lemma_frac_val_eq_digits_value(field, 0, w as int);
    assert((w - 1) as nat == (w as int - 1 - 0) as nat);
}

/// The decimal of `f < 10^w` is at most `w` digits (for `w >= 1`).
pub proof fn lemma_digits_spec_len_bound(f: nat, w: nat)
    requires
        w >= 1,
        f < pow10(w),
    ensures
        digits_spec(f as int, 10).len() <= w,
    decreases f,
{
    lemma_digits_round_trip(f as int, 10);
    if f < 10 {
        // A single digit.
        assert(digits_spec(f as int, 10).len() == 1);
    } else {
        // f >= 10 forces w >= 2, and f / 10 < 10^(w-1).
        assert(w >= 2) by {
            if w == 1 {
                assert(pow10(1) == 10);
            }
        }
        lemma_pow10_step(w);
        lemma_pow10_pos((w - 1) as nat);
        assert(f as int / 10 < pow10((w - 1) as nat));
        lemma_digits_spec_len_bound((f / 10) as nat, (w - 1) as nat);
        assert(digits_spec(f as int, 10) =~= digits_spec(f as int / 10, 10).push(
            digit_char_spec(f as int % 10),
        ));
    }
}

/// A whole-unit term `a × mult`, printed only when `a >= 1` (as
/// `format_timespan()` skips a unit with a zero count).
pub open spec fn big_term(a: nat, mult: int, suf: Seq<u8>) -> Seq<FmtTerm> {
    if a >= 1 {
        seq![FmtTerm { a, frac: Seq::<u8>::empty(), mult, suf }]
    } else {
        Seq::<FmtTerm>::empty()
    }
}

/// A whole-unit term is worth `a × mult`, whether printed or skipped.
pub proof fn lemma_big_value(a: nat, mult: int, suf: Seq<u8>)
    ensures
        value_terms(big_term(a, mult, suf)) == a * mult,
{
    if a >= 1 {
        let t = FmtTerm { a, frac: Seq::<u8>::empty(), mult, suf };
        assert(big_term(a, mult, suf) == seq![t]);
        assert(seq![t].subrange(1, 1) =~= Seq::<FmtTerm>::empty());
        assert(value_terms(Seq::<FmtTerm>::empty()) == 0);
        assert(frac_val(Seq::<u8>::empty(), 0, 0, mult / 10) == 0);
        assert(tvalue(t) == a * mult);
        assert(value_terms(seq![t]) == tvalue(t));
    } else {
        assert(a == 0);
        assert(value_terms(Seq::<FmtTerm>::empty()) == 0);
    }
}

/// The sub-minute remainder, as `format_timespan()` prints it at accuracy 0:
/// seconds with a six-digit fraction, else milliseconds with a three-digit
/// fraction, else microseconds; a zero fraction is omitted.
pub open spec fn sub_term(sub: nat) -> Seq<FmtTerm> {
    if sub >= USEC_PER_SEC as nat {
        let a = sub / USEC_PER_SEC as nat;
        let f = sub % USEC_PER_SEC as nat;
        seq![FmtTerm {
            a,
            frac: if f > 0 { frac_field(f, 6) } else { Seq::<u8>::empty() },
            mult: USEC_PER_SEC as int,
            suf: seq![b's'],
        }]
    } else if sub >= USEC_PER_MSEC as nat {
        let a = sub / USEC_PER_MSEC as nat;
        let f = sub % USEC_PER_MSEC as nat;
        seq![FmtTerm {
            a,
            frac: if f > 0 { frac_field(f, 3) } else { Seq::<u8>::empty() },
            mult: USEC_PER_MSEC as int,
            suf: seq![b'm', b's'],
        }]
    } else if sub >= 1 {
        seq![FmtTerm { a: sub, frac: Seq::<u8>::empty(), mult: 1, suf: seq![b'u', b's'] }]
    } else {
        Seq::<FmtTerm>::empty()
    }
}

/// The sub-minute remainder term is worth exactly `sub` microseconds.
pub proof fn lemma_sub_value(sub: nat)
    ensures
        value_terms(sub_term(sub)) == sub,
{
    assert(pow10(6) == 1000000) by (compute);
    assert(pow10(5) == 100000) by (compute);
    assert(pow10(3) == 1000) by (compute);
    assert(pow10(2) == 100) by (compute);
    if sub >= USEC_PER_SEC as nat {
        let a = sub / USEC_PER_SEC as nat;
        let f = sub % USEC_PER_SEC as nat;
        assert(a * (USEC_PER_SEC as int) + f == sub);
        let frac = if f > 0 {
            frac_field(f, 6)
        } else {
            Seq::<u8>::empty()
        };
        assert((USEC_PER_SEC as int) / 10 == pow10(5));
        if f > 0 {
            lemma_frac_field(f, 6);
            assert(frac.len() == 6);
            assert(frac_val(frac, 0, frac.len() as int, (USEC_PER_SEC as int) / 10) == f);
        } else {
            assert(frac_val(frac, 0, 0, (USEC_PER_SEC as int) / 10) == 0);
        }
        let term = sub_term(sub)[0];
        assert(term.frac == frac && term.a == a && term.mult == USEC_PER_SEC as int);
        assert(tvalue(term) == sub);
        assert(sub_term(sub).subrange(1, 1) =~= Seq::<FmtTerm>::empty());
        assert(value_terms(Seq::<FmtTerm>::empty()) == 0);
        assert(value_terms(sub_term(sub)) == tvalue(term));
    } else if sub >= USEC_PER_MSEC as nat {
        let a = sub / USEC_PER_MSEC as nat;
        let f = sub % USEC_PER_MSEC as nat;
        assert(a * (USEC_PER_MSEC as int) + f == sub);
        let frac = if f > 0 {
            frac_field(f, 3)
        } else {
            Seq::<u8>::empty()
        };
        assert((USEC_PER_MSEC as int) / 10 == pow10(2));
        if f > 0 {
            lemma_frac_field(f, 3);
            assert(frac.len() == 3);
            assert(frac_val(frac, 0, frac.len() as int, (USEC_PER_MSEC as int) / 10) == f);
        } else {
            assert(frac_val(frac, 0, 0, (USEC_PER_MSEC as int) / 10) == 0);
        }
        let term = sub_term(sub)[0];
        assert(term.frac == frac && term.a == a && term.mult == USEC_PER_MSEC as int);
        assert(tvalue(term) == sub);
        assert(sub_term(sub).subrange(1, 1) =~= Seq::<FmtTerm>::empty());
        assert(value_terms(Seq::<FmtTerm>::empty()) == 0);
        assert(value_terms(sub_term(sub)) == tvalue(term));
    } else if sub >= 1 {
        let term = sub_term(sub)[0];
        assert(term.a == sub && term.mult == 1 && term.frac == Seq::<u8>::empty());
        assert(frac_val(Seq::<u8>::empty(), 0, 0, 1int / 10) == 0);
        assert(tvalue(term) == sub);
        assert(sub_term(sub).subrange(1, 1) =~= Seq::<FmtTerm>::empty());
        assert(value_terms(Seq::<FmtTerm>::empty()) == 0);
        assert(value_terms(sub_term(sub)) == tvalue(term));
    } else {
        assert(sub == 0);
        assert(value_terms(Seq::<FmtTerm>::empty()) == 0);
    }
}

/// The term list `format_timespan()` prints for a finite `t > 0` at accuracy
/// 0: the place-value decomposition into years, months, weeks, days, hours,
/// minutes, and the sub-minute remainder, each unit skipped when its count is
/// zero.
pub open spec fn span_terms(t: nat) -> Seq<FmtTerm> {
    let y = t / USEC_PER_YEAR as nat;
    let r1 = t % USEC_PER_YEAR as nat;
    let mo = r1 / USEC_PER_MONTH as nat;
    let r2 = r1 % USEC_PER_MONTH as nat;
    let w = r2 / USEC_PER_WEEK as nat;
    let r3 = r2 % USEC_PER_WEEK as nat;
    let d = r3 / USEC_PER_DAY as nat;
    let r4 = r3 % USEC_PER_DAY as nat;
    let h = r4 / USEC_PER_HOUR as nat;
    let r5 = r4 % USEC_PER_HOUR as nat;
    let mi = r5 / USEC_PER_MINUTE as nat;
    let sub = r5 % USEC_PER_MINUTE as nat;
    big_term(y, USEC_PER_YEAR as int, seq![b'y']) + big_term(
        mo,
        USEC_PER_MONTH as int,
        seq![b'm', b'o', b'n', b't', b'h'],
    ) + big_term(w, USEC_PER_WEEK as int, seq![b'w']) + big_term(d, USEC_PER_DAY as int, seq![b'd'])
        + big_term(h, USEC_PER_HOUR as int, seq![b'h']) + big_term(
        mi,
        USEC_PER_MINUTE as int,
        seq![b'm', b'i', b'n'],
    ) + sub_term(sub)
}

/// The decomposition sums back to `t`: place value plus the sub-minute term.
pub proof fn lemma_span_value(t: nat)
    ensures
        value_terms(span_terms(t)) == t,
{
    let y = t / USEC_PER_YEAR as nat;
    let r1 = t % USEC_PER_YEAR as nat;
    let mo = r1 / USEC_PER_MONTH as nat;
    let r2 = r1 % USEC_PER_MONTH as nat;
    let w = r2 / USEC_PER_WEEK as nat;
    let r3 = r2 % USEC_PER_WEEK as nat;
    let d = r3 / USEC_PER_DAY as nat;
    let r4 = r3 % USEC_PER_DAY as nat;
    let h = r4 / USEC_PER_HOUR as nat;
    let r5 = r4 % USEC_PER_HOUR as nat;
    let mi = r5 / USEC_PER_MINUTE as nat;
    let sub = r5 % USEC_PER_MINUTE as nat;
    let by_ = big_term(y, USEC_PER_YEAR as int, seq![b'y']);
    let bmo = big_term(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h']);
    let bw = big_term(w, USEC_PER_WEEK as int, seq![b'w']);
    let bd = big_term(d, USEC_PER_DAY as int, seq![b'd']);
    let bh = big_term(h, USEC_PER_HOUR as int, seq![b'h']);
    let bmi = big_term(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n']);
    let st = sub_term(sub);
    let p2 = by_ + bmo;
    let p3 = p2 + bw;
    let p4 = p3 + bd;
    let p5 = p4 + bh;
    let p6 = p5 + bmi;
    assert(span_terms(t) == p6 + st);
    lemma_value_terms_concat(by_, bmo);
    lemma_value_terms_concat(p2, bw);
    lemma_value_terms_concat(p3, bd);
    lemma_value_terms_concat(p4, bh);
    lemma_value_terms_concat(p5, bmi);
    lemma_value_terms_concat(p6, st);
    lemma_big_value(y, USEC_PER_YEAR as int, seq![b'y']);
    lemma_big_value(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h']);
    lemma_big_value(w, USEC_PER_WEEK as int, seq![b'w']);
    lemma_big_value(d, USEC_PER_DAY as int, seq![b'd']);
    lemma_big_value(h, USEC_PER_HOUR as int, seq![b'h']);
    lemma_big_value(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n']);
    lemma_sub_value(sub);
    // Place value: each remainder splits into count × unit plus the next.
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t as int, USEC_PER_YEAR as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r1 as int, USEC_PER_MONTH as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r2 as int, USEC_PER_WEEK as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r3 as int, USEC_PER_DAY as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r4 as int, USEC_PER_HOUR as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r5 as int, USEC_PER_MINUTE as int);
    assert(t == y * (USEC_PER_YEAR as int) + r1);
    assert(r1 == mo * (USEC_PER_MONTH as int) + r2);
    assert(r2 == w * (USEC_PER_WEEK as int) + r3);
    assert(r3 == d * (USEC_PER_DAY as int) + r4);
    assert(r4 == h * (USEC_PER_HOUR as int) + r5);
    assert(r5 == mi * (USEC_PER_MINUTE as int) + sub);
}

/// Well-formedness carries over a concatenation of term lists.
pub proof fn lemma_all_wf_concat(a: Seq<FmtTerm>, b: Seq<FmtTerm>)
    requires
        all_wf(a),
        all_wf(b),
    ensures
        all_wf(a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies twf(#[trigger] (a + b)[i]) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// A count stays below `k` when the remainder it comes from is below `k × unit`.
pub proof fn lemma_count_small(rem: nat, unit: nat, k: nat)
    requires
        unit > 0,
        rem < k * unit,
    ensures
        rem / unit < k,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(rem as int, unit as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(rem as int, unit as int);
    assert((rem / unit) as int == (rem as int) / (unit as int));
    assert(rem / unit < k) by (nonlinear_arith)
        requires
            (rem as int) == (unit as int) * ((rem as int) / (unit as int)) + (rem as int) % (
            unit as int),
            (rem as int) % (unit as int) >= 0,
            rem < k * unit,
            unit > 0,
            (rem / unit) as int == (rem as int) / (unit as int),
    ;
}

/// A whole-unit term is well formed when its count fits the parser's bounds.
pub proof fn lemma_big_wf(a: nat, mult: int, suf: Seq<u8>)
    requires
        valid_suffix(suf, mult),
        a >= 1 ==> (a <= i64::MAX && a < u64::MAX as int / mult),
    ensures
        all_wf(big_term(a, mult, suf)),
{
    if a >= 1 {
        let t = FmtTerm { a, frac: Seq::<u8>::empty(), mult, suf };
        assert(big_term(a, mult, suf) == seq![t]);
        assert(twf(t));
    }
}

/// The sub-minute remainder term is always well formed.
pub proof fn lemma_sub_wf(sub: nat)
    requires
        sub < USEC_PER_MINUTE as nat,
    ensures
        all_wf(sub_term(sub)),
{
    assert(pow10(5) == 100000) by (compute);
    assert(pow10(2) == 100) by (compute);
    if sub >= USEC_PER_SEC as nat {
        let a = sub / USEC_PER_SEC as nat;
        let f = sub % USEC_PER_SEC as nat;
        lemma_count_small(sub, USEC_PER_SEC as nat, 60);
        assert(a < 60 && a >= 1);
        assert(a < u64::MAX as int / (USEC_PER_SEC as int)) by (compute);
        let frac = if f > 0 {
            frac_field(f, 6)
        } else {
            Seq::<u8>::empty()
        };
        if f > 0 {
            assert(f < pow10(6)) by (compute);
            lemma_frac_field(f, 6);
            assert((USEC_PER_SEC as int) / 10 == pow10((6 - 1) as nat));
        }
        let t = sub_term(sub)[0];
        assert(t.a == a && t.frac == frac && t.mult == USEC_PER_SEC as int && t.suf == seq![b's']);
        assert(twf(t));
        assert(sub_term(sub) == seq![t]);
    } else if sub >= USEC_PER_MSEC as nat {
        let a = sub / USEC_PER_MSEC as nat;
        let f = sub % USEC_PER_MSEC as nat;
        lemma_count_small(sub, USEC_PER_MSEC as nat, 1000);
        assert(a < 1000 && a >= 1);
        assert(a < u64::MAX as int / (USEC_PER_MSEC as int)) by (compute);
        let frac = if f > 0 {
            frac_field(f, 3)
        } else {
            Seq::<u8>::empty()
        };
        if f > 0 {
            assert(f < pow10(3)) by (compute);
            lemma_frac_field(f, 3);
            assert((USEC_PER_MSEC as int) / 10 == pow10((3 - 1) as nat));
        }
        let t = sub_term(sub)[0];
        assert(t.a == a && t.frac == frac && t.mult == USEC_PER_MSEC as int && t.suf == seq![
            b'm',
            b's',
        ]);
        assert(twf(t));
        assert(sub_term(sub) == seq![t]);
    } else if sub >= 1 {
        let t = sub_term(sub)[0];
        assert(sub < USEC_PER_MSEC as nat);
        assert(sub < u64::MAX as int / 1);
        assert(t.a == sub && t.mult == 1 && t.suf == seq![b'u', b's'] && t.frac
            == Seq::<u8>::empty());
        assert(twf(t));
        assert(sub_term(sub) == seq![t]);
    }
}

/// The largest `t` the round trip covers: `format_timespan()` prints the year
/// count straight, and [`parse_sec`] rejects a year count of
/// `u64::MAX / USEC_PER_YEAR` or more with `-ERANGE` — so the round trip holds
/// below that threshold and fails at it (see the module note).
pub open spec fn span_round_trip_max() -> int {
    (u64::MAX as int / USEC_PER_YEAR as int) * USEC_PER_YEAR as int
}

/// Under the year bound, every term of the decomposition is well formed.
pub proof fn lemma_span_wf(t: nat)
    requires
        (t as int) / (USEC_PER_YEAR as int) < (u64::MAX as int) / (USEC_PER_YEAR as int),
    ensures
        all_wf(span_terms(t)),
{
    let y = t / USEC_PER_YEAR as nat;
    let r1 = t % USEC_PER_YEAR as nat;
    let mo = r1 / USEC_PER_MONTH as nat;
    let r2 = r1 % USEC_PER_MONTH as nat;
    let w = r2 / USEC_PER_WEEK as nat;
    let r3 = r2 % USEC_PER_WEEK as nat;
    let d = r3 / USEC_PER_DAY as nat;
    let r4 = r3 % USEC_PER_DAY as nat;
    let h = r4 / USEC_PER_HOUR as nat;
    let r5 = r4 % USEC_PER_HOUR as nat;
    let mi = r5 / USEC_PER_MINUTE as nat;
    let sub = r5 % USEC_PER_MINUTE as nat;
    // Remainder bounds.
    vstd::arithmetic::div_mod::lemma_mod_bound(t as int, USEC_PER_YEAR as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r1 as int, USEC_PER_MONTH as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r2 as int, USEC_PER_WEEK as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r3 as int, USEC_PER_DAY as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r4 as int, USEC_PER_HOUR as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r5 as int, USEC_PER_MINUTE as int);
    // Each count is small; the year count is below the parser's threshold.
    assert((y as int) == (t as int) / (USEC_PER_YEAR as int));
    assert((u64::MAX as int) / (USEC_PER_YEAR as int) <= i64::MAX) by (compute);
    assert(USEC_PER_YEAR as nat <= 13 * (USEC_PER_MONTH as nat)) by (compute);
    assert(USEC_PER_MONTH as nat <= 5 * (USEC_PER_WEEK as nat)) by (compute);
    assert(USEC_PER_WEEK as nat <= 7 * (USEC_PER_DAY as nat)) by (compute);
    assert(USEC_PER_DAY as nat <= 24 * (USEC_PER_HOUR as nat)) by (compute);
    assert(USEC_PER_HOUR as nat <= 60 * (USEC_PER_MINUTE as nat)) by (compute);
    lemma_count_small(r1, USEC_PER_MONTH as nat, 13);
    lemma_count_small(r2, USEC_PER_WEEK as nat, 5);
    lemma_count_small(r3, USEC_PER_DAY as nat, 7);
    lemma_count_small(r4, USEC_PER_HOUR as nat, 24);
    lemma_count_small(r5, USEC_PER_MINUTE as nat, 60);
    assert(13 <= (u64::MAX as int) / (USEC_PER_MONTH as int)) by (compute);
    assert(5 <= (u64::MAX as int) / (USEC_PER_WEEK as int)) by (compute);
    assert(7 <= (u64::MAX as int) / (USEC_PER_DAY as int)) by (compute);
    assert(24 <= (u64::MAX as int) / (USEC_PER_HOUR as int)) by (compute);
    assert(60 <= (u64::MAX as int) / (USEC_PER_MINUTE as int)) by (compute);
    // Well-formedness of each part.
    lemma_big_wf(y, USEC_PER_YEAR as int, seq![b'y']);
    lemma_big_wf(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h']);
    lemma_big_wf(w, USEC_PER_WEEK as int, seq![b'w']);
    lemma_big_wf(d, USEC_PER_DAY as int, seq![b'd']);
    lemma_big_wf(h, USEC_PER_HOUR as int, seq![b'h']);
    lemma_big_wf(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n']);
    lemma_sub_wf(sub);
    // Compose.
    let by_ = big_term(y, USEC_PER_YEAR as int, seq![b'y']);
    let bmo = big_term(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h']);
    let bw = big_term(w, USEC_PER_WEEK as int, seq![b'w']);
    let bd = big_term(d, USEC_PER_DAY as int, seq![b'd']);
    let bh = big_term(h, USEC_PER_HOUR as int, seq![b'h']);
    let bmi = big_term(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n']);
    let st = sub_term(sub);
    lemma_all_wf_concat(by_, bmo);
    lemma_all_wf_concat(by_ + bmo, bw);
    lemma_all_wf_concat(by_ + bmo + bw, bd);
    lemma_all_wf_concat(by_ + bmo + bw + bd, bh);
    lemma_all_wf_concat(by_ + bmo + bw + bd + bh, bmi);
    lemma_all_wf_concat(by_ + bmo + bw + bd + bh + bmi, st);
    assert(span_terms(t) == by_ + bmo + bw + bd + bh + bmi + st);
}

/// What `format_timespan()` prints for a finite `t` at an accuracy of 0: `0`
/// for zero, `infinity` for `USEC_INFINITY`, else the term decomposition. This
/// is a declarative model of the output; linking it byte-for-byte to the
/// executable `timestamp::format_timespan` is a separate obligation.
pub open spec fn format_timespan_spec(t: nat) -> Seq<u8> {
    if t == 0 {
        seq![b'0']
    } else if t == u64::MAX as nat {
        seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y']
    } else {
        render_terms(span_terms(t))
    }
}

/// A whole-unit term renders to at most `k` digits plus the suffix.
pub proof fn lemma_render_big_len(a: nat, mult: int, suf: Seq<u8>, k: nat)
    requires
        k >= 1,
        a < pow10(k),
    ensures
        render_terms(big_term(a, mult, suf)).len() <= k + suf.len(),
{
    if a >= 1 {
        let t = FmtTerm { a, frac: Seq::<u8>::empty(), mult, suf };
        assert(big_term(a, mult, suf) == seq![t]);
        assert(render_terms(seq![t]) == trender(t));
        assert(trender(t) == ipart(a) + suf);
        lemma_digits_spec_len_bound(a, k);
    }
}

/// The sub-minute remainder renders to at most ten bytes.
pub proof fn lemma_render_sub_len(sub: nat)
    requires
        sub < USEC_PER_MINUTE as nat,
    ensures
        render_terms(sub_term(sub)).len() <= 10,
{
    assert(pow10(6) == 1000000) by (compute);
    assert(pow10(3) == 1000) by (compute);
    assert(pow10(2) == 100) by (compute);
    if sub >= USEC_PER_SEC as nat {
        let a = sub / USEC_PER_SEC as nat;
        let f = sub % USEC_PER_SEC as nat;
        lemma_count_small(sub, USEC_PER_SEC as nat, 60);
        assert(a < pow10(2));
        lemma_digits_spec_len_bound(a, 2);
        let frac = if f > 0 { frac_field(f, 6) } else { Seq::<u8>::empty() };
        let t = sub_term(sub)[0];
        assert(sub_term(sub) == seq![t]);
        assert(render_terms(seq![t]) == trender(t));
        assert(t.a == a && t.frac == frac && t.suf == seq![b's']);
        if f > 0 {
            assert(f < pow10(6)) by (compute);
            lemma_frac_field(f, 6);
            assert(frac.len() == 6);
        }
    } else if sub >= USEC_PER_MSEC as nat {
        let a = sub / USEC_PER_MSEC as nat;
        let f = sub % USEC_PER_MSEC as nat;
        lemma_count_small(sub, USEC_PER_MSEC as nat, 1000);
        assert(a < pow10(3));
        lemma_digits_spec_len_bound(a, 3);
        let frac = if f > 0 { frac_field(f, 3) } else { Seq::<u8>::empty() };
        let t = sub_term(sub)[0];
        assert(sub_term(sub) == seq![t]);
        assert(render_terms(seq![t]) == trender(t));
        assert(t.a == a && t.frac == frac && t.suf == seq![b'm', b's']);
        if f > 0 {
            assert(f < pow10(3)) by (compute);
            lemma_frac_field(f, 3);
            assert(frac.len() == 3);
        }
    } else if sub >= 1 {
        let t = sub_term(sub)[0];
        assert(sub < pow10(3));
        lemma_digits_spec_len_bound(sub, 3);
        assert(sub_term(sub) == seq![t]);
        assert(render_terms(seq![t]) == trender(t));
        assert(t.a == sub && t.frac == Seq::<u8>::empty() && t.suf == seq![b'u', b's']);
    }
}

/// `format_timespan()` at accuracy 0 renders to well under the 64-byte buffer:
/// the decomposition is at most 42 bytes for any finite `t`.
pub proof fn lemma_render_span_len(t: nat)
    requires
        t < u64::MAX as nat,
    ensures
        render_terms(span_terms(t)).len() <= 42,
{
    let y = t / USEC_PER_YEAR as nat;
    let r1 = t % USEC_PER_YEAR as nat;
    let mo = r1 / USEC_PER_MONTH as nat;
    let r2 = r1 % USEC_PER_MONTH as nat;
    let w = r2 / USEC_PER_WEEK as nat;
    let r3 = r2 % USEC_PER_WEEK as nat;
    let d = r3 / USEC_PER_DAY as nat;
    let r4 = r3 % USEC_PER_DAY as nat;
    let h = r4 / USEC_PER_HOUR as nat;
    let r5 = r4 % USEC_PER_HOUR as nat;
    let mi = r5 / USEC_PER_MINUTE as nat;
    let sub = r5 % USEC_PER_MINUTE as nat;
    vstd::arithmetic::div_mod::lemma_mod_bound(t as int, USEC_PER_YEAR as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r1 as int, USEC_PER_MONTH as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r2 as int, USEC_PER_WEEK as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r3 as int, USEC_PER_DAY as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r4 as int, USEC_PER_HOUR as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r5 as int, USEC_PER_MINUTE as int);
    // Count bounds, as digit caps.
    assert(y < pow10(6)) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(
            t as int,
            u64::MAX as int,
            USEC_PER_YEAR as int,
        );
        assert((u64::MAX as int) / (USEC_PER_YEAR as int) < 1000000) by (compute);
        assert(pow10(6) == 1000000) by (compute);
    }
    assert(USEC_PER_YEAR as nat <= 13 * (USEC_PER_MONTH as nat)) by (compute);
    assert(USEC_PER_MONTH as nat <= 5 * (USEC_PER_WEEK as nat)) by (compute);
    assert(USEC_PER_WEEK as nat <= 7 * (USEC_PER_DAY as nat)) by (compute);
    assert(USEC_PER_DAY as nat <= 24 * (USEC_PER_HOUR as nat)) by (compute);
    assert(USEC_PER_HOUR as nat <= 60 * (USEC_PER_MINUTE as nat)) by (compute);
    lemma_count_small(r1, USEC_PER_MONTH as nat, 13);
    lemma_count_small(r2, USEC_PER_WEEK as nat, 5);
    lemma_count_small(r3, USEC_PER_DAY as nat, 7);
    lemma_count_small(r4, USEC_PER_HOUR as nat, 24);
    lemma_count_small(r5, USEC_PER_MINUTE as nat, 60);
    assert(pow10(6) == 1000000 && pow10(2) == 100 && pow10(1) == 10) by (compute);
    assert(y < pow10(6));
    assert(mo < pow10(2));
    assert(w < pow10(1));
    assert(d < pow10(1));
    assert(h < pow10(2));
    assert(mi < pow10(2));
    let by_ = big_term(y, USEC_PER_YEAR as int, seq![b'y']);
    let bmo = big_term(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h']);
    let bw = big_term(w, USEC_PER_WEEK as int, seq![b'w']);
    let bd = big_term(d, USEC_PER_DAY as int, seq![b'd']);
    let bh = big_term(h, USEC_PER_HOUR as int, seq![b'h']);
    let bmi = big_term(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n']);
    let st = sub_term(sub);
    lemma_render_big_len(y, USEC_PER_YEAR as int, seq![b'y'], 6);
    lemma_render_big_len(mo, USEC_PER_MONTH as int, seq![b'm', b'o', b'n', b't', b'h'], 2);
    lemma_render_big_len(w, USEC_PER_WEEK as int, seq![b'w'], 1);
    lemma_render_big_len(d, USEC_PER_DAY as int, seq![b'd'], 1);
    lemma_render_big_len(h, USEC_PER_HOUR as int, seq![b'h'], 2);
    lemma_render_big_len(mi, USEC_PER_MINUTE as int, seq![b'm', b'i', b'n'], 2);
    lemma_render_sub_len(sub);
    // span_terms(t) == by_ + bmo + bw + bd + bh + bmi + st; fold the concat bound.
    assert(span_terms(t) == by_ + bmo + bw + bd + bh + bmi + st);
    lemma_render_len_concat(by_ + bmo + bw + bd + bh + bmi, st);
    lemma_render_len_concat(by_ + bmo + bw + bd + bh, bmi);
    lemma_render_len_concat(by_ + bmo + bw + bd, bh);
    lemma_render_len_concat(by_ + bmo + bw, bd);
    lemma_render_len_concat(by_ + bmo, bw);
    lemma_render_len_concat(by_, bmo);
}

/// The documented round trip, in the range where it holds: what
/// `format_timespan()` prints at accuracy 0 for `0 < t < u64::MAX/USEC_PER_YEAR
/// × USEC_PER_YEAR`, `parse_sec`/`parse_time` read back as exactly `t`
/// microseconds. (At or above that threshold the year count overflows the
/// parser; see the module note.)
pub proof fn lemma_format_timespan_round_trip(t: nat, unit: int)
    requires
        unit > 0,
        1 <= t,
        (t as int) / (USEC_PER_YEAR as int) < (u64::MAX as int) / (USEC_PER_YEAR as int),
    ensures
        time_spec(format_timespan_spec(t), unit) == Ok::<int, i32>(t as int),
{
    // t is below u64::MAX, so format_timespan_spec is the term rendering.
    assert(t < span_round_trip_max()) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t as int, USEC_PER_YEAR as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(t as int, USEC_PER_YEAR as int);
    }
    assert(span_round_trip_max() < u64::MAX as int) by (compute);
    assert(t != u64::MAX as nat);
    lemma_span_value(t);
    lemma_span_wf(t);
    // Non-empty: a zero-value list could not sum to t >= 1.
    assert(span_terms(t).len() >= 1) by {
        if span_terms(t).len() == 0 {
            assert(value_terms(span_terms(t)) == 0);
        }
    }
    lemma_time_spec_terms(render_terms(span_terms(t)), span_terms(t), unit);
    assert(format_timespan_spec(t) == render_terms(span_terms(t)));
}

// ===========================================================================
// The executable link: `timestamp::format_timespan(t, 0)` emits exactly
// `format_timespan_spec(t)`. These are the pure-sequence facts that proof
// uses; the loop invariant lives in `timestamp::format_timespan_buf`.
// ===========================================================================

/// Appending one term to a rendered list adds a space and the term's bytes
/// (no space before the first term).
pub proof fn lemma_render_terms_push(ts: Seq<FmtTerm>, x: FmtTerm)
    ensures
        render_terms(ts.push(x)) == (if ts.len() == 0 {
            trender(x)
        } else {
            render_terms(ts) + seq![b' '] + trender(x)
        }),
    decreases ts.len(),
{
    let p = ts.push(x);
    if ts.len() == 0 {
        assert(p =~= seq![x]);
        assert(render_terms(p) == trender(x));
    } else if ts.len() == 1 {
        assert(p.subrange(1, p.len() as int) =~= seq![x]);
        assert(render_terms(p.subrange(1, p.len() as int)) == trender(x));
        assert(p[0] == ts[0]);
        assert(render_terms(ts) == trender(ts[0]));
        assert(render_terms(p) =~= render_terms(ts) + seq![b' '] + trender(x));
    } else {
        let tail = ts.subrange(1, ts.len() as int);
        assert(p[0] == ts[0]);
        assert(p.subrange(1, p.len() as int) =~= tail.push(x));
        lemma_render_terms_push(tail, x);
        assert(render_terms(ts) == trender(ts[0]) + seq![b' '] + render_terms(tail));
        assert(render_terms(p) =~= render_terms(ts) + seq![b' '] + trender(x));
    }
}

/// Rendering a concatenation costs at most the two parts and one joining space.
pub proof fn lemma_render_len_concat(a: Seq<FmtTerm>, b: Seq<FmtTerm>)
    ensures
        render_terms(a + b).len() <= render_terms(a).len() + render_terms(b).len() + 1,
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        let at = a.subrange(1, a.len() as int);
        assert((a + b)[0] == a[0]);
        assert((a + b).subrange(1, (a + b).len() as int) =~= at + b);
        if (a + b).len() == 1 {
            assert(a.len() == 1 && b.len() == 0);
            assert(a + b =~= a);
        } else {
            lemma_render_len_concat(at, b);
            if a.len() == 1 {
                assert(at + b =~= b);
                assert(render_terms(a) == trender(a[0]));
                assert(render_terms(a + b) == trender(a[0]) + seq![b' '] + render_terms(b));
            } else {
                assert(render_terms(a) == trender(a[0]) + seq![b' '] + render_terms(at));
                assert(render_terms(a + b) == trender(a[0]) + seq![b' '] + render_terms(at + b));
            }
        }
    }
}

/// Rendering more terms only makes the string longer.
pub proof fn lemma_render_len_mono(a: Seq<FmtTerm>, b: Seq<FmtTerm>)
    ensures
        render_terms(a).len() <= render_terms(a + b).len(),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let at = a.subrange(1, a.len() as int);
        assert((a + b)[0] == a[0]);
        assert((a + b).subrange(1, (a + b).len() as int) =~= at + b);
        assert(a.len() >= 1);
        if a.len() == 1 {
            assert(render_terms(a) == trender(a[0]));
            assert((a + b).len() >= 2);
            assert(render_terms(a + b) == trender(a[0]) + seq![b' '] + render_terms(at + b));
        } else {
            assert(render_terms(a) == trender(a[0]) + seq![b' '] + render_terms(at));
            assert(render_terms(a + b) == trender(a[0]) + seq![b' '] + render_terms(at + b));
            lemma_render_len_mono(at, b);
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn booleans() {
        for s in ["1", "yes", "Y", "TRUE", "t", "On"] {
            assert_eq!(parse_boolean(s.as_bytes()), Some(true), "{s}");
        }
        for s in ["0", "no", "N", "false", "F", "oFF"] {
            assert_eq!(parse_boolean(s.as_bytes()), Some(false), "{s}");
        }
        for s in ["", "2", "yess", " yes", "garbage"] {
            assert_eq!(parse_boolean(s.as_bytes()), None, "{s}");
        }
    }

    /// From `test_parse_sec()` and `test_parse_time()` in upstream's
    /// `src/test/test-time-util.c`.
    #[test]
    fn time_spans() {
        let ok = |s: &str, v: u64| assert_eq!(parse_sec(s.as_bytes()), Ok(v), "{s}");
        ok("5s", 5 * USEC_PER_SEC);
        ok("5s500ms", 5 * USEC_PER_SEC + 500 * USEC_PER_MSEC);
        ok(" 5s 500ms  ", 5 * USEC_PER_SEC + 500 * USEC_PER_MSEC);
        ok(" 5.5s  ", 5 * USEC_PER_SEC + 500 * USEC_PER_MSEC);
        ok(" 5.5s 0.5ms ", 5 * USEC_PER_SEC + 500 * USEC_PER_MSEC + 500);
        ok(" .22s ", 220 * USEC_PER_MSEC);
        ok(" .50y ", USEC_PER_YEAR / 2);
        ok("2.5", 2500 * USEC_PER_MSEC);
        ok(".7", 700 * USEC_PER_MSEC);
        ok("23us", 23);
        ok("23\u{3bc}s", 23);
        ok("23\u{b5}s", 23);
        ok("infinity", USEC_INFINITY);
        ok(" infinity ", USEC_INFINITY);
        ok("+3.1s", 3 * USEC_PER_SEC + 100 * USEC_PER_MSEC);
        ok("3.1s.5", 3 * USEC_PER_SEC + 600 * USEC_PER_MSEC);
        ok("3.1 .5", 3 * USEC_PER_SEC + 600 * USEC_PER_MSEC);
        ok("3.1 sec .5 sec", 3 * USEC_PER_SEC + 600 * USEC_PER_MSEC);
        ok("3.1 sec 1.2 sec", 4 * USEC_PER_SEC + 300 * USEC_PER_MSEC);
        ok("1min 30s", 90 * USEC_PER_SEC);
        ok("1M", USEC_PER_MONTH);
        // strtoll() skips more kinds of white space than parse_time() does.
        ok("\u{b}5", 5 * USEC_PER_SEC);
        let bad = |s: &str, e: i32| assert_eq!(parse_sec(s.as_bytes()), Err(e), "{s}");
        for s in [
            " xyz ", "", " . ", " 5. ", ".s ", " infinity .7", ".3 infinity", "3.+1", "3. 1", "3.s", "12.34.56",
            "12..34", "..1234", "1234..", "1.+1s", "3.sec", "3.hoge",
        ] {
            bad(s, EINVAL);
        }
        for s in ["-5s", "-0.3s", "-0.0s", "-0.-0s", "0.-0s", "3.-0s", "3.-0", "-0", "1111111111111y", "\u{b}-5"] {
            let want = if s == "0.-0s" || s == "3.-0s" || s == "3.-0" { EINVAL } else { ERANGE };
            bad(s, want);
        }
        assert_eq!(parse_time(b"5", 1), Ok(5));
        assert_eq!(parse_time(b"5", USEC_PER_MSEC), Ok(5000));
        assert_eq!(parse_time(b"11111111111111y", 1), Err(ERANGE));
        assert_eq!(parse_time(b"1.1111111111111y", 1), Ok(35063999999997));
        assert_eq!(parse_sec_fix_0(b"0"), Ok(USEC_INFINITY));
        assert_eq!(parse_sec_fix_0(b"5s"), Ok(5 * USEC_PER_SEC));
    }

    /// From `test_parse_size_iec()` and `test_parse_size_si()` in upstream's
    /// `src/test/test-parse-util.c`.
    #[test]
    fn sizes() {
        let iec = |s: &str| parse_size(s.as_bytes(), true);
        let si = |s: &str| parse_size(s.as_bytes(), false);
        assert_eq!(iec("111"), Ok(111));
        assert_eq!(iec("111.4"), Ok(111));
        assert_eq!(iec(" 112 B"), Ok(112));
        assert_eq!(iec(" 112.6 B"), Ok(112));
        assert_eq!(iec("3.5 K"), Ok(3 * 1024 + 512));
        assert_eq!(iec("3. K"), Ok(3 * 1024));
        assert_eq!(iec("3.0 K"), Ok(3 * 1024));
        assert_eq!(iec("3. 0 K"), Err(EINVAL));
        assert_eq!(iec(" 4 M 11.5K"), Ok(4 * 1024 * 1024 + 11 * 1024 + 512));
        assert_eq!(iec("3B3.5G"), Err(EINVAL));
        assert_eq!(iec("3.5G3B"), Ok(3 * 1024 * 1024 * 1024 + 512 * 1024 * 1024 + 3));
        assert_eq!(iec("3.5G 4B"), Ok(3 * 1024 * 1024 * 1024 + 512 * 1024 * 1024 + 4));
        assert_eq!(iec("3B3G4T"), Err(EINVAL));
        assert_eq!(iec("4T3G3B"), Ok((4 * 1024 + 3) * 1024 * 1024 * 1024 + 3));
        assert_eq!(iec(" 4 T 3 G 3 B"), Ok((4 * 1024 + 3) * 1024 * 1024 * 1024 + 3));
        assert_eq!(iec("12P"), Ok(12 * 1024 * 1024 * 1024 * 1024 * 1024));
        assert_eq!(iec("12P12P"), Err(EINVAL));
        assert_eq!(iec("3E 2P"), Ok((3 * 1024 + 2) * 1024 * 1024 * 1024 * 1024 * 1024));
        assert_eq!(iec("12X"), Err(EINVAL));
        assert_eq!(iec("12.5X"), Err(EINVAL));
        assert_eq!(iec("12.5e3"), Err(EINVAL));
        assert_eq!(iec("1024E"), Err(ERANGE));
        assert_eq!(iec("-1"), Err(ERANGE));
        assert_eq!(iec("-1024E"), Err(ERANGE));
        assert_eq!(iec("-1024P"), Err(ERANGE));
        assert_eq!(iec("-10B 20K"), Err(ERANGE));
        assert_eq!(iec(""), Err(EINVAL));
        assert_eq!(si("111"), Ok(111));
        assert_eq!(si("3.5 K"), Ok(3500));
        assert_eq!(si(" 4 M 11.5K"), Ok(4_011_500));
        assert_eq!(si("3.5G3B"), Ok(3_500_000_003));
        assert_eq!(si("12P"), Ok(12_000_000_000_000_000));
        assert_eq!(si("1000E"), Err(ERANGE));
    }

    #[test]
    fn integers() {
        let none = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
        let u = |s: &str| safe_atou(s.as_bytes(), 0, &none, u32::MAX as u64);
        assert_eq!(u("12345"), Ok(12345));
        assert_eq!(u("  12345"), Ok(12345));
        assert_eq!(u("0x10"), Ok(16));
        assert_eq!(u("010"), Ok(8));
        assert_eq!(u("0o11"), Ok(9));
        assert_eq!(u("0b101"), Ok(5));
        assert_eq!(u("+0b101"), Err(EINVAL));
        assert_eq!(u("0b0b1"), Err(EINVAL));
        assert_eq!(u("+0o11"), Err(EINVAL));
        assert_eq!(u("0b +11"), Ok(3));
        assert_eq!(u("0b-1"), Err(ERANGE));
        assert_eq!(u("0b -1"), Err(ERANGE));
        assert_eq!(u("0b -0"), Ok(0));
        // Minus 2^64 - 1, in 64 bits.
        let ones = format!("0b -{}", "1".repeat(64));
        assert_eq!(u(&ones), Ok(1));
        assert_eq!(safe_atou(ones.as_bytes(), 0, &none, u64::MAX), Ok(1));
        assert_eq!(safe_atou(b"0b -1", 0, &none, u64::MAX), Ok(u64::MAX));
        assert_eq!(u("+7"), Ok(7));
        assert_eq!(u("-0"), Ok(0));
        assert_eq!(u("-1"), Err(ERANGE));
        assert_eq!(u("4294967296"), Err(ERANGE));
        assert_eq!(u("99999999999999999999999"), Err(ERANGE));
        assert_eq!(u("junk"), Err(EINVAL));
        assert_eq!(u("123x"), Err(EINVAL));
        assert_eq!(u("12345 "), Err(EINVAL));
        assert_eq!(u(""), Err(EINVAL));
        assert_eq!(u("0x"), Err(EINVAL));
        let i = |s: &str| safe_atoi(s.as_bytes(), i32::MIN as i64, i32::MAX as i64);
        assert_eq!(i("-12345"), Ok(-12345));
        assert_eq!(i("  -12345"), Ok(-12345));
        assert_eq!(i("-0x10"), Ok(-16));
        assert_eq!(i("-0b1"), Err(EINVAL));
        assert_eq!(i("0b -11"), Ok(-3));
        assert_eq!(i(&ones), Err(ERANGE));
        assert_eq!(i("2147483648"), Err(ERANGE));
        assert_eq!(i("-2147483648"), Ok(-2147483648));
        assert_eq!(i("-99999999999999999999"), Err(ERANGE));
        assert_eq!(i("12 "), Err(EINVAL));
        assert_eq!(parse_mode(b"0644"), Ok(0o644));
        assert_eq!(parse_mode(b"644"), Ok(0o644));
        assert_eq!(parse_mode(b"7777"), Ok(0o7777));
        assert_eq!(parse_mode(b"17777"), Err(ERANGE));
        assert_eq!(parse_mode(b"+644"), Err(EINVAL));
        assert_eq!(parse_mode(b"-644"), Err(EINVAL));
        assert_eq!(parse_mode(b"8"), Err(EINVAL));
        assert_eq!(parse_mode(b""), Err(EINVAL));
    }

    #[test]
    fn exec_prefixes() {
        let p = exec_prefix(b"-@+/bin/true");
        assert!(p.ignore_failure && p.separate_argv0 && p.fully_privileged && !p.no_setuid);
        assert_eq!(p.len, 3);
        let p = exec_prefix(b"!!/bin/true");
        assert!(p.ambient_hack && !p.no_setuid);
        assert_eq!(p.len, 2);
        assert_eq!(exec_prefix(b"!!!/bin/true").len, 2);
        assert_eq!(exec_prefix(b"--/bin/true").len, 1);
        assert_eq!(exec_prefix(b"+!/bin/true").len, 1);
        assert_eq!(exec_prefix(b"|:@-").len, 4);
        assert_eq!(exec_separator(b"a ; b", 2), Separator::Semicolon);
        assert_eq!(exec_separator(b"a ;", 2), Separator::Semicolon);
        assert_eq!(exec_separator(b"a ;b", 2), Separator::No);
        assert_eq!(exec_separator(b"a \\; b", 2), Separator::Escaped);
        assert_eq!(exec_separator(b"a \\;b", 2), Separator::No);
        assert_eq!(condition_prefix(b"|!/x", false), (true, true, 2));
        assert_eq!(condition_prefix(b"| ! x", true), (true, true, 4));
        assert_eq!(condition_prefix(b"!|x", false), (false, true, 1));
    }
}
