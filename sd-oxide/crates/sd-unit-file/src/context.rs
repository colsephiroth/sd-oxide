// SPDX-License-Identifier: LGPL-2.1-or-later
//! The values of the settings of a unit's execution and control group
//! context, ported from systemd v263: what the text of one assignment
//! means, without the unit it is assigned to. `settings.rs` stores the
//! results and logs about what is refused.
//!
//! - lists of names that stand for bits: `secure_bits_from_string()` in
//!   `src/shared/securebits-util.c` ([`secure_bits_from_string`]) and
//!   `coredump_filter_mask_from_string()` in `src/shared/coredump-util.c`
//!   ([`coredump_filter_mask_from_string`]);
//! - words of a table, or a boolean or a number in their place:
//!   `src/basic/string-table.c` ([`lookup_with_boolean`],
//!   [`lookup_with_fallback`]), with the tables of log levels, log
//!   facilities, scheduling policies and mount propagation flags;
//! - the syslog priority, which two settings share ([`set_syslog_level`],
//!   [`set_syslog_facility`], [`format_syslog_parts`]);
//! - the weights of `src/shared/cgroup-setup.c` ([`cg_weight_parse`]);
//! - from `src/core/load-fragment.c` what `CPUQuota=`, `StateDirectoryQuota=`
//!   and `ManagedOOMMemoryPressureDurationSec=` take ([`cpu_quota_parse`],
//!   [`exec_quota_parse`], [`managed_oom_duration_parse`]), and the range
//!   `CPUSchedulingPolicy=` leaves to `CPUSchedulingPriority=`
//!   ([`sched_priority_range`], [`clamp_priority`]);
//! - the flags of `RefreshOnReload=` ([`refresh_on_reload_parse`],
//!   [`refresh_on_reload_to_strv`]), from `src/core/load-fragment.c` and
//!   `src/core/service.c`;
//! - whether a path is one with versions in it (`path_uses_vpick()` in
//!   `src/shared/vpick.c`, [`path_uses_vpick`]), whether a name is good for
//!   a log namespace (`log_namespace_name_valid()` in
//!   `src/basic/syslog-util.c`, [`log_namespace_name_valid`]), and whether
//!   the kernel has a personality ([`personality_is_known`]);
//! - the limits of a slice ([`concurrency_max_parse`]), the rules of
//!   `OOMRules=` ([`oom_rules_parse`]), and what `cg_mask_supported()` in
//!   `src/basic/cgroup-util.c` reads out of `/proc/1/cgroup` and
//!   `cgroup.controllers` ([`cgroup_root`], [`has_memory_controller`]).
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - a list of names gives exactly the bits of the names in it, whatever
//!   their order and however often they come ([`listed_flags`]), and
//!   nothing that is named in a coredump filter is missing from the mask
//!   ([`coredump_mask`]);
//! - setting the level of a syslog priority leaves the facility alone and
//!   the other way round (`lemma_syslog_priority`);
//! - what each parser takes lies within the bounds of the manual page: see
//!   the postconditions, and `docs/properties/context.md`.
//!
//! Not proved: that the tables hold upstream's words, and the rest of what
//! the functions return. The differential test
//! (`tests/settings_differential.rs`) compares the results with v263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::byte_char_slices,
    clippy::len_zero,
    clippy::collapsible_else_if,
    clippy::assign_op_pattern,
    clippy::redundant_static_lifetimes,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default
)]

use crate::cgroup::{mask_from_string, MASK_MEMORY};
#[cfg(verus_keep_ghost)]
use crate::cgroup::memory_name;
use crate::command::{filename_is_valid, NAME_MAX};
#[cfg(verus_keep_ghost)]
use crate::command::filename_is_valid_spec;
use crate::lexer;
use crate::name;
#[cfg(verus_keep_ghost)]
use crate::parse::plain_decimal;
use crate::parse::{self, AtoFlags, EINVAL, ERANGE, USEC_INFINITY, USEC_PER_SEC};
use crate::percent::{parse_permyriad, parse_permyriad_unbounded, scale_from_permyriad};
#[cfg(verus_keep_ghost)]
use crate::percent::{percent_text, spelled, INT_MAX};
use crate::words::{extract_at, ExtractError, NextWord, Opts};
#[cfg(verus_keep_ghost)]
use crate::words::{cursor, lemma_prepend, prepend, rest_spec, split_spec};
use sd_verified::ascii::starts_with;
use sd_verified::bytes::{bytes_eq, ends_with, find_first, find_word, to_vec};
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::index;
use sd_verified::num::{number, push_number};
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digits_spec, lemma_digits_value_nonneg};
use sd_verified::utf8::utf8_valid;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Why a value is refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// It cannot be read.
    Syntax,
    /// It can, but is not one the setting takes.
    Range,
}

const NO_FLAGS: AtoFlags = AtoFlags {
    refuse_plus_minus: false,
    refuse_leading_zero: false,
    refuse_leading_whitespace: false,
};

// ---------------------------------------------------------------------------
// Lists of names that stand for bits.
// ---------------------------------------------------------------------------
/// The flags of `extract_first_word()` for a list of names: none, or
/// `EXTRACT_UNQUOTE`.
pub open spec fn list_opts_spec(unquote: bool) -> Opts {
    Opts {
        relax: false,
        cunescape: false,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote,
        dont_coalesce_separators: false,
        retain_escape: false,
        retain_separators: false,
    }
}

fn list_opts(unquote: bool) -> (o: Opts)
    ensures
        o == list_opts_spec(unquote),
{
    Opts {
        relax: false,
        cunescape: false,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote,
        dont_coalesce_separators: false,
        retain_escape: false,
        retain_separators: false,
    }
}

/// The words of a list with blanks between them, or the error the first
/// one that cannot be read gives.
pub open spec fn list_words(s: Seq<u8>, unquote: bool) -> Result<Seq<Seq<u8>>, ExtractError> {
    split_spec(s, seq![b' ', b'\t', b'\n', b'\r'], list_opts_spec(unquote))
}

/// Bit `i` of `m` is set.
pub open spec fn has_bit(m: u64, i: int) -> bool {
    (m >> (i as u64)) & 1 == 1
}

proof fn lemma_or_bit(a: u64, b: u64, i: int)
    requires
        0 <= i < 64,
    ensures
        has_bit(a | b, i) == (has_bit(a, i) || has_bit(b, i)),
        !has_bit(0, i),
{
    let k = i as u64;
    assert(((a | b) >> k) & 1 == 1 <==> ((a >> k) & 1 == 1 || (b >> k) & 1 == 1)) by (bit_vector)
        requires
            k < 64,
    ;
    assert((0u64 >> k) & 1 == 0) by (bit_vector)
        requires
            k < 64,
    ;
}

proof fn lemma_one_bit(j: int, i: int)
    requires
        0 <= i < 64,
        0 <= j < 64,
    ensures
        has_bit(1u64 << (j as u64), i) == (i == j),
{
    let k = i as u64;
    let l = j as u64;
    assert(((1u64 << l) >> k) & 1 == 1 <==> k == l) by (bit_vector)
        requires
            k < 64,
            l < 64,
    ;
}

proof fn lemma_contains_push(s: Seq<Seq<u8>>, w: Seq<u8>, x: Seq<u8>)
    ensures
        s.push(w).contains(x) == (s.contains(x) || w == x),
{
    let t = s.push(w);
    if s.contains(x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(t[i] == x);
    }
    if w == x {
        assert(t[s.len() as int] == x);
    }
    if t.contains(x) {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
        if i < s.len() {
            assert(s[i] == x);
        }
    }
}

/// The bits of the entries of `table` that are `w`: one, as no name is
/// there twice, or none.
fn word_bits(table: &[&[u8]], w: &[u8]) -> (r: u64)
    requires
        table.len() < 32,
    ensures
        r < 1u64 << table.len(),
        r == 0 ==> forall|i: int| 0 <= i < table.len() ==> (#[trigger] table[i])@ != w@,
        forall|i: int| 0 <= i < table.len() ==> has_bit(r, i) == ((#[trigger] table[i])@ == w@),
{
    let mut r: u64 = 0;
    let mut i: usize = 0;
    let n = table.len();
    proof {
        assert(0u64 < 1u64 << 0u64) by (bit_vector);
        assert forall|j: int| 0 <= j < 64 implies !#[trigger] has_bit(r, j) by {
            lemma_or_bit(0, 0, j);
        }
    }
    while i < n
        invariant
            i <= n < 32,
            n == table.len(),
            r < 1u64 << i,
            forall|j: int| 0 <= j < i ==> has_bit(r, j) == ((#[trigger] table[j])@ == w@),
            forall|j: int| i <= j < 64 ==> !#[trigger] has_bit(r, j),
        decreases n - i,
    {
        let ghost old_r = r;
        let bit = if bytes_eq(table[i], w) {
            1u64 << (i as u64)
        } else {
            0
        };
        r = r | bit;
        proof {
            let k = i as u64;
            assert((old_r | bit) < 1u64 << add(k, 1)) by (bit_vector)
                requires
                    k < 32,
                    old_r < 1u64 << k,
                    bit == 0 || bit == 1u64 << k,
            ;
            assert forall|j: int| 0 <= j < 64 implies #[trigger] has_bit(r, j) == (has_bit(old_r, j) || (j == i
                && table[i as int]@ == w@)) by {
                lemma_or_bit(old_r, bit, j);
                lemma_one_bit(i as int, j);
            }
        }
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < n && r == 0 implies (#[trigger] table[j])@ != w@ by {
            lemma_or_bit(0, 0, j);
            assert(has_bit(r, j) == (table[j]@ == w@));
        }
    }
    r
}

/// `w` is a name of `table`.
pub open spec fn known(table: Seq<&[u8]>, w: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < table.len() && (#[trigger] table[i])@ == w
}

/// No two entries of a table of names are the same, so that a name stands
/// for one bit.
pub open spec fn distinct_names(table: Seq<&[u8]>) -> bool {
    forall|i: int, j: int|
        0 <= i < table.len() && 0 <= j < table.len() && i != j ==> (#[trigger] table[i])@ != (
        #[trigger] table[j])@
}

/// What a list of names says.
pub struct ListedFlags {
    /// Bit `i` for the `i`th name of the table.
    pub bits: u64,
    /// There was a word that is no name.
    pub unknown: bool,
    /// A word could not be read. The bits are those of the words before it.
    pub failed: bool,
}

/// The bits of the names of `table` that are in the list `s`.
pub fn listed_flags(s: &[u8], table: &[&[u8]], unquote: bool) -> (r: ListedFlags)
    requires
        table.len() < 32,
    ensures
        r.bits < 1u64 << table.len(),
        r.failed == list_words(s@, unquote) is Err,
        list_words(s@, unquote) matches Ok(words) ==> {
            &&& forall|i: int| 0 <= i < table.len() ==> has_bit(r.bits, i) == words.contains((#[trigger] table[i])@)
            &&& r.unknown == exists|k: int| 0 <= k < words.len() && !#[trigger] known(table@, words[k])
        },
{
    let seps = [b' ', b'\t', b'\n', b'\r'];
    let o = list_opts(unquote);
    let mut bits: u64 = 0;
    let mut unknown = false;
    let mut p: Option<usize> = Some(0);
    let ghost mut done: Seq<Seq<u8>> = Seq::empty();
    let ghost whole = list_words(s@, unquote);
    let ghost n = table.len();
    proof {
        assert(seps@ =~= seq![b' ', b'\t', b'\n', b'\r']);
        assert(s@.skip(0) =~= s@);
        lemma_prepend(done, Seq::empty(), whole);
        let k = n as u64;
        assert(0u64 < 1u64 << k) by (bit_vector)
            requires
                k < 32,
        ;
        assert forall|i: int| 0 <= i < n implies has_bit(bits, i) == done.contains((#[trigger] table[i])@) by {
            lemma_or_bit(0, 0, i);
        }
    }
    loop
        invariant
            p matches Some(i) ==> i <= s.len(),
            n == table.len(),
            n < 32,
            o == list_opts_spec(unquote),
            seps@ == seq![b' ', b'\t', b'\n', b'\r'],
            whole == list_words(s@, unquote),
            whole == prepend(done, rest_spec(s@, cursor(p), seps@, o)),
            bits < 1u64 << n,
            forall|i: int| 0 <= i < n ==> has_bit(bits, i) == done.contains((#[trigger] table[i])@),
            unknown == exists|k: int| 0 <= k < done.len() && !#[trigger] known(table@, done[k]),
        decreases
            match p {
                Some(i) => s.len() - i + 1,
                None => 0,
            },
    {
        proof {
            lemma_prepend(done, Seq::empty(), whole);
        }
        let at = match p {
            Some(i) => i,
            None => return ListedFlags { bits, unknown, failed: false },
        };
        match extract_at(s, at, &seps, &o) {
            Err(_) => return ListedFlags { bits, unknown, failed: true },
            Ok(None) => return ListedFlags { bits, unknown, failed: false },
            Ok(Some(NextWord { word: w, next })) => {
                let b = word_bits(table, w.as_slice());
                let ghost old_bits = bits;
                let ghost old_done = done;
                bits = bits | b;
                proof {
                    lemma_prepend(done, w@, rest_spec(s@, cursor(next), seps@, o));
                    done = done.push(w@);
                    let k = n as u64;
                    assert((old_bits | b) < 1u64 << k) by (bit_vector)
                        requires
                            k < 32,
                            old_bits < 1u64 << k,
                            b < 1u64 << k,
                    ;
                    assert forall|i: int| 0 <= i < n implies has_bit(bits, i) == done.contains((#[trigger] table[i])@) by {
                        lemma_or_bit(old_bits, b, i);
                        lemma_contains_push(old_done, w@, table[i]@);
                    }
                    assert forall|k: int| 0 <= k < old_done.len() implies old_done[k] == #[trigger] done[k] by {}
                    assert(done[old_done.len() as int] == w@);
                    if b != 0 {
                        lemma_some_bit(b, n as int);
                        let i = choose|i: int| 0 <= i < n && #[trigger] has_bit(b, i);
                        assert(table[i]@ == w@);
                    }
                    assert(known(table@, w@) == (b != 0));
                    if unknown {
                        let k = choose|k: int| 0 <= k < old_done.len() && !#[trigger] known(table@, old_done[k]);
                        assert(!known(table@, done[k]));
                    }
                    if b == 0 {
                        assert(!known(table@, done[old_done.len() as int]));
                    }
                }
                if b == 0 {
                    unknown = true;
                }
                p = next;
            },
        }
    }
}

/// A number below 2^n that is not zero has a bit below `n`.
proof fn lemma_some_bit(b: u64, n: int)
    requires
        0 <= n < 32,
        b != 0,
        b < 1u64 << (n as u64),
    ensures
        exists|i: int| 0 <= i < n && #[trigger] has_bit(b, i),
    decreases n,
{
    let k = n as u64;
    if n == 0 {
        assert(1u64 << 0u64 == 1) by (bit_vector);
    } else if has_bit(b, n - 1) {
    } else {
        let l = (n - 1) as u64;
        assert(b < 1u64 << l) by (bit_vector)
            requires
                k < 32,
                l == sub(k, 1),
                k > 0,
                b < 1u64 << k,
                (b >> l) & 1 != 1,
        ;
        lemma_some_bit(b, n - 1);
    }
}

/// The names of the secure bits, by number (`linux/securebits.h`). No two
/// are the same: they have twelve distinct lengths.
fn secure_bits() -> (r: [&'static [u8]; 12])
    ensures
        r@.len() == 12,
        distinct_names(r@),
{
    let r: [&'static [u8]; 12] = [
        b"noroot",
        b"noroot-locked",
        b"no-setuid-fixup",
        b"no-setuid-fixup-locked",
        b"keep-caps",
        b"keep-caps-locked",
        b"no-cap-ambient-raise",
        b"no-cap-ambient-raise-locked",
        b"exec-restrict-file",
        b"exec-restrict-file-locked",
        b"exec-deny-interactive",
        b"exec-deny-interactive-locked",
    ];
    assert(r@[0]@.len() == 6);
    assert(r@[1]@.len() == 13);
    assert(r@[2]@.len() == 15);
    assert(r@[3]@.len() == 22);
    assert(r@[4]@.len() == 9);
    assert(r@[5]@.len() == 16);
    assert(r@[6]@.len() == 20);
    assert(r@[7]@.len() == 27);
    assert(r@[8]@.len() == 18);
    assert(r@[9]@.len() == 25);
    assert(r@[10]@.len() == 21);
    assert(r@[11]@.len() == 28);
    assert(distinct_names(r@));
    r
}

/// `secure_bits_from_string()`: the bits of the words it knows. Other
/// words are skipped, and a word that cannot be split off ends the list;
/// neither is an error.
// port: src/shared/securebits-util.c secure_bits_from_string tested=settings_differential
pub fn secure_bits_from_string(s: &[u8]) -> (r: i32)
    ensures
        0 <= r <= 0xfff,
{
    let f = listed_flags(s, &secure_bits(), true);
    assert(1u64 << 12u64 == 0x1000) by (bit_vector);
    f.bits as i32
}

/// The types of memory a coredump can have, by bit (`CoredumpFilter`).
fn coredump_filters() -> (r: [&'static [u8]; 9])
    ensures
        r@.len() == 9,
{
    [
        b"private-anonymous",
        b"shared-anonymous",
        b"private-file-backed",
        b"shared-file-backed",
        b"elf-headers",
        b"private-huge",
        b"shared-huge",
        b"private-dax",
        b"shared-dax",
    ]
}

/// `COREDUMP_FILTER_MASK_DEFAULT`
pub const COREDUMP_DEFAULT: u64 = 0x33;

/// `COREDUMP_FILTER_MASK_ALL`
pub const COREDUMP_ALL: u64 = 0xffff_ffff;

/// `mask` has every bit of `of`.
pub open spec fn covers(mask: u64, of: u64) -> bool {
    mask & of == of
}

/// What a mask of memory types must have in it for the words `words`: the
/// bit of each type that is named, all of them for `all`, and the kernel's
/// own choice for `default`.
pub open spec fn coredump_covers(mask: u64, words: Seq<Seq<u8>>, names: &[&[u8]]) -> bool {
    &&& forall|i: int|
        0 <= i < names.len() && names[i]@ != seq![b'a', b'l', b'l'] && names[i]@ != seq![
            b'd',
            b'e',
            b'f',
            b'a',
            b'u',
            b'l',
            b't',
        ] && words.contains((#[trigger] names[i])@) ==> has_bit(mask, i)
    &&& words.contains(seq![b'a', b'l', b'l']) ==> covers(mask, COREDUMP_ALL)
    &&& words.contains(seq![b'd', b'e', b'f', b'a', b'u', b'l', b't']) ==> covers(mask, COREDUMP_DEFAULT)
}

/// A single word `w` can set bit `i` of the mask: `all` sets every bit,
/// `default` the bits of its own mask, the name at index `i` its one bit,
/// and any other word is read as a number, which can carry any bit.
pub open spec fn coredump_word_sets(w: Seq<u8>, i: int, names: &[&[u8]]) -> bool {
    ||| w == seq![b'a', b'l', b'l']
    ||| (w == seq![b'd', b'e', b'f', b'a', b'u', b'l', b't'] && has_bit(COREDUMP_DEFAULT, i))
    ||| (0 <= i < names.len() && names[i]@ == w)
    ||| coredump_other(w, names)
}

/// A word that is neither `all`, `default`, nor a name of `names`: it is
/// taken as a number.
pub open spec fn coredump_other(w: Seq<u8>, names: &[&[u8]]) -> bool {
    &&& w != seq![b'a', b'l', b'l']
    &&& w != seq![b'd', b'e', b'f', b'a', b'u', b'l', b't']
    &&& !known(names@, w)
}

/// No bit of `mask` is set unless some word of `words` asked for it: the
/// soundness companion of `coredump_covers`.
pub open spec fn coredump_sound(mask: u64, words: Seq<Seq<u8>>, names: &[&[u8]]) -> bool {
    forall|i: int|
        0 <= i < 64 && #[trigger] has_bit(mask, i) ==> exists|k: int|
            0 <= k < words.len() && coredump_word_sets(#[trigger] words[k], i, names)
}

/// Adding the bits `b`, all of them set by the one word `w`, keeps the mask
/// sound: the old bits stay asked for by the words before `w`, and the new
/// ones are asked for by `w`.
proof fn lemma_coredump_sound_more(m: u64, b: u64, w: Seq<u8>, words: Seq<Seq<u8>>, names: &[&[u8]])
    requires
        coredump_sound(m, words, names),
        forall|i: int| 0 <= i < 64 && #[trigger] has_bit(b, i) ==> coredump_word_sets(w, i, names),
    ensures
        coredump_sound(m | b, words.push(w), names),
{
    let more = words.push(w);
    assert forall|i: int| 0 <= i < 64 && #[trigger] has_bit(m | b, i) implies exists|k: int|
        0 <= k < more.len() && coredump_word_sets(#[trigger] more[k], i, names) by {
        lemma_or_bit(m, b, i);
        if has_bit(m, i) {
            let k = choose|k: int| 0 <= k < words.len() && coredump_word_sets(words[k], i, names);
            assert(more[k] == words[k]);
            assert(coredump_word_sets(more[k], i, names));
        } else {
            assert(has_bit(b, i));
            assert(more[words.len() as int] == w);
            assert(coredump_word_sets(more[words.len() as int], i, names));
        }
    }
}

/// Bits that are added take nothing away.
proof fn lemma_coredump_more(m: u64, b: u64, words: Seq<Seq<u8>>, names: &[&[u8]])
    requires
        names.len() < 32,
        coredump_covers(m, words, names),
    ensures
        coredump_covers(m | b, words, names),
        coredump_covers(COREDUMP_ALL, words, names),
{
    assert forall|i: int| 0 <= i < names.len() implies has_bit(COREDUMP_ALL, i) && (has_bit(m, i) ==> has_bit(m | b, i))
        && (#[trigger] names[i])@ == names[i]@ by {
        lemma_or_bit(m, b, i);
        let k = i as u64;
        assert((0xffff_ffffu64 >> k) & 1 == 1) by (bit_vector)
            requires
                k < 32,
        ;
    }
    assert(m & 0xffff_ffff == 0xffff_ffff ==> (m | b) & 0xffff_ffff == 0xffff_ffff) by (bit_vector);
    assert(m & 0x33 == 0x33 ==> (m | b) & 0x33 == 0x33) by (bit_vector);
    assert(0xffff_ffffu64 & 0xffff_ffff == 0xffff_ffff) by (bit_vector);
    assert(0xffff_ffffu64 & 0x33 == 0x33) by (bit_vector);
}

/// `coredump_filter_mask_from_string()` with the names given: names,
/// `default`, `all`, and numbers in base 16.
pub fn coredump_mask(s: &[u8], names: &[&[u8]]) -> (r: Result<u64, i32>)
    requires
        names.len() < 32,
    ensures
        r matches Ok(m) ==> (list_words(s@, false) matches Ok(words) && coredump_covers(m, words, names)
            && coredump_sound(m, words, names)),
{
    let seps = [b' ', b'\t', b'\n', b'\r'];
    let o = list_opts(false);
    let all = [b'a', b'l', b'l'];
    let default = [b'd', b'e', b'f', b'a', b'u', b'l', b't'];
    let mut m: u64 = 0;
    let mut p: Option<usize> = Some(0);
    let ghost mut done: Seq<Seq<u8>> = Seq::empty();
    let ghost whole = list_words(s@, false);
    proof {
        assert(seps@ =~= seq![b' ', b'\t', b'\n', b'\r']);
        assert(all@ =~= seq![b'a', b'l', b'l']);
        assert(default@ =~= seq![b'd', b'e', b'f', b'a', b'u', b'l', b't']);
        assert(s@.skip(0) =~= s@);
        lemma_prepend(done, Seq::empty(), whole);
        assert forall|i: int| 0 <= i < 64 implies !#[trigger] has_bit(m, i) by {
            lemma_or_bit(0, 0, i);
        }
    }
    loop
        invariant
            p matches Some(i) ==> i <= s.len(),
            names.len() < 32,
            o == list_opts_spec(false),
            seps@ == seq![b' ', b'\t', b'\n', b'\r'],
            all@ == seq![b'a', b'l', b'l'],
            default@ == seq![b'd', b'e', b'f', b'a', b'u', b'l', b't'],
            whole == list_words(s@, false),
            whole == prepend(done, rest_spec(s@, cursor(p), seps@, o)),
            coredump_covers(m, done, names),
            coredump_sound(m, done, names),
        decreases
            match p {
                Some(i) => s.len() - i + 1,
                None => 0,
            },
    {
        proof {
            lemma_prepend(done, Seq::empty(), whole);
        }
        let at = match p {
            Some(i) => i,
            None => return Ok(m),
        };
        let found = match extract_at(s, at, &seps, &o) {
            Err(_) => return Err(EINVAL),
            Ok(None) => return Ok(m),
            Ok(Some(r)) => r,
        };
        let (w, next) = (found.word, found.next);
        let ghost old_m = m;
        let b: u64;
        let ghost is_all: bool;
        if bytes_eq(w.as_slice(), &default) {
            b = COREDUMP_DEFAULT;
            m = m | b;
            proof {
                is_all = false;
                assert forall|i: int|
                    0 <= i < 64 && has_bit(b, i) implies coredump_word_sets(w@, i, names) by {}
            }
        } else if bytes_eq(w.as_slice(), &all) {
            // What is there so far goes.
            b = COREDUMP_ALL;
            m = b;
            proof {
                is_all = true;
                assert forall|i: int|
                    0 <= i < 64 && has_bit(b, i) implies coredump_word_sets(w@, i, names) by {}
            }
        } else {
            let named = word_bits(names, w.as_slice());
            let ghost is_named = named != 0;
            b = if named != 0 {
                named
            } else {
                parse::safe_atou(w.as_slice(), 16, &NO_FLAGS, u64::MAX)?
            };
            m = m | b;
            proof {
                is_all = false;
                if is_named {
                    assert forall|i: int|
                        0 <= i < 64 && has_bit(b, i) implies coredump_word_sets(w@, i, names) by {
                        if i >= names.len() {
                            let ii = i as u64;
                            let k = names.len() as u64;
                            assert((b >> ii) & 1 == 0) by (bit_vector)
                                requires
                                    b < 1u64 << k,
                                    k <= ii,
                                    ii < 64,
                                    k < 32,
                            ;
                        }
                    }
                } else {
                    assert(!known(names@, w@));
                    assert(coredump_other(w@, names));
                    assert forall|i: int|
                        0 <= i < 64 && has_bit(b, i) implies coredump_word_sets(w@, i, names) by {}
                }
            }
        }
        proof {
            lemma_coredump_more(old_m, b, done, names);
            lemma_prepend(done, w@, rest_spec(s@, cursor(next), seps@, o));
            lemma_contains_push(done, w@, all@);
            lemma_contains_push(done, w@, default@);
            assert(0xffff_ffffu64 & 0xffff_ffff == 0xffff_ffff) by (bit_vector);
            assert((old_m | 0x33) & 0x33 == 0x33) by (bit_vector);
            assert forall|i: int|
                0 <= i < names.len() && names[i]@ != all@ && names[i]@ != default@ && done.push(w@).contains(
                    (#[trigger] names[i])@,
                ) implies has_bit(m, i) by {
                lemma_contains_push(done, w@, names[i]@);
                lemma_or_bit(old_m, b, i);
            }
            // Soundness: every bit of the new mask is asked for by a word.
            if is_all {
                assert(w@ == all@);
                assert forall|i: int|
                    0 <= i < 64 && #[trigger] has_bit(m, i) implies exists|k: int|
                        0 <= k < done.push(w@).len() && coredump_word_sets(
                            #[trigger] done.push(w@)[k],
                            i,
                            names,
                        ) by {
                    let k = done.len() as int;
                    assert(done.push(w@)[k] == w@);
                    assert(coredump_word_sets(w@, i, names));
                }
            } else {
                lemma_coredump_sound_more(old_m, b, w@, done, names);
            }
            done = done.push(w@);
        }
        p = next;
    }
}

/// `coredump_filter_mask_from_string()`
// port: src/shared/coredump-util.c coredump_filter_mask_from_string tested=settings_differential
pub fn coredump_filter_mask_from_string(s: &[u8]) -> Result<u64, i32> {
    coredump_mask(s, &coredump_filters())
}

/// The mask of a coredump filter in text: `0x` and the number in base 16.
pub fn format_mask(m: u64) -> (r: Vec<u8>)
    ensures
        r@ == seq![b'0', b'x'] + digits_spec(m as int, 16),
{
    let mut out: Vec<u8> = Vec::new();
    out.push(b'0');
    out.push(b'x');
    push_number(&mut out, m, 16);
    assert(out@ =~= seq![b'0', b'x'] + digits_spec(m as int, 16));
    out
}

// ---------------------------------------------------------------------------
// Words of a table.
// ---------------------------------------------------------------------------
/// `string_table_lookup_from_string_with_boolean()`: the entry of `table`
/// that is `s`, as an index. Where the setting takes a boolean, `yes` is the
/// entry a true one stands for and the first entry the one for a false one;
/// a boolean comes before the words.
// port: src/basic/string-table.c string_table_lookup_from_string_with_boolean tested=settings_differential
pub fn lookup_with_boolean(table: &[&[u8]], yes: Option<usize>, s: &[u8]) -> (r: Option<usize>)
    requires
        yes matches Some(y) ==> y < table.len(),
    ensures
        r matches Some(i) ==> i < table.len(),
        yes is None ==> (r is Some == exists|i: int| 0 <= i < table.len() && (#[trigger] table[i])@ == s@),
{
    if let Some(y) = yes {
        if let Some(b) = parse::parse_boolean(s) {
            return Some(if b {
                y
            } else {
                0
            });
        }
    }
    find_word(table, s)
}

/// `string_table_lookup_from_string_fallback()`: what a name of `table`
/// stands for, or else a number up to `max`.
// port: src/basic/string-table.c string_table_lookup_from_string_fallback tested=settings_differential
fn lookup_with_fallback(table: &[(&[u8], i32)], s: &[u8], max: i32) -> (r: Option<i32>)
    requires
        max >= 0,
        forall|i: int| 0 <= i < table.len() ==> 0 <= (#[trigger] table[i]).1 <= max,
    ensures
        r matches Some(v) ==> 0 <= v <= max,
{
    let mut i = 0;
    while i < table.len()
        invariant
            i <= table.len(),
            forall|i: int| 0 <= i < table.len() ==> 0 <= (#[trigger] table[i]).1 <= max,
        decreases table.len() - i,
    {
        if bytes_eq(table[i].0, s) {
            return Some(table[i].1);
        }
        i += 1;
    }
    match parse::safe_atou(s, 0, &NO_FLAGS, max as u64) {
        Ok(u) => Some(u as i32),
        Err(_) => None,
    }
}

/// `log_level_table`
fn log_levels() -> (r: [(&'static [u8], i32); 8])
    ensures
        r@.len() == 8,
        forall|i: int| 0 <= i < 8 ==> 0 <= (#[trigger] r@[i]).1 <= 7,
{
    [
        (b"emerg", 0),
        (b"alert", 1),
        (b"crit", 2),
        (b"err", 3),
        (b"warning", 4),
        (b"notice", 5),
        (b"info", 6),
        (b"debug", 7),
    ]
}

/// `log_facility_unshifted_table`
fn log_facilities() -> (r: [(&'static [u8], i32); 20])
    ensures
        r@.len() == 20,
        forall|i: int| 0 <= i < 20 ==> 0 <= (#[trigger] r@[i]).1 <= 127,
{
    [
        (b"kern", 0),
        (b"user", 1),
        (b"mail", 2),
        (b"daemon", 3),
        (b"auth", 4),
        (b"syslog", 5),
        (b"lpr", 6),
        (b"news", 7),
        (b"uucp", 8),
        (b"cron", 9),
        (b"authpriv", 10),
        (b"ftp", 11),
        (b"local0", 16),
        (b"local1", 17),
        (b"local2", 18),
        (b"local3", 19),
        (b"local4", 20),
        (b"local5", 21),
        (b"local6", 22),
        (b"local7", 23),
    ]
}

/// `sched_policy_table`, with the numbers of `<sched.h>`.
fn sched_policies() -> (r: [(&'static [u8], i32); 6])
    ensures
        r@.len() == 6,
        forall|i: int| 0 <= i < 6 ==> 0 <= (#[trigger] r@[i]).1 <= 7,
{
    [(b"other", 0), (b"fifo", 1), (b"rr", 2), (b"batch", 3), (b"idle", 5), (b"ext", 7)]
}

/// `log_level_from_string()`
pub fn log_level_from_string(s: &[u8]) -> (r: Option<i32>)
    ensures
        r matches Some(l) ==> 0 <= l <= 7,
{
    lookup_with_fallback(&log_levels(), s, 7)
}

/// `log_facility_unshifted_from_string()`
pub fn log_facility_from_string(s: &[u8]) -> (r: Option<i32>)
    ensures
        r matches Some(f) ==> 0 <= f <= 127,
{
    lookup_with_fallback(&log_facilities(), s, 127)
}

/// `sched_policy_from_string()`
pub fn sched_policy_from_string(s: &[u8]) -> (r: Option<i32>)
    ensures
        r matches Some(p) ==> 0 <= p,
{
    lookup_with_fallback(&sched_policies(), s, i32::MAX)
}

/// `mount_propagation_flag_from_string()`: whether `s` is one of the words
/// `mount_propagation_flag_to_string()` gives.
// port: src/basic/mountpoint-util.c mount_propagation_flag_from_string tested=settings_differential
pub fn mount_propagation_flag_is_valid(s: &[u8]) -> bool {
    let words: [&[u8]; 4] = [b"", b"shared", b"slave", b"private"];
    find_word(&words, s).is_some()
}

// ---------------------------------------------------------------------------
// The syslog priority: a level in the lowest three bits, a facility above.
// ---------------------------------------------------------------------------
/// `LOG_PRI()`
pub open spec fn level_of(priority: i32) -> i32 {
    priority & 7
}

/// `LOG_FAC()`
pub open spec fn facility_of(priority: i32) -> i32 {
    (priority & 0x3f8) >> 3
}

pub open spec fn set_level_spec(current: i32, level: i32) -> i32 {
    if current < 0 {
        level
    } else {
        (current & 0x3f8) | level
    }
}

pub open spec fn set_facility_spec(current: i32, facility: i32) -> i32 {
    (facility << 3) | (current & 7)
}

/// What `config_parse_log_level()` makes of the priority `current`: the
/// new level, with the facility there is. Below zero there is no priority
/// yet.
pub fn set_syslog_level(current: i32, level: i32) -> (r: i32)
    ensures
        r == set_level_spec(current, level),
{
    if current < 0 {
        level
    } else {
        (current & 0x3f8) | level
    }
}

/// What `config_parse_log_facility()` makes of it.
pub fn set_syslog_facility(current: i32, facility: i32) -> (r: i32)
    ensures
        0 <= facility <= 127 ==> r == set_facility_spec(current, facility),
{
    if facility < 0 || facility > 127 {
        // Never: log_facility_from_string() gives no such facility.
        return current;
    }
    (facility << 3) | (current & 7)
}

/// The level and the facility of a priority, in decimal digits.
pub fn format_syslog_parts(priority: i32) -> (r: (Vec<u8>, Vec<u8>))
    ensures
        r.0@ == digits_spec(level_of(priority) as int, 10),
        r.1@ == digits_spec(facility_of(priority) as int, 10),
{
    let level = priority & 7;
    let facility = (priority & 0x3f8) >> 3;
    assert(0 <= priority & 7 && 0 <= (priority & 0x3f8) >> 3) by (bit_vector);
    (number(level as u64, 10), number(facility as u64, 10))
}

/// The two halves of a priority do not disturb each other: after one is
/// set it reads as what it was set to, and the other as before.
pub proof fn lemma_syslog_priority(current: i32, level: i32, facility: i32)
    requires
        0 <= current,
        0 <= level <= 7,
        0 <= facility <= 127,
    ensures
        level_of(set_level_spec(current, level)) == level,
        facility_of(set_level_spec(current, level)) == facility_of(current),
        level_of(set_facility_spec(current, facility)) == level_of(current),
        facility_of(set_facility_spec(current, facility)) == facility,
        0 <= set_level_spec(current, level),
        0 <= set_facility_spec(current, facility),
{
    assert(((current & 0x3f8) | level) & 7 == level && ((((current & 0x3f8) | level) & 0x3f8) >> 3) == ((current
        & 0x3f8) >> 3) && 0 <= ((current & 0x3f8) | level)) by (bit_vector)
        requires
            0 <= current,
            0 <= level <= 7,
    ;
    assert(((facility << 3) | (current & 7)) & 7 == current & 7 && ((((facility << 3) | (current & 7)) & 0x3f8) >> 3)
        == facility && 0 <= ((facility << 3) | (current & 7))) by (bit_vector)
        requires
            0 <= current,
            0 <= facility <= 127,
    ;
}

// ---------------------------------------------------------------------------
// CPU scheduling.
// ---------------------------------------------------------------------------
/// The number at `s[from..]`, up to the first byte that is no digit, and
/// where that is. No digits are 0, and so are too many of them.
fn leading_number(s: &[u8], from: usize) -> (r: (u32, usize))
    requires
        from <= s.len(),
    ensures
        from <= r.1 <= s.len(),
{
    let mut v: u64 = 0;
    let mut i = from;
    while i < s.len() && s[i] >= b'0' && s[i] <= b'9'
        invariant
            from <= i <= s.len(),
            v <= 0x1_0000_0000,
        decreases s.len() - i,
    {
        v = v * 10 + (s[i] - b'0') as u64;
        if v > 0xffff_ffff {
            v = 0x1_0000_0000;
        }
        i += 1;
    }
    (if v > 0xffff_ffff {
        0
    } else {
        v as u32
    }, i)
}

/// The first two numbers of a kernel release such as `6.12.4-arch1`.
pub fn kernel_version(release: &[u8]) -> (u32, u32) {
    let (major, i) = leading_number(release, 0);
    if i >= release.len() {
        return (major, 0);
    }
    (major, leading_number(release, i + 1).0)
}

/// The priorities the kernel allows with a scheduling policy
/// (`sched_get_priority_min()` and `sched_get_priority_max()`), or `None`
/// for a policy it does not have. `SCHED_EXT` came with Linux 6.12.
pub fn sched_priority_range(policy: i32, release: &[u8]) -> (r: Option<(i32, i32)>)
    ensures
        r matches Some((min, max)) ==> 0 <= min <= max <= 99,
        // SCHED_FIFO and SCHED_RR, the real-time policies.
        policy == 1 || policy == 2 ==> r == Some((1i32, 99i32)),
        !(policy == 1 || policy == 2) ==> (r matches Some(range) ==> range == (0i32, 0i32)),
{
    if policy == 1 || policy == 2 {
        Some((1, 99))
    } else if policy == 0 || policy == 3 || policy == 5 || policy == 6 {
        Some((0, 0))
    } else if policy == 7 {
        let (major, minor) = kernel_version(release);
        if major > 6 || (major == 6 && minor >= 12) {
            Some((0, 0))
        } else {
            None
        }
    } else {
        None
    }
}

/// The priority a new policy leaves: the one there is, pulled into the
/// policy's range (`CLAMP()`). A policy without a range allows only 0.
pub fn clamp_priority(priority: i32, range: Option<(i32, i32)>) -> (r: i32)
    ensures
        range matches Some((min, max)) ==> (min <= max ==> min <= r <= max && (min <= priority <= max ==> r == priority)),
        range is None ==> r == 0,
{
    let (min, max) = match range {
        Some(r) => r,
        None => (0, 0),
    };
    if priority > max {
        max
    } else if priority < min {
        min
    } else {
        priority
    }
}

/// What `config_parse_exec_cpu_sched_prio()` takes: 0 to 99.
pub fn sched_priority_parse(s: &[u8]) -> (r: Result<i32, Refused>)
    ensures
        r matches Ok(p) ==> 0 <= p <= 99,
{
    match parse::safe_atoi(s, i32::MIN as i64, i32::MAX as i64) {
        Err(_) => Err(Refused::Syntax),
        Ok(i) => if i < 0 || i > 99 {
            Err(Refused::Range)
        } else {
            Ok(i as i32)
        },
    }
}

// ---------------------------------------------------------------------------
// Resource control.
// ---------------------------------------------------------------------------
/// `CGROUP_WEIGHT_INVALID`: no weight is set.
pub const WEIGHT_UNSET: u64 = u64::MAX;

/// `CGROUP_WEIGHT_IDLE`
pub const WEIGHT_IDLE: u64 = 0;

/// `cg_weight_parse()`, and `cg_cpu_weight_parse()` if `cpu`: 1 to 10000,
/// nothing for no weight, and for the CPU the word `idle`.
// port: src/shared/cgroup-setup.c cg_weight_parse tested=settings_differential
// port: src/shared/cgroup-setup.c cg_cpu_weight_parse tested=settings_differential
pub fn cg_weight_parse(s: &[u8], cpu: bool) -> (r: Result<u64, i32>)
    ensures
        r matches Ok(w) ==> {
            ||| 1 <= w <= 10000
            ||| w == WEIGHT_UNSET && s.len() == 0
            ||| w == WEIGHT_IDLE && cpu && s@ == seq![b'i', b'd', b'l', b'e']
        },
{
    let idle = [b'i', b'd', b'l', b'e'];
    assert(idle@ =~= seq![b'i', b'd', b'l', b'e']);
    if cpu && bytes_eq(s, &idle) {
        return Ok(WEIGHT_IDLE);
    }
    if s.len() == 0 {
        return Ok(WEIGHT_UNSET);
    }
    match parse::safe_atou(s, 0, &NO_FLAGS, u64::MAX) {
        Err(e) => Err(e),
        Ok(u) => if u < 1 || u > 10000 {
            Err(ERANGE)
        } else {
            Ok(u)
        },
    }
}

/// `config_parse_cpu_quota()` for a value that is not empty: the time on a
/// CPU per second, in microseconds, or `None` for what is no quota.
pub fn cpu_quota_parse(s: &[u8]) -> (r: Option<u64>)
    ensures
        r matches Some(u) ==> 100 <= u <= INT_MAX * 100,
        forall|n: Seq<u8>|
            plain_decimal(n) && 0 < spelled(n) && spelled(n) * 100 <= INT_MAX && s@ == #[trigger] percent_text(n) ==> r
                == Some((spelled(n) * 10_000) as u64),
{
    match parse_permyriad_unbounded(s) {
        Ok(parts) => if parts == 0 {
            None
        } else {
            Some(parts * USEC_PER_SEC / 10000)
        },
        Err(_) => None,
    }
}

/// `config_parse_managed_oom_mem_pressure_duration_sec()`: a time span from
/// a second up, or nothing for infinity, which stands for "not set" and
/// cannot be asked for.
pub fn managed_oom_duration_parse(s: &[u8]) -> (r: Result<u64, Refused>)
    ensures
        r matches Ok(u) ==> u >= USEC_PER_SEC && (u == USEC_INFINITY ==> s.len() == 0),
{
    if s.len() == 0 {
        return Ok(USEC_INFINITY);
    }
    match parse::parse_sec(s) {
        Err(_) => Err(Refused::Syntax),
        Ok(u) => if u < USEC_PER_SEC || u == USEC_INFINITY {
            Err(Refused::Range)
        } else {
            Ok(u)
        },
    }
}

/// What a `…DirectoryQuota=` asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExecQuota {
    /// No quota.
    Off,
    /// A part of the file system, on the scale from 0 to 2^32-1.
    Scale(u32),
    /// A size in bytes.
    Size(u64),
}

/// `config_parse_exec_quota()`: a part of the file system first, then a
/// size.
///
/// The largest size there is, `UINT64_MAX`, is the mark of "no size". A
/// quota of that size is therefore one by the scale, which was left at all
/// of the file system.
pub fn exec_quota_parse(s: &[u8]) -> (r: Result<ExecQuota, i32>)
    ensures
        r matches Ok(ExecQuota::Size(b)) ==> b < u64::MAX,
{
    let off = [b'o', b'f', b'f'];
    if s.len() == 0 || bytes_eq(s, &off) {
        return Ok(ExecQuota::Off);
    }
    match parse_permyriad(s) {
        Ok(parts) => Ok(ExecQuota::Scale(scale_from_permyriad(parts))),
        Err(_) => match parse::parse_size(s, true) {
            Ok(b) => if b == u64::MAX {
                Ok(ExecQuota::Scale(u32::MAX))
            } else {
                Ok(ExecQuota::Size(b))
            },
            Err(e) => Err(e),
        },
    }
}

// ---------------------------------------------------------------------------
// RefreshOnReload=
// ---------------------------------------------------------------------------
/// `_SERVICE_REFRESH_ON_RELOAD_ALL`: extensions (1) and credentials (2).
pub const REFRESH_ALL: u8 = 3;

/// `SERVICE_REFRESH_ON_RELOAD_DEFAULT`: extensions.
pub const REFRESH_DEFAULT: u8 = 1;

/// `service_refresh_on_reload_table`, in its order: a bit for each name.
/// The two names are not the same (ten letters against eleven).
fn refresh_names() -> (r: [&'static [u8]; 2])
    ensures
        r@.len() == 2,
        r@[0]@ == b"extensions"@,
        r@[1]@ == b"credentials"@,
        distinct_names(r@),
{
    let r: [&'static [u8]; 2] = [b"extensions", b"credentials"];
    assert(r@[0]@.len() == 10);
    assert(r@[1]@.len() == 11);
    assert(distinct_names(r@));
    r
}

/// `service_refresh_on_reload_from_string_many()`: the flags of a list
/// of names, `None` if one of them is not a name or the list has a
/// backslash at its end.
// port: src/core/service.c service_refresh_on_reload_from_string_many tested=settings_differential
// port: src/core/service.c service_refresh_on_reload_flag_from_string tested=settings_differential
fn refresh_on_reload_from_string_many(s: &[u8]) -> (r: Option<u8>)
    ensures
        r matches Some(f) ==> f <= REFRESH_ALL,
{
    let f = listed_flags(s, &refresh_names(), false);
    if f.failed || f.unknown {
        return None;
    }
    assert(1u64 << 2u64 == 4) by (bit_vector);
    Some(f.bits as u8)
}

/// The flags a list changes: those there are, or the default.
pub open spec fn refresh_before(current: Option<u8>) -> u8 {
    match current {
        Some(c) => c,
        None => REFRESH_DEFAULT,
    }
}

/// What `config_parse_service_refresh_on_reload()` makes of the flags
/// `current` for a value that is not empty. `current` is `None` as long as
/// nothing was assigned: a list with a `~` in front is then taken off the
/// default, and one without is all there is. `None` for a value that
/// cannot be read.
pub fn refresh_on_reload_parse(current: Option<u8>, s: &[u8]) -> (r: Option<u8>)
    ensures
        r matches Some(f) ==> {
            let had = refresh_before(current);
            let is_list = parse::parse_boolean_spec(s@) is None;
            let inverted = s.len() > 0 && s[0] == b'~';
            &&& had <= REFRESH_ALL ==> f <= REFRESH_ALL
            // "~" takes away and nothing else, a list adds and nothing else.
            &&& is_list && inverted ==> f & !had == 0
            &&& is_list && !inverted && current is Some ==> f & had == had
        },
        parse::parse_boolean_spec(s@) == Some(true) ==> r == Some(REFRESH_ALL),
        parse::parse_boolean_spec(s@) == Some(false) ==> r == Some(0u8),
{
    if let Some(b) = parse::parse_boolean(s) {
        return Some(if b {
            REFRESH_ALL
        } else {
            0
        });
    }
    let invert = s.len() > 0 && s[0] == b'~';
    let names = if invert {
        slice_subrange(s, 1, s.len())
    } else {
        s
    };
    let f = refresh_on_reload_from_string_many(names)?;
    let ghost had = refresh_before(current);
    assert(f <= 3 && had <= 3 ==> had & !f <= 3 && had | f <= 3) by (bit_vector);
    assert((had & !f) & !had == 0) by (bit_vector);
    assert((had | f) & had == had) by (bit_vector);
    Some(
        match (current, invert) {
            (None, true) => REFRESH_DEFAULT & !f,
            (None, false) => f,
            (Some(c), true) => c & !f,
            (Some(c), false) => c | f,
        },
    )
}

/// The name of bit `i` of the refresh flags: `extensions` (bit 0) and
/// `credentials` (bit 1).
pub open spec fn refresh_name(i: int) -> Seq<u8> {
    if i == 0 {
        b"extensions"@
    } else {
        b"credentials"@
    }
}

/// Reading back the names of a flag set recovers it: if a list of words
/// shows a name exactly when a flag `flags` has that bit (what
/// `refresh_on_reload_to_strv` does), and a reader turns the list into
/// `bits_read` by setting bit `i` exactly when the list shows that name
/// (what `listed_flags` does), then `bits_read` is `flags`.
proof fn lemma_refresh_roundtrip(flags: u8, bits_read: u8, words: Seq<Seq<u8>>)
    requires
        flags <= REFRESH_ALL,
        bits_read <= REFRESH_ALL,
        forall|i: int|
            0 <= i < 2 ==> #[trigger] has_bit(bits_read as u64, i) == words.contains(refresh_name(i)),
        forall|i: int| 0 <= i < 2 ==> words.contains(refresh_name(i)) == #[trigger] has_bit(flags as u64, i),
    ensures
        bits_read == flags,
{
    assert(has_bit(bits_read as u64, 0) == has_bit(flags as u64, 0));
    assert(has_bit(bits_read as u64, 1) == has_bit(flags as u64, 1));
    let x = bits_read as u64;
    let y = flags as u64;
    assert(x == y) by (bit_vector)
        requires
            x <= 3,
            y <= 3,
            ((x >> 0u64) & 1 == 1) == ((y >> 0u64) & 1 == 1),
            ((x >> 1u64) & 1 == 1) == ((y >> 1u64) & 1 == 1),
    ;
}

/// `service_refresh_on_reload_to_strv()`. It lists `extensions` exactly when
/// bit 0 is set and `credentials` exactly when bit 1 is set, and nothing
/// else; [`lemma_refresh_roundtrip`] shows these names read back as `flags`.
// port: src/core/service.c service_refresh_on_reload_to_strv tested=settings_differential
pub fn refresh_on_reload_to_strv(flags: u8) -> (r: Vec<Vec<u8>>)
    ensures
        r.len() <= 2,
        forall|i: int| 0 <= i < 2 ==> (exists|k: int| 0 <= k < r.len() && (#[trigger] r[k])@ == refresh_name(i))
            == #[trigger] has_bit(flags as u64, i),
        forall|k: int| 0 <= k < r.len() ==> ((#[trigger] r[k])@ == refresh_name(0) || r[k]@ == refresh_name(1)),
{
    let names = refresh_names();
    let mut out: Vec<Vec<u8>> = Vec::new();
    if flags & 1 != 0 {
        out.push(to_vec(names[0]));
    }
    if flags & 2 != 0 {
        out.push(to_vec(names[1]));
    }
    proof {
        assert((flags & 1 != 0) == has_bit(flags as u64, 0)) by (bit_vector);
        assert((flags & 2 != 0) == has_bit(flags as u64, 1)) by (bit_vector);
        assert(refresh_name(0) != refresh_name(1));
        if flags & 1 != 0 {
            assert(out[0]@ == refresh_name(0));
        }
        if flags & 2 != 0 {
            assert(out[out.len() - 1]@ == refresh_name(1));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Paths with versions.
// ---------------------------------------------------------------------------
/// `s` ends in `.v`.
pub open spec fn ends_in_v(s: Seq<u8>) -> bool {
    s.len() >= 2 && s[s.len() - 2] == b'.' && s[s.len() - 1] == b'v'
}

/// `s` has `___` in it.
pub open spec fn has_wildcard(s: Seq<u8>) -> bool {
    exists|i: int| 0 <= i && i + 3 <= s.len() && #[trigger] s[i] == b'_' && s[i + 1] == b'_' && s[i + 2] == b'_'
}

/// The last component of `p[..end]`, as where it starts and ends; slashes
/// after it are skipped. `(0, 0)` when there is none.
fn last_component(p: &[u8], end: usize) -> (r: (usize, usize))
    requires
        end <= p.len(),
    ensures
        r.0 <= r.1 <= end,
        forall|i: int| r.1 <= i < end ==> p[i] == b'/',
        forall|i: int| r.0 <= i < r.1 ==> p[i] != b'/',
        r.0 > 0 ==> p[r.0 - 1] == b'/',
        r.1 > 0 ==> r.0 < r.1,
{
    let mut e = end;
    while e > 0 && p[e - 1] == b'/'
        invariant
            e <= end <= p.len(),
            forall|i: int| e <= i < end ==> p[i] == b'/',
        decreases e,
    {
        e -= 1;
    }
    let mut b = e;
    while b > 0 && p[b - 1] != b'/'
        invariant
            b <= e <= p.len(),
            e > 0 ==> p[e - 1] != b'/',
            forall|i: int| b <= i < e ==> p[i] != b'/',
        decreases b,
    {
        b -= 1;
    }
    (b, e)
}

fn range_ends_in_v(p: &[u8], from: usize, end: usize) -> (r: bool)
    requires
        from <= end <= p.len(),
    ensures
        r == ends_in_v(p@.subrange(from as int, end as int)),
{
    end - from >= 2 && p[end - 2] == b'.' && p[end - 1] == b'v'
}

fn range_has_wildcard(p: &[u8], from: usize, end: usize) -> (r: bool)
    requires
        from <= end <= p.len(),
    ensures
        r == has_wildcard(p@.subrange(from as int, end as int)),
{
    let ghost name = p@.subrange(from as int, end as int);
    let mut i = from;
    while end - i >= 3
        invariant
            from <= i <= end <= p.len(),
            name == p@.subrange(from as int, end as int),
            forall|k: int|
                0 <= k < i - from ==> !(#[trigger] name[k] == b'_' && name[k + 1] == b'_' && name[k + 2] == b'_'),
        decreases end - i,
    {
        if p[i] == b'_' && p[i + 1] == b'_' && p[i + 2] == b'_' {
            assert(name[i - from] == b'_' && name[i - from + 1] == b'_' && name[i - from + 2] == b'_');
            return true;
        }
        i += 1;
    }
    false
}

/// `path_uses_vpick()` for a path that is absolute and normalized: its
/// last component ends in `.v`, or has `___` in it and sits in a
/// directory whose name ends in `.v`.
// port: src/shared/vpick.c path_uses_vpick partial
pub fn path_uses_vpick(path: &[u8]) -> (r: bool)
    ensures
        forall|dir: Seq<u8>, name: Seq<u8>|
            path@ == #[trigger] (dir.push(b'/') + name) && name.len() > 0 && !name.contains(b'/') && (dir.len() == 0
                || dir.last() != b'/') ==> r == (ends_in_v(name) || (has_wildcard(name) && ends_in_v(dir))),
{
    let (b, e) = last_component(path, path.len());
    let (pb, pe) = last_component(path, b);
    let r = range_ends_in_v(path, b, e) || (range_has_wildcard(path, b, e) && range_ends_in_v(path, pb, pe));
    proof {
        assert forall|dir: Seq<u8>, name: Seq<u8>|
            path@ == #[trigger] (dir.push(b'/') + name) && name.len() > 0 && !name.contains(b'/') && (dir.len() == 0
                || dir.last() != b'/') implies r == (ends_in_v(name) || (has_wildcard(name) && ends_in_v(dir))) by {
            let d = dir.len() as int;
            assert(path@[d] == b'/');
            assert forall|i: int| d < i < path.len() implies #[trigger] path@[i] != b'/' by {
                assert(path@[i] == name[i - d - 1]);
                assert(name.contains(name[i - d - 1]));
            }
            assert(path@[path.len() - 1] != b'/');
            assert(e == path.len());
            assert(b == d + 1) by {
                if b < d + 1 {
                    assert(path@[d] != b'/');
                }
                if b > d + 1 {
                    assert(path@[b - 1] != b'/');
                }
            }
            assert(path@.subrange(b as int, e as int) =~= name);
            assert forall|i: int| 0 <= i < d implies #[trigger] path@[i] == dir[i] by {}
            if d > 0 {
                assert(path@[d - 1] != b'/');
                assert(pe == d);
            } else {
                assert(pe == 0);
            }
            assert(ends_in_v(path@.subrange(pb as int, pe as int)) == ends_in_v(dir)) by {
                if ends_in_v(dir) && pb > d - 2 {
                    assert(pb == d - 1);
                    assert(path@[d - 2] == b'/');
                }
            }
        }
    }
    r
}

// ---------------------------------------------------------------------------
// LogNamespace= and Personality=
// ---------------------------------------------------------------------------
/// `LOG_NAMESPACE_MAX`: what is left of a file name after a machine ID
/// and a dot.
pub const LOG_NAMESPACE_MAX: usize = NAME_MAX - 32 - 1;

/// What may be in the name of a log namespace: what may be in the instance
/// of a unit's name, without the backslash.
pub open spec fn namespace_char(c: u8) -> bool {
    (b'a' <= c <= b'z') || (b'A' <= c <= b'Z') || (b'0' <= c <= b'9') || c == b':' || c == b'-' || c == b'_' || c
        == b'.' || c == b'@'
}

/// `log_namespace_name_valid()`: a file name without control characters,
/// backslashes, quotes or glob characters, short enough to follow a
/// machine ID, and good as the instance of a unit name.
// port: src/basic/syslog-util.c log_namespace_name_valid tested=settings_differential
pub fn log_namespace_name_valid(s: &[u8]) -> (r: bool)
    ensures
        r ==> {
            &&& 0 < s.len() <= LOG_NAMESPACE_MAX
            &&& forall|i: int| 0 <= i < s.len() ==> namespace_char(#[trigger] s[i])
            &&& filename_is_valid_spec(s@)
            &&& name::instance_valid_spec(s@)
        },
{
    filename_is_safe(s) && s.len() <= LOG_NAMESPACE_MAX && name::instance_is_valid_bytes(s)
}

/// The names `personality_from_string()` knows: that of the architecture
/// this was built for (`native_architecture()`, `PER_LINUX`) and of its
/// 32-bit companion (`ARCHITECTURE_SECONDARY`, `PER_LINUX32`), as
/// `architecture.h` pairs them. Nothing for an architecture that is not
/// listed here. The pair of each architecture is its own: the `ensures`
/// below names them all, and the build checks the one it is compiled for
/// (an empty companion where `architecture.h` gives none).
fn personalities() -> (r: (&'static [u8], &'static [u8]))
    ensures
        cfg!(target_arch = "x86_64") ==> (r.0@ == b"x86-64"@ && r.1@ == b"x86"@),
        cfg!(target_arch = "x86") ==> (r.0@ == b"x86"@ && r.1@ == b""@),
        cfg!(target_arch = "powerpc64") && cfg!(target_endian = "big") ==> (r.0@ == b"ppc64"@
            && r.1@ == b"ppc"@),
        cfg!(target_arch = "powerpc64") && cfg!(target_endian = "little") ==> (r.0@ == b"ppc64-le"@
            && r.1@ == b"ppc-le"@),
        cfg!(target_arch = "powerpc") && cfg!(target_endian = "big") ==> (r.0@ == b"ppc"@
            && r.1@ == b""@),
        cfg!(target_arch = "powerpc") && cfg!(target_endian = "little") ==> (r.0@ == b"ppc-le"@
            && r.1@ == b""@),
        cfg!(target_arch = "s390x") ==> (r.0@ == b"s390x"@ && r.1@ == b"s390"@),
        cfg!(target_arch = "aarch64") && cfg!(target_endian = "big") ==> (r.0@ == b"arm64-be"@
            && r.1@ == b""@),
        cfg!(target_arch = "aarch64") && cfg!(target_endian = "little") ==> (r.0@ == b"arm64"@
            && r.1@ == b"arm"@),
        cfg!(target_arch = "arm") && cfg!(target_endian = "big") ==> (r.0@ == b"arm-be"@
            && r.1@ == b""@),
        cfg!(target_arch = "arm") && cfg!(target_endian = "little") ==> (r.0@ == b"arm"@
            && r.1@ == b""@),
        cfg!(target_arch = "riscv64") ==> (r.0@ == b"riscv64"@ && r.1@ == b""@),
        cfg!(target_arch = "riscv32") ==> (r.0@ == b"riscv32"@ && r.1@ == b""@),
        cfg!(target_arch = "loongarch64") ==> (r.0@ == b"loongarch64"@ && r.1@ == b""@),
{
    let be = cfg!(target_endian = "big");
    if cfg!(target_arch = "x86_64") {
        (b"x86-64", b"x86")
    } else if cfg!(target_arch = "x86") {
        (b"x86", b"")
    } else if cfg!(target_arch = "powerpc64") {
        if be {
            (b"ppc64", b"ppc")
        } else {
            (b"ppc64-le", b"ppc-le")
        }
    } else if cfg!(target_arch = "powerpc") {
        if be {
            (b"ppc", b"")
        } else {
            (b"ppc-le", b"")
        }
    } else if cfg!(target_arch = "s390x") {
        (b"s390x", b"s390")
    } else if cfg!(target_arch = "aarch64") {
        if be {
            (b"arm64-be", b"")
        } else {
            (b"arm64", b"arm")
        }
    } else if cfg!(target_arch = "arm") {
        if be {
            (b"arm-be", b"")
        } else {
            (b"arm", b"")
        }
    } else if cfg!(target_arch = "riscv64") {
        (b"riscv64", b"")
    } else if cfg!(target_arch = "riscv32") {
        (b"riscv32", b"")
    } else if cfg!(target_arch = "loongarch64") {
        (b"loongarch64", b"")
    } else {
        (b"", b"")
    }
}

/// A name a build supports: it is not empty, and is the native personality
/// `a` or the companion `b`.
pub open spec fn supported(name: Seq<u8>, a: Seq<u8>, b: Seq<u8>) -> bool {
    name.len() > 0 && (name == a || name == b)
}

/// Whether `personality_from_string()` takes `name`. Every other name of an
/// architecture is refused, as an unknown word is. The name is kept as it
/// was written, which is what `personality_to_string()` makes of the two
/// again. The `ensures` pins the supported names per architecture: on
/// x86-64, `x86-64` and `x86` and no others, and so down the list.
// port: src/basic/process-util.c personality_from_string tested=settings_differential
pub fn personality_is_known(name: &[u8]) -> (r: bool)
    ensures
        r ==> name.len() > 0,
        cfg!(target_arch = "x86_64") ==> r == supported(name@, b"x86-64"@, b"x86"@),
        cfg!(target_arch = "x86") ==> r == supported(name@, b"x86"@, b""@),
        cfg!(target_arch = "powerpc64") && cfg!(target_endian = "big") ==> r == supported(
            name@,
            b"ppc64"@,
            b"ppc"@,
        ),
        cfg!(target_arch = "powerpc64") && cfg!(target_endian = "little") ==> r == supported(
            name@,
            b"ppc64-le"@,
            b"ppc-le"@,
        ),
        cfg!(target_arch = "powerpc") && cfg!(target_endian = "big") ==> r == supported(
            name@,
            b"ppc"@,
            b""@,
        ),
        cfg!(target_arch = "powerpc") && cfg!(target_endian = "little") ==> r == supported(
            name@,
            b"ppc-le"@,
            b""@,
        ),
        cfg!(target_arch = "s390x") ==> r == supported(name@, b"s390x"@, b"s390"@),
        cfg!(target_arch = "aarch64") && cfg!(target_endian = "big") ==> r == supported(
            name@,
            b"arm64-be"@,
            b""@,
        ),
        cfg!(target_arch = "aarch64") && cfg!(target_endian = "little") ==> r == supported(
            name@,
            b"arm64"@,
            b"arm"@,
        ),
        cfg!(target_arch = "arm") && cfg!(target_endian = "big") ==> r == supported(
            name@,
            b"arm-be"@,
            b""@,
        ),
        cfg!(target_arch = "arm") && cfg!(target_endian = "little") ==> r == supported(
            name@,
            b"arm"@,
            b""@,
        ),
        cfg!(target_arch = "riscv64") ==> r == supported(name@, b"riscv64"@, b""@),
        cfg!(target_arch = "riscv32") ==> r == supported(name@, b"riscv32"@, b""@),
        cfg!(target_arch = "loongarch64") ==> r == supported(name@, b"loongarch64"@, b""@),
{
    let (native, secondary) = personalities();
    name.len() > 0 && (bytes_eq(name, native) || bytes_eq(name, secondary))
}

// ---------------------------------------------------------------------------
// Slices, and the managed OOM settings.
// ---------------------------------------------------------------------------
/// What `config_parse_concurrency_max()` takes: a number, or nothing or
/// `infinity` for no limit, which is kept as the largest number.
pub fn concurrency_max_parse(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        s.len() == 0 || s@ == seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'] ==> r == Ok::<u32, i32>(u32::MAX),
        plain_decimal(s@) ==> r == if spelled(s@) <= u32::MAX {
            Ok(spelled(s@) as u32)
        } else {
            Err(ERANGE)
        },
{
    let infinity = [b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y'];
    proof {
        assert(infinity@ =~= seq![b'i', b'n', b'f', b'i', b'n', b'i', b't', b'y']);
        if plain_decimal(s@) {
            assert(b'0' <= s@[0] && s@[0] <= b'9');
            lemma_digits_value_nonneg(s@, 0, s.len() as int, 10);
        }
    }
    if s.len() == 0 || bytes_eq(s, &infinity) {
        return Ok(u32::MAX);
    }
    match parse::safe_atou(s, 0, &NO_FLAGS, u32::MAX as u64) {
        Ok(u) => Ok(u as u32),
        Err(e) => Err(e),
    }
}

/// `string_is_safe()` with `STRING_FILENAME`: a file name in UTF-8 without
/// control characters, backslashes, quotes and glob characters.
fn filename_is_safe(s: &[u8]) -> (r: bool)
    ensures
        r ==> filename_is_valid_spec(s@) && lexer::safe_spec(s@),
{
    utf8_valid(s) && lexer::string_is_safe(s) && filename_is_valid(s)
}

/// The names in one `OOMRules=`, and the words that are no such names.
pub struct OomRules {
    pub rules: Vec<Vec<u8>>,
    pub refused: Vec<Vec<u8>>,
}

/// The words of `config_parse_managed_oom_rules()`. An error means that
/// nothing of the text is taken.
pub fn oom_rules_parse(s: &[u8]) -> (r: Result<OomRules, ExtractError>)
    ensures
        r matches Ok(o) ==> forall|i: int|
            0 <= i < o.rules.len() ==> filename_is_valid_spec((#[trigger] o.rules[i])@) && lexer::safe_spec(o.rules[i]@),
{
    let seps = [b' ', b'\t', b'\n', b'\r'];
    let mut o = list_opts(true);
    o.retain_escape = true;
    let mut rules: Vec<Vec<u8>> = Vec::new();
    let mut refused: Vec<Vec<u8>> = Vec::new();
    let mut p: Option<usize> = Some(0);
    loop
        invariant
            p matches Some(i) ==> i <= s.len(),
            !o.retain_separators,
            forall|i: int|
                0 <= i < rules.len() ==> filename_is_valid_spec((#[trigger] rules[i])@) && lexer::safe_spec(rules[i]@),
        decreases
            match p {
                Some(i) => s.len() - i + 1,
                None => 0,
            },
    {
        let at = match p {
            Some(i) => i,
            None => return Ok(OomRules { rules, refused }),
        };
        let found = match extract_at(s, at, &seps, &o) {
            Err(e) => return Err(e),
            Ok(None) => return Ok(OomRules { rules, refused }),
            Ok(Some(w)) => w,
        };
        p = found.next;
        if filename_is_safe(found.word.as_slice()) {
            rules.push(found.word);
        } else {
            refused.push(found.word);
        }
    }
}

/// `ENODATA`
pub const ENODATA: i32 = 61;

/// `EUNATCH`
pub const EUNATCH: i32 = 49;

/// What `cg_pid_get_path()` and, on top of it, `cg_get_root_path()` make of
/// the contents of `/proc/1/cgroup`: where in it the path of the root
/// control group starts and ends. It is that of the first line for
/// hierarchy 0, without the scope of the manager itself.
// port: src/basic/cgroup-util.c cg_pid_get_path partial
// port: src/basic/cgroup-util.c cg_get_root_path partial
pub fn cgroup_root(contents: &[u8]) -> (r: Result<(usize, usize), i32>)
    ensures
        r matches Ok((from, end)) ==> {
            &&& 2 < from <= end <= contents.len()
            &&& contents[from - 1] == b':'
            &&& forall|i: int| from <= i < end ==> contents[i] != b'\n'
        },
{
    let n = contents.len();
    let mut line: usize = 0;
    while line < n
        invariant
            line <= n,
            n == contents.len(),
        decreases n - line,
    {
        let mut end = line;
        while end < n && contents[end] != b'\n'
            invariant
                line <= end <= n,
                n == contents.len(),
                forall|i: int| line <= i < end ==> contents[i] != b'\n',
            decreases n - end,
        {
            end += 1;
        }
        if end - line >= 2 && contents[line] == b'0' && contents[line + 1] == b':' {
            let mut colon = line + 2;
            while colon < end && contents[colon] != b':'
                invariant
                    line + 2 <= colon <= end <= n,
                    n == contents.len(),
                decreases end - colon,
            {
                colon += 1;
            }
            if colon < end {
                let path = slice_subrange(contents, colon + 1, end);
                assert forall|i: int| colon < i < end implies contents[i] != b'\n' by {}
                // Outside of our control group namespace.
                if starts_with(path, 0, &[b'/', b'.', b'.', b'/']) {
                    return Err(EUNATCH);
                }
                let mut len = path.len();
                // " (deleted)", after a zombie
                if ends_with(path, &[b' ', b'(', b'd', b'e', b'l', b'e', b't', b'e', b'd', b')']) {
                    len -= 10;
                }
                if ends_with(
                    slice_subrange(path, 0, len),
                    &[b'/', b'i', b'n', b'i', b't', b'.', b's', b'c', b'o', b'p', b'e'],
                ) {
                    len -= 11;
                }
                return Ok((colon + 1, colon + 1 + len));
            }
        }
        if end >= n {
            break ;
        }
        line = end + 1;
    }
    Err(ENODATA)
}

/// `s` up to its first newline: `read_one_line_file()`.
pub open spec fn first_line(s: Seq<u8>) -> Seq<u8> {
    let end = index(s, b'\n');
    if end < 0 {
        s
    } else {
        s.subrange(0, end)
    }
}

/// Whether the memory controller is in the list that `file`, the contents
/// of `cgroup.controllers`, has on its first line.
pub fn has_memory_controller(file: &[u8]) -> (r: Result<bool, i32>)
    ensures
        list_words(first_line(file@), false) matches Ok(words) ==> r == Ok::<bool, i32>(
            words.contains(memory_name()),
        ),
{
    let end = find_first(file, file.len(), b'\n');
    assert(file@.subrange(0, file.len() as int) =~= file@);
    let line = match end {
        Some(i) => slice_subrange(file, 0, i),
        None => file,
    };
    match mask_from_string(line) {
        Err(e) => Err(e),
        Ok(m) => Ok(m & MASK_MEMORY != 0),
    }
}

} // verus!
