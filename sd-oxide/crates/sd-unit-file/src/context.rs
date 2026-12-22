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
//! - the weights of `src/shared/cgroup-setup.c` ([`cg_weight_parse`]) and
//!   the name of a control group ([`cg_needs_escape`]);
//! - from `src/core/load-fragment.c` what `CPUQuota=`, `StateDirectoryQuota=`
//!   and `ManagedOOMMemoryPressureDurationSec=` take ([`cpu_quota_parse`],
//!   [`exec_quota_parse`], [`managed_oom_duration_parse`]), and the range
//!   `CPUSchedulingPolicy=` leaves to `CPUSchedulingPriority=`
//!   ([`sched_priority_range`], [`clamp_priority`]).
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

use crate::command::filename_is_valid;
#[cfg(verus_keep_ghost)]
use crate::command::filename_is_valid_spec;
#[cfg(verus_keep_ghost)]
use crate::parse::plain_decimal;
use crate::parse::{self, AtoFlags, EINVAL, ERANGE, USEC_INFINITY, USEC_PER_SEC};
use crate::percent::{parse_permyriad, parse_permyriad_unbounded, scale_from_permyriad};
#[cfg(verus_keep_ghost)]
use crate::percent::{percent_text, spelled, INT_MAX};
use crate::words::{extract_at, NextWord, Opts};
#[cfg(verus_keep_ghost)]
use crate::words::{cursor, lemma_prepend, prepend, rest_spec, split_spec, ExtractError};
use sd_verified::ascii::starts_with;
#[cfg(verus_keep_ghost)]
use sd_verified::ascii::has_prefix;
use sd_verified::bytes::{bytes_eq, find_word};
use sd_verified::num::{number, push_number};
#[cfg(verus_keep_ghost)]
use sd_verified::num::digits_spec;
use vstd::prelude::*;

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

/// The names of the secure bits, by number (`linux/securebits.h`).
fn secure_bits() -> (r: [&'static [u8]; 12])
    ensures
        r@.len() == 12,
{
    [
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
    ]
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
        r matches Ok(m) ==> (list_words(s@, false) matches Ok(words) && coredump_covers(m, words, names)),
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
        if bytes_eq(w.as_slice(), &default) {
            b = COREDUMP_DEFAULT;
            m = m | b;
        } else if bytes_eq(w.as_slice(), &all) {
            // What is there so far goes.
            b = COREDUMP_ALL;
            m = b;
        } else {
            let named = word_bits(names, w.as_slice());
            b = if named != 0 {
                named
            } else {
                parse::safe_atou(w.as_slice(), 16, &NO_FLAGS, u64::MAX)?
            };
            m = m | b;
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

/// `cgroup_controller_to_string()` for every controller.
fn controllers() -> (r: [&'static [u8]; 14])
    ensures
        r@.len() == 14,
{
    [
        b"cpu",
        b"cpuacct",
        b"cpuset",
        b"io",
        b"blkio",
        b"memory",
        b"devices",
        b"pids",
        b"bpf-firewall",
        b"bpf-devices",
        b"bpf-foreign",
        b"bpf-socket-bind",
        b"bpf-restrict-network-interfaces",
        b"bpf-bind-network-interface",
    ]
}

/// `cg_needs_escape()`: whether a name is not one a control group of ours
/// may have as it stands: no file name, or one the kernel uses or might
/// use.
// port: src/basic/cgroup-util.c cg_needs_escape tested=settings_differential
pub fn cg_needs_escape(p: &[u8]) -> (r: bool)
    ensures
        !r ==> filename_is_valid_spec(p@) && p[0] != b'_' && p[0] != b'.' && !has_prefix(
            p@,
            0,
            seq![b'c', b'g', b'r', b'o', b'u', b'p', b'.'],
        ),
{
    if !filename_is_valid(p) {
        return true;
    }
    if p[0] == b'_' || p[0] == b'.' {
        return true;
    }
    let files: [&[u8]; 3] = [b"notify_on_release", b"release_agent", b"tasks"];
    if find_word(&files, p).is_some() {
        return true;
    }
    let prefix = [b'c', b'g', b'r', b'o', b'u', b'p', b'.'];
    assert(prefix@ =~= seq![b'c', b'g', b'r', b'o', b'u', b'p', b'.']);
    if starts_with(p, 0, &prefix) {
        return true;
    }
    let controllers = &controllers();
    let mut c = 0;
    while c < controllers.len()
        invariant
            c <= controllers.len(),
        decreases controllers.len() - c,
    {
        let k = controllers[c];
        if starts_with(p, 0, k) && k.len() < p.len() && p[k.len()] == b'.' {
            return true;
        }
        c += 1;
    }
    false
}

} // verus!
