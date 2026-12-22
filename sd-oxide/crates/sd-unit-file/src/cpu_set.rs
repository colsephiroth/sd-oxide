// SPDX-License-Identifier: LGPL-2.1-or-later
//! Sets of CPU or NUMA node numbers, as systemd v263's
//! `src/shared/cpu-set-util.c` keeps them: a bit for every number below
//! what is allocated, and what is allocated grows in steps of 64 bits and
//! never shrinks. The allocated size is part of the value: it is the
//! length of the property on D-Bus, and a set with nothing allocated is
//! "not set".
//!
//! With them how a set is written in a unit file (`config_parse_cpu_set()`
//! without its target, [`parse_cpu_set`]; `parse_range()` from
//! `src/basic/parse-util.c`, [`parse_range`]) and how `systemctl show`
//! prints it ([`CpuSet::to_range_string`], [`CpuSet::to_bytes`]), and the
//! number of a NUMA node in the name of its directory ([`node_number`],
//! from `src/shared/numa-util.c`).
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - what is allocated is always a multiple of 64 bits and at most
//!   [`MAX_NCPU`];
//! - adding a range sets every number of the range, clears none and sets no
//!   other; the union of two sets has what is in either and nothing else;
//! - the ranges [`CpuSet::ranges`] returns are the set: every number of the
//!   set is in one, no other number is, they rise and no two touch;
//! - bit `i % 8` of byte `i / 8` of [`CpuSet::to_bytes`] is set exactly when
//!   `i` is in the set;
//! - a range that is written, `a` or `a-b`, is read back as that range.
//!
//! Not proved: that a whole set that is printed is read back as itself; which
//! words [`parse_cpu_set`] refuses. The differential test
//! (`tests/settings_differential.rs`) compares the results with v263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::byte_char_slices,
    clippy::needless_range_loop,
    clippy::manual_div_ceil,
    clippy::len_without_is_empty,
    clippy::new_without_default,
    clippy::len_zero,
    clippy::assign_op_pattern
)]

use crate::parse::{self, AtoFlags, EINVAL, ERANGE};
#[cfg(verus_keep_ghost)]
use crate::parse::plain_decimal;
use crate::words::{extract_at, ExtractError, Opts};
#[cfg(verus_keep_ghost)]
use crate::words::{extract_spec, is_sep_spec, lemma_plain_run, plain_byte, skip_spec, word_spec, Step};
use sd_verified::ascii::starts_with;
use sd_verified::num::push_number;
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digit_spec, digits_spec, digits_value, lemma_digits_round_trip};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `CPU_SET_MAX_NCPU`
pub const MAX_NCPU: usize = 8192;

/// Bit `i` of a byte is set.
pub open spec fn byte_bit(b: u8, i: int) -> bool {
    (b >> (i as u8)) & 1 == 1
}

/// `i` is in one of the ranges.
pub open spec fn in_ranges(ranges: Seq<(usize, usize)>, i: int) -> bool {
    exists|k: int| 0 <= k < ranges.len() && (#[trigger] ranges[k]).0 <= i <= ranges[k].1
}

/// Every range starts at or before its end, and each one starts behind the
/// one before it, with a number between them that is in neither.
pub open spec fn apart(ranges: Seq<(usize, usize)>) -> bool {
    &&& forall|k: int| 0 <= k < ranges.len() ==> (#[trigger] ranges[k]).0 <= ranges[k].1
    &&& forall|k: int, l: int|
        0 <= k < l < ranges.len() ==> (#[trigger] ranges[k]).1 + 1 < (#[trigger] ranges[l]).0
}

/// `CPUSet`. `bits[i]` says whether `i` is in the set; the length is what
/// is allocated, in bits.
pub struct CpuSet {
    pub bits: Vec<bool>,
}

impl CpuSet {
    /// What every set keeps: `CPU_ALLOC_SIZE()` rounds to whole words.
    pub open spec fn wf(&self) -> bool {
        self.bits.len() % 64 == 0 && self.bits.len() <= MAX_NCPU
    }

    /// A set with nothing allocated: `(CPUSet) {}`.
    pub fn new() -> (c: CpuSet)
        ensures
            c.wf(),
            c.bits.len() == 0,
    {
        CpuSet { bits: Vec::new() }
    }

    /// `c->set != NULL`
    pub fn is_allocated(&self) -> (r: bool)
        ensures
            r == (self.bits.len() > 0),
    {
        self.bits.len() > 0
    }

    /// `cpu_set_realloc()`: room for `n` numbers. What is there stays.
    // port: src/shared/cpu-set-util.c cpu_set_realloc tested=settings_differential
    pub fn realloc(&mut self, n: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits.len() >= old(self).bits.len(),
            forall|i: int| 0 <= i < old(self).bits.len() ==> final(self).bits[i] == old(self).bits[i],
            forall|i: int| old(self).bits.len() <= i < final(self).bits.len() ==> !final(self).bits[i],
            r is Ok ==> final(self).bits.len() >= n,
            r is Err ==> final(self).bits.len() == old(self).bits.len() && n > MAX_NCPU,
            r is Ok <==> n <= MAX_NCPU,
    {
        if n > MAX_NCPU {
            return Err(ERANGE);
        }
        // CPU_ALLOC_SIZE(), in bits
        let want = ((n + 63) / 64) * 64;
        while self.bits.len() < want
            invariant
                want % 64 == 0,
                want <= MAX_NCPU,
                self.bits.len() >= old(self).bits.len(),
                self.bits.len() <= want || self.bits.len() == old(self).bits.len(),
                old(self).wf(),
                forall|i: int| 0 <= i < old(self).bits.len() ==> self.bits[i] == old(self).bits[i],
                forall|i: int| old(self).bits.len() <= i < self.bits.len() ==> !self.bits[i],
            decreases want - self.bits.len(),
        {
            self.bits.push(false);
        }
        Ok(())
    }

    /// `cpu_set_add_range()`: every number from `start` to `end`.
    // port: src/shared/cpu-set-util.c cpu_set_add_range tested=settings_differential
    // port: src/shared/cpu-set-util.c cpu_set_add tested=settings_differential
    pub fn add_range(&mut self, start: usize, end: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits.len() >= old(self).bits.len(),
            r is Ok <==> end < MAX_NCPU,
            r is Err ==> final(self).bits@ == old(self).bits@,
            r is Ok ==> final(self).bits.len() > end,
            r is Ok ==> forall|i: int| start <= i <= end ==> final(self).bits[i],
            forall|i: int| 0 <= i < old(self).bits.len() && old(self).bits[i] ==> final(self).bits[i],
            forall|i: int| 0 <= i < final(self).bits.len() && #[trigger] final(self).bits[i] ==> (start <= i <= end) || (i < old(self).bits.len() && old(self).bits[i]),
    {
        if end >= MAX_NCPU {
            return Err(ERANGE);
        }
        match self.realloc(end + 1) {
            Ok(()) => {},
            Err(e) => return Err(e),
        }
        let ghost mid = self.bits@;
        let mut i = start;
        while i <= end
            invariant
                self.wf(),
                self.bits.len() == mid.len(),
                end < self.bits.len(),
                start <= i,
                forall|k: int| start <= k < i && k <= end ==> self.bits[k],
                forall|k: int| 0 <= k < mid.len() && mid[k] ==> self.bits[k],
                forall|k: int| 0 <= k < self.bits.len() && #[trigger] self.bits[k] ==> (start <= k <= end) || mid[k],
                forall|k: int| 0 <= k < mid.len() && #[trigger] mid[k] ==> k < old(self).bits.len() && old(self).bits[k],
                forall|k: int| 0 <= k < old(self).bits.len() && #[trigger] old(self).bits[k] ==> k < mid.len() && mid[k],
            decreases end + 1 - i,
        {
            self.bits.set(i, true);
            i += 1;
        }
        Ok(())
    }

    /// `cpu_set_add_set()`: everything in `src`, too.
    // port: src/shared/cpu-set-util.c cpu_set_add_set tested=settings_differential
    pub fn add_set(&mut self, src: &CpuSet)
        requires
            old(self).wf(),
            src.wf(),
        ensures
            final(self).wf(),
            final(self).bits.len() >= old(self).bits.len(),
            final(self).bits.len() >= src.bits.len(),
            forall|i: int| 0 <= i < src.bits.len() && src.bits[i] ==> final(self).bits[i],
            forall|i: int| 0 <= i < old(self).bits.len() && old(self).bits[i] ==> final(self).bits[i],
            forall|i: int|
                0 <= i < final(self).bits.len() && #[trigger] final(self).bits[i] ==> (i < src.bits.len() && src.bits[i])
                    || (i < old(self).bits.len() && old(self).bits[i]),
    {
        let n = src.bits.len();
        match self.realloc(n) {
            Ok(()) => {},
            Err(_) => return ,
        }
        let ghost mid = self.bits@;
        let mut i = 0;
        while i < n
            invariant
                self.wf(),
                n == src.bits.len(),
                self.bits.len() == mid.len(),
                n <= self.bits.len(),
                i <= n,
                forall|k: int| 0 <= k < i && src.bits[k] ==> self.bits[k],
                forall|k: int| 0 <= k < mid.len() && mid[k] ==> self.bits[k],
                forall|k: int|
                    0 <= k < self.bits.len() && #[trigger] self.bits[k] ==> (k < src.bits.len() && src.bits[k]) || mid[k],
                forall|k: int|
                    0 <= k < mid.len() && #[trigger] mid[k] ==> k < old(self).bits.len() && old(self).bits[k],
                forall|k: int|
                    0 <= k < old(self).bits.len() && #[trigger] old(self).bits[k] ==> k < mid.len() && mid[k],
            decreases n - i,
        {
            if src.bits[i] {
                self.bits.set(i, true);
            }
            i += 1;
        }
    }

    /// The runs of numbers in the set, lowest first.
    pub fn ranges(&self) -> (r: Vec<(usize, usize)>)
        ensures
            apart(r@),
            forall|i: int| 0 <= i < self.bits.len() ==> #[trigger] self.bits[i] == in_ranges(r@, i),
            forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]).1 < self.bits.len(),
    {
        let mut out: Vec<(usize, usize)> = Vec::new();
        let mut start: usize = 0;
        let mut in_range = false;
        let mut i: usize = 0;
        let n = self.bits.len();
        while i < n
            invariant
                i <= n,
                n == self.bits.len(),
                apart(out@),
                in_range ==> start < i && forall|j: int| start <= j < i ==> self.bits[j],
                !in_range && i > 0 ==> !self.bits[i - 1],
                in_range ==> forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).1 + 1 < start,
                forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).1 + 2 <= i,
                forall|j: int|
                    0 <= j < i ==> #[trigger] self.bits[j] == (in_ranges(out@, j) || (in_range && start <= j)),
            decreases n - i,
        {
            let ghost before = out@;
            if self.bits[i] {
                if !in_range {
                    start = i;
                    in_range = true;
                }
            } else {
                if in_range {
                    out.push((start, i - 1));
                    proof {
                        lemma_push_range(before, start, (i - 1) as usize);
                    }
                }
                in_range = false;
            }
            i += 1;
        }
        let ghost before = out@;
        if in_range {
            out.push((start, i - 1));
            proof {
                lemma_push_range(before, start, (i - 1) as usize);
            }
        }
        out
    }

    /// `cpu_set_to_range_string()`: the ranges, `a` or `a-b`, with a blank
    /// between them.
    // port: src/shared/cpu-set-util.c cpu_set_to_range_string tested=settings_differential
    // port: src/shared/cpu-set-util.c add_range tested=settings_differential
    pub fn to_range_string(&self) -> (r: Vec<u8>)
        requires
            self.wf(),
    {
        let ranges = self.ranges();
        let mut out: Vec<u8> = Vec::new();
        let mut k = 0;
        while k < ranges.len()
            invariant
                k <= ranges.len(),
                forall|k: int| 0 <= k < ranges.len() ==> (#[trigger] ranges[k]).1 < MAX_NCPU,
                apart(ranges@),
            decreases ranges.len() - k,
        {
            if k > 0 {
                out.push(b' ');
            }
            let (start, end) = ranges[k];
            push_range_text(&mut out, start as u32, end as u32);
            k += 1;
        }
        out
    }

    /// `cpu_set_to_dbus()`: the set as bytes, bit `i % 8` of byte `i / 8`
    /// for the number `i`, as long as what is allocated.
    // port: src/shared/cpu-set-util.c cpu_set_to_dbus tested=settings_differential
    pub fn to_bytes(&self) -> (r: Vec<u8>)
        requires
            self.wf(),
        ensures
            r.len() * 8 == self.bits.len(),
            forall|i: int| 0 <= i < self.bits.len() ==> #[trigger] self.bits[i] == byte_bit(r[i / 8], i % 8),
    {
        let mut out: Vec<u8> = Vec::new();
        let n = self.bits.len() / 8;
        let mut i = 0;
        while i < n
            invariant
                n * 8 == self.bits.len(),
                i <= n,
                out.len() == i,
                forall|j: int| 0 <= j < 8 * i ==> #[trigger] self.bits[j] == byte_bit(out[j / 8], j % 8),
            decreases n - i,
        {
            let ghost before = out@;
            let b = self.byte(i);
            out.push(b);
            proof {
                assert forall|j: int| 0 <= j < 8 * (i + 1) implies #[trigger] self.bits[j] == byte_bit(
                    out[j / 8],
                    j % 8,
                ) by {
                    if j < 8 * i {
                        assert(out[j / 8] == before[j / 8]);
                    } else {
                        assert(j / 8 == i);
                        assert(self.bits[8 * i + j % 8] == byte_bit(b, j % 8));
                    }
                }
            }
            i += 1;
        }
        out
    }

    /// The eight numbers from `8 * i` on, as a byte.
    fn byte(&self, i: usize) -> (r: u8)
        requires
            8 * i + 8 <= self.bits.len(),
        ensures
            forall|k: int| 0 <= k < 8 ==> self.bits[8 * i + k] == #[trigger] byte_bit(r, k),
    {
        let mut b: u8 = 0;
        let mut k: usize = 0;
        proof {
            assert forall|l: int| 0 <= l < 8 implies !#[trigger] byte_bit(b, l) by {
                let m = l as u8;
                assert((0u8 >> m) & 1 == 0) by (bit_vector)
                    requires
                        m < 8,
                ;
            }
        }
        while k < 8
            invariant
                k <= 8,
                8 * i + 8 <= self.bits.len(),
                forall|l: int| 0 <= l < k ==> self.bits[8 * i + l] == #[trigger] byte_bit(b, l),
                forall|l: int| k <= l < 8 ==> !#[trigger] byte_bit(b, l),
            decreases 8 - k,
        {
            let ghost old_b = b;
            if self.bits[8 * i + k] {
                b = b | (1u8 << (k as u8));
                proof {
                    assert forall|l: int| 0 <= l < 8 implies #[trigger] byte_bit(b, l) == (byte_bit(old_b, l) || l == k) by {
                        let m = l as u8;
                        let h = k as u8;
                        assert(((old_b | (1u8 << h)) >> m) & 1 == 1 <==> ((old_b >> m) & 1 == 1 || m == h)) by (bit_vector)
                            requires
                                m < 8,
                                h < 8,
                        ;
                    }
                }
            }
            k += 1;
        }
        b
    }
}

/// One more range behind the others: they stay apart, and what is in them
/// is what was, and the new one.
proof fn lemma_push_range(ranges: Seq<(usize, usize)>, start: usize, end: usize)
    requires
        apart(ranges),
        start <= end,
        forall|k: int| 0 <= k < ranges.len() ==> (#[trigger] ranges[k]).1 + 1 < start,
    ensures
        apart(ranges.push((start, end))),
        forall|i: int| #[trigger]
            in_ranges(ranges.push((start, end)), i) == (in_ranges(ranges, i) || start <= i <= end),
{
    let more = ranges.push((start, end));
    assert forall|i: int| #[trigger] in_ranges(more, i) == (in_ranges(ranges, i) || start <= i <= end) by {
        if in_ranges(ranges, i) {
            let k = choose|k: int| 0 <= k < ranges.len() && (#[trigger] ranges[k]).0 <= i <= ranges[k].1;
            assert(more[k] == ranges[k]);
        }
        if start <= i <= end {
            assert(more[ranges.len() as int] == (start, end));
        }
        if in_ranges(more, i) {
            let k = choose|k: int| 0 <= k < more.len() && (#[trigger] more[k]).0 <= i <= more[k].1;
            if k < ranges.len() {
                assert(more[k] == ranges[k]);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Ranges and sets as text.
// ---------------------------------------------------------------------------
/// A range as it is written: `a`, or `a-b`.
pub open spec fn range_text(start: u32, end: u32) -> Seq<u8> {
    if start == end {
        digits_spec(start as int, 10)
    } else {
        digits_spec(start as int, 10).push(b'-') + digits_spec(end as int, 10)
    }
}

fn push_range_text(out: &mut Vec<u8>, start: u32, end: u32)
    ensures
        final(out)@ == old(out)@ + range_text(start, end),
{
    let ghost before = out@;
    push_number(out, start as u64, 10);
    if start != end {
        out.push(b'-');
        push_number(out, end as u64, 10);
    }
    assert(out@ =~= before + range_text(start, end));
}

spec fn dash_opts_spec() -> Opts {
    Opts {
        relax: false,
        cunescape: false,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote: false,
        dont_coalesce_separators: true,
        retain_escape: false,
        retain_separators: false,
    }
}

/// Decimal digits are plain: they are not quotes, blanks or dashes.
proof fn lemma_digits_plain(v: int)
    requires
        0 <= v,
    ensures
        plain_decimal(digits_spec(v, 10)),
        digits_value(digits_spec(v, 10), 0, digits_spec(v, 10).len() as int, 10) == v,
        forall|i: int| 0 <= i < digits_spec(v, 10).len() ==> plain_byte(seq![b'-'], dash_opts_spec(), #[trigger] digits_spec(v, 10)[i]),
{
    lemma_digits_round_trip(v, 10);
    let d = digits_spec(v, 10);
    assert forall|i: int| 0 <= i < d.len() implies b'0' <= #[trigger] d[i] && d[i] <= b'9' by {
        assert(digit_spec(d[i]) < 10);
    }
    let seps = seq![b'-'];
    assert forall|i: int| 0 <= i < d.len() implies plain_byte(seps, dash_opts_spec(), #[trigger] d[i]) by {
        assert(b'0' <= d[i] && d[i] <= b'9');
        assert(!seps.contains(d[i])) by {
            if seps.contains(d[i]) {
                let k = choose|k: int| 0 <= k < seps.len() && seps[k] == d[i];
                assert(seps[k] == b'-');
            }
        }
    }
}

/// How a range that was written is taken apart.
proof fn lemma_range_text(t: Seq<u8>, start: u32, end: u32)
    requires
        t == range_text(start, end),
    ensures
        ({
            let a = digits_spec(start as int, 10);
            &&& extract_spec(t, seq![b'-'], dash_opts_spec()) == Step::Done {
                word: Some(a),
                next: if start == end {
                    None
                } else {
                    Some((a.len() + 1) as int)
                },
            }
            &&& start != end ==> t.skip((a.len() + 1) as int) == digits_spec(end as int, 10)
        }),
{
    let a = digits_spec(start as int, 10);
    let seps = seq![b'-'];
    let o = dash_opts_spec();
    let n = a.len() as int;
    lemma_digits_plain(start as int);
    lemma_digits_plain(end as int);
    assert forall|i: int| 0 <= i < n implies plain_byte(seps, o, #[trigger] t[i]) by {
        assert(t[i] == a[i]);
    }
    assert(plain_byte(seps, o, t[0]));
    assert(extract_spec(t, seps, o) == word_spec(t, seps, o, 0, 0, false, Seq::empty()));
    lemma_plain_run(t, seps, o, 0, n, Seq::empty());
    assert(Seq::<u8>::empty() + t.subrange(0, n) =~= a);
    if start != end {
        assert(t[n] == b'-');
        assert(seps[0] == b'-');
        assert(is_sep_spec(seps, t[n]));
        assert(t.skip(n + 1) =~= digits_spec(end as int, 10));
    }
}

/// `parse_range()`: `N` or `N-M`, each as `safe_atou()` reads it.
// port: src/basic/parse-util.c parse_range tested=settings_differential
pub fn parse_range(t: &[u8]) -> (r: Result<(u32, u32), i32>)
    ensures
        forall|start: u32, end: u32| t@ == #[trigger] range_text(start, end) ==> r == Ok::<_, i32>((start, end)),
{
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    let seps = [b'-'];
    let o = Opts {
        relax: false,
        cunescape: false,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote: false,
        dont_coalesce_separators: true,
        retain_escape: false,
        retain_separators: false,
    };
    proof {
        assert(seps@ =~= seq![b'-']);
        assert(t@.skip(0) =~= t@);
        assert forall|start: u32, end: u32| t@ == #[trigger] range_text(start, end) implies ({
            let a = digits_spec(start as int, 10);
            &&& extract_spec(t@, seq![b'-'], dash_opts_spec()) == Step::Done {
                word: Some(a),
                next: if start == end {
                    None
                } else {
                    Some((a.len() + 1) as int)
                },
            }
            &&& start != end ==> t@.skip((a.len() + 1) as int) == digits_spec(end as int, 10)
            &&& plain_decimal(a)
            &&& digits_value(a, 0, a.len() as int, 10) == start
            &&& plain_decimal(digits_spec(end as int, 10))
            &&& digits_value(digits_spec(end as int, 10), 0, digits_spec(end as int, 10).len() as int, 10) == end
        }) by {
            lemma_range_text(t@, start, end);
            lemma_digits_plain(start as int);
            lemma_digits_plain(end as int);
        }
    }
    let first = match extract_at(t, 0, &seps, &o) {
        Ok(Some(w)) => w,
        _ => return Err(EINVAL),
    };
    let lower = parse::safe_atou(first.word.as_slice(), 0, &flags, u32::MAX as u64)? as u32;
    match first.next {
        // No dash.
        None => Ok((lower, lower)),
        Some(at) => {
            if at >= t.len() {
                return Err(EINVAL);
            }
            let rest = slice_subrange(t, at, t.len());
            assert(rest@ =~= t@.skip(at as int));
            let upper = parse::safe_atou(rest, 0, &flags, u32::MAX as u64)? as u32;
            Ok((lower, upper))
        },
    }
}

/// Why a word of a set is left out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Problem {
    /// It is no range.
    Syntax,
    /// The range ends before it starts.
    Backwards(u32, u32),
    /// It names a number that no set can hold.
    TooLarge,
}

/// A set as it was read, with the words that were left out.
pub struct ParsedCpuSet {
    pub set: CpuSet,
    pub refused: Vec<(Vec<u8>, Problem)>,
}

/// `config_parse_cpu_set()` without its target: the set a text names. An
/// error means that nothing of the text is taken. `parse_cpu_set()` is this
/// where no word may be refused.
// port: src/shared/cpu-set-util.c config_parse_cpu_set tested=settings_differential
// port: src/shared/cpu-set-util.c parse_cpu_set partial
pub fn parse_cpu_set(text: &[u8]) -> (r: Result<ParsedCpuSet, ExtractError>)
    ensures
        r matches Ok(p) ==> p.set.wf(),
{
    let seps = [b' ', b'\t', b'\n', b'\r', b','];
    let o = Opts {
        relax: false,
        cunescape: false,
        unescape_relax: false,
        unescape_separators: false,
        keep_quote: false,
        unquote: true,
        dont_coalesce_separators: false,
        retain_escape: false,
        retain_separators: false,
    };
    let mut set = CpuSet::new();
    let mut refused: Vec<(Vec<u8>, Problem)> = Vec::new();
    let mut p: Option<usize> = Some(0);
    loop
        invariant
            set.wf(),
            p matches Some(i) ==> i <= text.len(),
            !o.retain_separators,
        decreases
            match p {
                Some(i) => text.len() - i + 1,
                None => 0,
            },
    {
        let at = match p {
            Some(i) => i,
            None => return Ok(ParsedCpuSet { set, refused }),
        };
        let found = match extract_at(text, at, &seps, &o) {
            Err(e) => return Err(e),
            Ok(None) => return Ok(ParsedCpuSet { set, refused }),
            Ok(Some(w)) => w,
        };
        let word = found.word;
        p = found.next;
        match parse_range(word.as_slice()) {
            Err(_) => refused.push((word, Problem::Syntax)),
            Ok((lower, upper)) => {
                if lower > upper {
                    refused.push((word, Problem::Backwards(lower, upper)));
                } else if set.add_range(lower as usize, upper as usize).is_err() {
                    refused.push((word, Problem::TooLarge));
                }
            },
        }
    }
}

/// The number of the NUMA node whose directory in `/sys/devices/system/node`
/// is called `name`; `None` for anything else that is there. One below zero
/// counts as 0, since it cannot be the highest.
pub fn node_number(name: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(n) ==> n <= i32::MAX,
{
    let prefix = [b'n', b'o', b'd', b'e'];
    if !starts_with(name, 0, &prefix) {
        return None;
    }
    match parse::safe_atoi(slice_subrange(name, 4, name.len()), i32::MIN as i64, i32::MAX as i64) {
        Ok(n) => Some(if n < 0 {
            0
        } else {
            n as usize
        }),
        Err(_) => None,
    }
}

} // verus!

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;

    #[test]
    fn ranges_and_bytes() {
        let mut c = CpuSet::new();
        assert!(!c.is_allocated());
        c.add_range(1, 1).unwrap();
        c.add_range(3, 4).unwrap();
        c.add_range(9, 9).unwrap();
        assert_eq!(c.ranges(), vec![(1, 1), (3, 4), (9, 9)]);
        assert_eq!(c.to_bytes(), vec![0x1a, 0x02, 0, 0, 0, 0, 0, 0]);
        assert_eq!(c.add_range(0, 8192), Err(ERANGE));
        c.add_range(8191, 8191).unwrap();
        assert_eq!(c.to_bytes().len(), 1024);
        let mut d = CpuSet::new();
        d.add_range(70, 70).unwrap();
        let mut e = CpuSet::new();
        e.add_range(0, 0).unwrap();
        e.add_set(&d);
        assert_eq!(e.ranges(), vec![(0, 0), (70, 70)]);
        assert_eq!(e.to_bytes().len(), 16);
    }
}
