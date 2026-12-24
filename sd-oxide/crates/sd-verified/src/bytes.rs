// SPDX-License-Identifier: LGPL-2.1-or-later
//! Byte strings: comparing, copying, appending and searching.
//!
//! Apart from the lookup in a table of words ([`find_word`]) and
//! `strv_uniq()` ([`uniq`]) nothing here follows an upstream function;
//! these are the loops the ports are built from, written once. The code
//! sits in `verus!` and is checked by [Verus]. Verus proves, for all
//! inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`bytes_eq`] is equality of the contents, [`tail_eq`] equality with
//!   the rest of a slice, and [`ends_with`] equality with its end;
//! - [`append`] and [`push_range`] leave what was there and add exactly the
//!   bytes given, in order; [`to_vec`] returns a copy;
//! - [`find_first`] returns `index()` and [`find_last`] `rindex()` of the
//!   part searched; `lemma_index` and `lemma_rindex` show those two
//!   definitions to be what their names say: the byte is there, no earlier
//!   (later) position holds it, and -1 means it is nowhere;
//! - [`find_word`] returns the first entry of a table that is the word, and
//!   `None` only when there is none;
//! - [`range_eq`] is equality of two equal-length ranges of two slices;
//! - [`contains`] says whether a list has a string, and [`uniq`] returns
//!   exactly `uniq_spec()`, which has each distinct string once, in the
//!   order of first occurrence (`lemma_uniq`), is never longer than the
//!   list and leaves a list without duplicates as it is
//!   (`lemma_uniq_len`).
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and the code is spelled the way the proofs
// follow it.
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::byte_char_slices,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::manual_is_ascii_check,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::ptr_arg,
    clippy::question_mark
)]

use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The contents of a list of byte strings.
pub open spec fn views(s: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    Seq::new(s.len(), |i: int| s[i]@)
}

pub proof fn lemma_views_push(s: Seq<Vec<u8>>, x: Vec<u8>)
    ensures
        views(s.push(x)) == views(s).push(x@),
{
    assert(views(s.push(x)) =~= views(s).push(x@));
}

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// Whether `a[from..]` is `b`.
pub fn tail_eq(a: &[u8], from: usize, b: &[u8]) -> (r: bool)
    requires
        from <= a.len(),
    ensures
        r == (a@.subrange(from as int, a.len() as int) == b@),
{
    bytes_eq(slice_subrange(a, from, a.len()), b)
}

pub fn ends_with(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a.len() >= b.len() && a@.subrange(a.len() - b.len(), a.len() as int) == b@),
{
    a.len() >= b.len() && tail_eq(a, a.len() - b.len(), b)
}

pub fn append(out: &mut Vec<u8>, s: &[u8])
    ensures
        final(out)@ == old(out)@ + s@,
{
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == old(out)@ + s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        i += 1;
        assert(out@ =~= old(out)@ + s@.subrange(0, i as int));
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);
}

pub fn to_vec(s: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == s@,
{
    let mut out = Vec::new();
    append(&mut out, s);
    assert(out@ =~= s@);
    out
}

/// The index of the last `c` in `s`, or -1.
pub open spec fn rindex(s: Seq<u8>, c: u8) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        -1
    } else if s.last() == c {
        s.len() - 1
    } else {
        rindex(s.drop_last(), c)
    }
}

/// The index of the first `c` in `s`, or -1.
pub open spec fn index(s: Seq<u8>, c: u8) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        -1
    } else if index(s.drop_last(), c) >= 0 {
        index(s.drop_last(), c)
    } else if s.last() == c {
        s.len() - 1
    } else {
        -1
    }
}

pub open spec fn opt_int(r: Option<usize>) -> int {
    match r {
        Some(i) => i as int,
        None => -1,
    }
}

/// The last `c` in `s[..end]`.
pub fn find_last(s: &[u8], end: usize, c: u8) -> (r: Option<usize>)
    requires
        end <= s.len(),
    ensures
        opt_int(r) == rindex(s@.subrange(0, end as int), c),
        r matches Some(i) ==> i < end && s[i as int] == c,
{
    let mut r = None;
    let mut i = 0;
    while i < end
        invariant
            i <= end <= s.len(),
            opt_int(r) == rindex(s@.subrange(0, i as int), c),
            r matches Some(j) ==> j < i && s[j as int] == c,
        decreases end - i,
    {
        assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));
        if s[i] == c {
            r = Some(i);
        }
        i += 1;
    }
    r
}

/// The first `c` in `s[..end]`. What comes after it is not looked at.
pub fn find_first(s: &[u8], end: usize, c: u8) -> (r: Option<usize>)
    requires
        end <= s.len(),
    ensures
        opt_int(r) == index(s@.subrange(0, end as int), c),
        r matches Some(i) ==> i < end && s[i as int] == c,
{
    let mut i = 0;
    while i < end
        invariant
            i <= end <= s.len(),
            index(s@.subrange(0, i as int), c) == -1,
        decreases end - i,
    {
        if s[i] == c {
            proof {
                let part = s@.subrange(0, end as int);
                lemma_index(part, c);
                lemma_index(s@.subrange(0, i as int), c);
                assert(part[i as int] == c);
                assert(forall|j: int| 0 <= j < i ==> s@.subrange(0, i as int)[j] == part[j]);
            }
            return Some(i);
        }
        assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));
        i += 1;
    }
    None
}

/// Appends `p[start..end]` to `out`.
pub fn push_range(out: &mut Vec<u8>, p: &[u8], start: usize, end: usize)
    requires
        start <= end <= p.len(),
    ensures
        final(out)@ == old(out)@ + p@.subrange(start as int, end as int),
{
    let mut i = start;
    while i < end
        invariant
            start <= i <= end <= p.len(),
            out@ == old(out)@ + p@.subrange(start as int, i as int),
        decreases end - i,
    {
        out.push(p[i]);
        i += 1;
    }
}

/// Whether `a[i..i + len]` and `b[j..j + len]` are the same bytes.
pub fn range_eq(a: &[u8], i: usize, b: &[u8], j: usize, len: usize) -> (r: bool)
    requires
        i + len <= a.len(),
        j + len <= b.len(),
    ensures
        r == (a@.subrange(i as int, i + len) == b@.subrange(j as int, j + len)),
{
    let mut k = 0;
    while k < len
        invariant
            k <= len,
            i + len <= a.len(),
            j + len <= b.len(),
            forall|m: int| 0 <= m < k ==> #[trigger] a[i + m] == b[j + m],
        decreases len - k,
    {
        if a[i + k] != b[j + k] {
            assert(a@.subrange(i as int, i + len)[k as int] == a[i + k as int]);
            assert(b@.subrange(j as int, j + len)[k as int] == b[j + k as int]);
            return false;
        }
        k += 1;
    }
    assert forall|m: int| 0 <= m < len implies #[trigger] a@.subrange(i as int, i + len)[m]
        == b@.subrange(j as int, j + len)[m] by {
        assert(a[i + m] == b[j + m]);
    }
    assert(a@.subrange(i as int, i + len) =~= b@.subrange(j as int, j + len));
    true
}

/// The first entry of `table` that is `s`, as an index: the loop of
/// `string_table_lookup_from_string()` in `src/basic/string-table.c`.
// port: src/basic/string-table.c string_table_lookup_from_string tested=settings_differential
pub fn find_word(table: &[&[u8]], s: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < table.len() && table[i as int]@ == s@ && forall|j: int|
            0 <= j < i ==> (#[trigger] table[j])@ != s@,
        r is None ==> forall|j: int| 0 <= j < table.len() ==> (#[trigger] table[j])@ != s@,
{
    let mut i = 0;
    while i < table.len()
        invariant
            i <= table.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] table[j])@ != s@,
        decreases table.len() - i,
    {
        if bytes_eq(table[i], s) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `index()` is the first position of `c`: the byte is there, it is nowhere
/// before, and -1 means it is nowhere.
pub proof fn lemma_index(s: Seq<u8>, c: u8)
    ensures
        -1 <= index(s, c) < s.len(),
        index(s, c) >= 0 ==> s[index(s, c)] == c,
        forall|j: int| 0 <= j < s.len() && s[j] == c ==> 0 <= index(s, c) <= j,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_index(s.drop_last(), c);
        assert(forall|j: int| 0 <= j < s.len() - 1 ==> s.drop_last()[j] == s[j]);
    }
}

/// `rindex()` is the last position of `c`: the byte is there, it is nowhere
/// after, and -1 means it is nowhere.
pub proof fn lemma_rindex(s: Seq<u8>, c: u8)
    ensures
        -1 <= rindex(s, c) < s.len(),
        rindex(s, c) >= 0 ==> s[rindex(s, c)] == c,
        forall|j: int| 0 <= j < s.len() && s[j] == c ==> j <= rindex(s, c),
    decreases s.len(),
{
    if s.len() > 0 && s.last() != c {
        lemma_rindex(s.drop_last(), c);
        assert(forall|j: int| 0 <= j < s.len() - 1 ==> s.drop_last()[j] == s[j]);
    }
}

// Lists of byte strings.
/// No string of the list is there twice.
pub open spec fn no_dups(s: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] != s[j]
}

/// `strv_uniq()`: each distinct entry once, where it first occurs.
pub open spec fn uniq_spec(s: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let r = uniq_spec(s.drop_last());
        if r.contains(s.last()) {
            r
        } else {
            r.push(s.last())
        }
    }
}

/// Removing duplicates never makes a list longer, and leaves a list
/// without duplicates as it is.
pub proof fn lemma_uniq_len(s: Seq<Seq<u8>>)
    ensures
        uniq_spec(s).len() <= s.len(),
        no_dups(s) ==> uniq_spec(s) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let head = s.drop_last();
        lemma_uniq_len(head);
        lemma_uniq(head);
        if no_dups(s) {
            assert(no_dups(head));
            if head.contains(s.last()) {
                let k = choose|k: int| 0 <= k < head.len() && head[k] == s.last();
                assert(s[k] == s[s.len() - 1]);
            }
            assert(head.push(s.last()) =~= s);
        }
    }
}

/// `uniq_spec()` has no entry twice, and has exactly the entries of its
/// input.
pub proof fn lemma_uniq(s: Seq<Seq<u8>>)
    ensures
        no_dups(uniq_spec(s)),
        forall|x: Seq<u8>| uniq_spec(s).contains(x) <==> s.contains(x),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        let r = uniq_spec(t);
        lemma_uniq(t);
        assert forall|x: Seq<u8>| uniq_spec(s).contains(x) <==> s.contains(x) by {
            if s.contains(x) {
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                if i < s.len() - 1 {
                    assert(t[i] == x);
                    assert(t.contains(x));
                }
            }
            if t.contains(x) {
                let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
                assert(s[i] == x);
            }
            if !r.contains(s.last()) {
                let u = r.push(s.last());
                assert(u[r.len() as int] == s.last());
                if r.contains(x) {
                    let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
                    assert(u[i] == x);
                }
            } else {
                assert(s[s.len() - 1] == s.last());
            }
        }
    }
}

/// Whether `x` is one of the strings of `l`.
pub fn contains(l: &Vec<Vec<u8>>, x: &[u8]) -> (r: bool)
    ensures
        r == views(l@).contains(x@),
{
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
            forall|j: int| 0 <= j < i ==> views(l@)[j] != x@,
        decreases l.len() - i,
    {
        if bytes_eq(l[i].as_slice(), x) {
            assert(views(l@)[i as int] == x@);
            return true;
        }
        i += 1;
    }
    false
}

/// `strv_uniq()`.
// port: src/basic/strv.c strv_uniq tested=resolve_differential
pub fn uniq(l: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures
        views(r@) == uniq_spec(views(l@)),
        no_dups(views(r@)),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    assert(views(l@).subrange(0, 0) =~= Seq::<Seq<u8>>::empty());
    assert(views(out@) =~= Seq::<Seq<u8>>::empty());
    while i < l.len()
        invariant
            i <= l.len(),
            views(out@) == uniq_spec(views(l@).subrange(0, i as int)),
        decreases l.len() - i,
    {
        assert(views(l@).subrange(0, i + 1).drop_last() =~= views(l@).subrange(0, i as int));
        assert(views(l@).subrange(0, i + 1).last() == l[i as int]@);
        if !contains(&out, l[i].as_slice()) {
            let x = to_vec(l[i].as_slice());
            proof {
                lemma_views_push(out@, x);
            }
            out.push(x);
        }
        i += 1;
    }
    assert(views(l@).subrange(0, l.len() as int) =~= views(l@));
    proof {
        lemma_uniq(views(l@));
    }
    out
}

} // verus!
