// SPDX-License-Identifier: LGPL-2.1-or-later
//! The order of byte strings, which is that of `memcmp()` with the shorter
//! one first, and whether a list of byte strings has the same one twice.
//!
//! Nothing here follows an upstream function. The code sits in `verus!`
//! and is checked by [Verus]. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends. That includes the sort of the standard
//!   library, which may panic when it is given an order that is not
//!   total: `lemma_order_total` shows that this one is;
//! - [`compare`] returns `order()`, which calls two strings equal exactly
//!   when they are the same bytes (`lemma_order_equal`);
//! - [`all_distinct`] says yes exactly when no two of the strings are the
//!   same.
//!
//! Not proved: how many steps [`all_distinct`] takes. It compares each
//! string with the one before it and is done if they rise; otherwise it
//! sorts them, in O(n log n) comparisons (`sort_unstable()`, also in the
//! worst case).
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(clippy::indexing_slicing)]

use core::cmp::Ordering;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_ord, obeys_cmp_partial_ord, obeys_partial_cmp_spec_properties};
#[cfg(verus_keep_ghost)]
use vstd::laws_eq::obeys_eq_spec_properties;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{OrdSpec, OrdSpecImpl, PartialEqSpecImpl, PartialOrdSpecImpl};

verus! {

/// The order of `a` and `b`, whose first `i` bytes are the same.
pub open spec fn order_from(a: Seq<u8>, b: Seq<u8>, i: int) -> Ordering
    decreases a.len() - i,
{
    if i >= a.len() {
        if i >= b.len() {
            Ordering::Equal
        } else {
            Ordering::Less
        }
    } else if i >= b.len() {
        Ordering::Greater
    } else if a[i] < b[i] {
        Ordering::Less
    } else if a[i] > b[i] {
        Ordering::Greater
    } else {
        order_from(a, b, i + 1)
    }
}

pub open spec fn order(a: Seq<u8>, b: Seq<u8>) -> Ordering {
    order_from(a, b, 0)
}

proof fn lemma_order_equal_from(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        0 <= i <= a.len(),
        i <= b.len(),
        forall|k: int| 0 <= k < i ==> a[k] == b[k],
    ensures
        (order_from(a, b, i) == Ordering::Equal) == (a == b),
    decreases a.len() - i,
{
    if i < a.len() && i < b.len() && a[i] == b[i] {
        lemma_order_equal_from(a, b, i + 1);
    } else if i == a.len() && i == b.len() {
        assert(a =~= b);
    }
}

/// Only a string and itself are equal in the order.
pub proof fn lemma_order_equal(a: Seq<u8>, b: Seq<u8>)
    ensures
        (order(a, b) == Ordering::Equal) == (a == b),
{
    lemma_order_equal_from(a, b, 0);
}

proof fn lemma_order_total_from(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        (order_from(a, b, i) == Ordering::Less) == (order_from(b, a, i) == Ordering::Greater),
        (order_from(a, b, i) == Ordering::Greater) == (order_from(b, a, i) == Ordering::Less),
        order_from(a, b, i) == Ordering::Less && order_from(b, c, i) == Ordering::Less ==> order_from(a, c, i) == Ordering::Less,
        order_from(a, b, i) == Ordering::Greater && order_from(b, c, i) == Ordering::Greater ==> order_from(a, c, i)
            == Ordering::Greater,
    decreases a.len() - i,
{
    if i < a.len() {
        lemma_order_total_from(a, b, c, i + 1);
    }
}

/// The order is antisymmetric and transitive.
pub proof fn lemma_order_total(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    ensures
        (order(a, b) == Ordering::Less) == (order(b, a) == Ordering::Greater),
        (order(a, b) == Ordering::Greater) == (order(b, a) == Ordering::Less),
        order(a, b) == Ordering::Less && order(b, c) == Ordering::Less ==> order(a, c) == Ordering::Less,
        order(a, b) == Ordering::Greater && order(b, c) == Ordering::Greater ==> order(a, c) == Ordering::Greater,
{
    lemma_order_total_from(a, b, c, 0);
}

pub fn compare(a: &[u8], b: &[u8]) -> (r: Ordering)
    ensures
        r == order(a@, b@),
{
    let n = if a.len() < b.len() {
        a.len()
    } else {
        b.len()
    };
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n <= a.len(),
            n <= b.len(),
            n == a.len() || n == b.len(),
            order(a@, b@) == order_from(a@, b@, i as int),
        decreases n - i,
    {
        let x = a[i];
        let y = b[i];
        if x != y {
            return if x < y {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        i += 1;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// A byte string that sorts by [`compare`].
struct Key<'a> {
    bytes: &'a [u8],
}

#[cfg(verus_keep_ghost)]
impl<'a> PartialEqSpecImpl for Key<'a> {
    closed spec fn obeys_eq_spec() -> bool {
        true
    }

    closed spec fn eq_spec(&self, other: &Self) -> bool {
        self.bytes@ == other.bytes@
    }
}

#[cfg(verus_keep_ghost)]
impl<'a> PartialOrdSpecImpl for Key<'a> {
    closed spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    closed spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(order(self.bytes@, other.bytes@))
    }
}

#[cfg(verus_keep_ghost)]
impl<'a> OrdSpecImpl for Key<'a> {
    closed spec fn obeys_cmp_spec() -> bool {
        true
    }

    closed spec fn cmp_spec(&self, other: &Self) -> Ordering {
        order(self.bytes@, other.bytes@)
    }
}

impl<'a> PartialEq for Key<'a> {
    fn eq(&self, other: &Self) -> bool {
        proof {
            lemma_order_equal(self.bytes@, other.bytes@);
        }
        matches!(compare(self.bytes, other.bytes), Ordering::Equal)
    }
}

impl<'a> Eq for Key<'a> {

}

impl<'a> PartialOrd for Key<'a> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<'a> Ord for Key<'a> {
    fn cmp(&self, other: &Self) -> Ordering {
        compare(self.bytes, other.bytes)
    }
}

/// The order is one that the standard library's sort takes.
proof fn lemma_key_obeys_cmp<'a>()
    ensures
        obeys_cmp::<Key<'a>>(),
{
    reveal(obeys_eq_spec_properties);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    assert forall|a: Seq<u8>, b: Seq<u8>| (#[trigger] order(a, b) == Ordering::Equal) == (a == b) by {
        lemma_order_equal(a, b);
    }
    assert forall|a: Seq<u8>, b: Seq<u8>|
        (#[trigger] order(a, b) == Ordering::Less) == (order(b, a) == Ordering::Greater) by {
        lemma_order_total(a, b, a);
    }
    assert forall|a: Seq<u8>, b: Seq<u8>, c: Seq<u8>|
        #![trigger order(a, b), order(b, c)]
        (order(a, b) == Ordering::Less && order(b, c) == Ordering::Less ==> order(a, c) == Ordering::Less) && (order(a, b)
            == Ordering::Greater && order(b, c) == Ordering::Greater ==> order(a, c) == Ordering::Greater) by {
        lemma_order_total(a, b, c);
    }
}

/// No two of the strings are the same.
pub open spec fn distinct(s: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> s[i] != s[j]
}

/// The contents of a list of slices.
pub open spec fn contents(s: Seq<&[u8]>) -> Seq<Seq<u8>> {
    Seq::new(s.len(), |i: int| s[i]@)
}

/// Each string comes after the one before it.
spec fn rising(s: Seq<Key>) -> bool {
    forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i < s.len() && j == i + 1 && j < s.len() ==> order(s[i].bytes@, s[j].bytes@) == Ordering::Less
}

/// Strings that rise from one to the next are all different.
proof fn lemma_rising(s: Seq<Key>, i: int, j: int)
    requires
        rising(s),
        0 <= i < j < s.len(),
    ensures
        order(s[i].bytes@, s[j].bytes@) == Ordering::Less,
        s[i].bytes@ != s[j].bytes@,
    decreases j - i,
{
    assert(order(s[j - 1].bytes@, s[j].bytes@) == Ordering::Less);
    if i < j - 1 {
        lemma_rising(s, i, j - 1);
        lemma_order_total(s[i].bytes@, s[j - 1].bytes@, s[j].bytes@);
    }
    lemma_order_equal(s[i].bytes@, s[j].bytes@);
}

/// If the strings of `t` are all different, so are those of `s`, which has
/// the same strings in another order.
proof fn lemma_distinct_permuted(s: Seq<Key>, t: Seq<Key>)
    requires
        s.to_multiset() == t.to_multiset(),
        keys_distinct(t),
    ensures
        keys_distinct(s),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(t.no_duplicates());
    t.lemma_multiset_has_no_duplicates();
    s.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() implies s[i].bytes@ != s[j].bytes@ by {
        assert(s.to_multiset().count(s[i]) > 0);
        assert(s.to_multiset().count(s[j]) > 0);
        assert(t.contains(s[i]));
        assert(t.contains(s[j]));
        let p = choose|p: int| 0 <= p < t.len() && t[p] == s[i];
        let q = choose|q: int| 0 <= q < t.len() && t[q] == s[j];
        assert(s[i] != s[j]);
        assert(p != q);
        if p < q {
            assert(t[p].bytes@ != t[q].bytes@);
        } else {
            assert(t[q].bytes@ != t[p].bytes@);
        }
    }
}

/// The strings of the keys are all different.
spec fn keys_distinct(s: Seq<Key>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> s[i].bytes@ != s[j].bytes@
}

/// No key comes before one that stands earlier.
spec fn keys_sorted(s: Seq<Key>) -> bool {
    forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i < j < s.len() ==> order(s[i].bytes@, s[j].bytes@) != Ordering::Greater
}

/// Whether sorted keys are all different: two that are the same are next
/// to each other.
fn sorted_distinct(keys: &[Key]) -> (r: bool)
    requires
        keys_sorted(keys@),
    ensures
        r == keys_distinct(keys@),
{
    let mut j = 1;
    while j < keys.len()
        invariant
            1 <= j,
            keys_sorted(keys@),
            forall|a: int, b: int|
                #![trigger keys[a], keys[b]]
                0 <= a && b == a + 1 && b < j && b < keys.len() ==> order(keys[a].bytes@, keys[b].bytes@) == Ordering::Less,
        decreases keys.len() - j,
    {
        let (a, b) = (keys[j - 1].bytes, keys[j].bytes);
        proof {
            lemma_order_equal(a@, b@);
            assert(order(keys[j - 1].bytes@, keys[j as int].bytes@) != Ordering::Greater);
        }
        if matches!(compare(a, b), Ordering::Equal) {
            return false;
        }
        j += 1;
    }
    proof {
        assert(rising(keys@));
        assert forall|a: int, b: int|
            #![trigger keys[a], keys[b]]
            0 <= a < b < keys.len() implies keys[a].bytes@ != keys[b].bytes@ by {
            lemma_rising(keys@, a, b);
        }
    }
    true
}

/// Sorts the keys.
fn sort(keys: &mut Vec<Key>)
    ensures
        final(keys).len() == old(keys).len(),
        final(keys)@.to_multiset() == old(keys)@.to_multiset(),
        keys_sorted(final(keys)@),
{
    proof {
        lemma_key_obeys_cmp();
    }
    keys.as_mut_slice().sort_unstable();
}

/// Whether each string comes after the one before it.
fn is_rising(strings: &[&[u8]]) -> (r: bool)
    ensures
        r ==> forall|i: int, j: int|
            #![trigger strings[i], strings[j]]
            0 <= i < strings.len() && j == i + 1 && j < strings.len() ==> order(strings[i]@, strings[j]@) == Ordering::Less,
{
    let mut j = 1;
    while j < strings.len()
        invariant
            1 <= j,
            forall|a: int, b: int|
                #![trigger strings[a], strings[b]]
                0 <= a && b == a + 1 && b < j && b < strings.len() ==> order(strings[a]@, strings[b]@) == Ordering::Less,
        decreases strings.len() - j,
    {
        if !matches!(compare(strings[j - 1], strings[j]), Ordering::Less) {
            return false;
        }
        j += 1;
    }
    true
}

/// The strings as keys.
spec fn as_keys(s: Seq<&[u8]>) -> Seq<Key> {
    Seq::new(s.len(), |i: int| Key { bytes: s[i] })
}

proof fn lemma_as_keys(s: Seq<&[u8]>)
    ensures
        keys_distinct(as_keys(s)) == distinct(contents(s)),
{
    let t = as_keys(s);
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] contents(s)[k] == t[k].bytes@ by {}
    if keys_distinct(t) {
        assert forall|a: int, b: int|
            #![trigger contents(s)[a], contents(s)[b]]
            0 <= a < b < s.len() implies contents(s)[a] != contents(s)[b] by {
            assert(t[a].bytes@ != t[b].bytes@);
        }
    }
    if distinct(contents(s)) {
        assert forall|a: int, b: int|
            #![trigger t[a], t[b]]
            0 <= a < b < s.len() implies t[a].bytes@ != t[b].bytes@ by {
            assert(contents(s)[a] != contents(s)[b]);
        }
    }
}

/// Whether no two of the strings are the same.
pub fn all_distinct(strings: &[&[u8]]) -> (r: bool)
    ensures
        r == distinct(contents(strings@)),
{
    let ghost before = as_keys(strings@);
    proof {
        lemma_as_keys(strings@);
    }
    // Strings in rising order are all different; only others are sorted.
    if is_rising(strings) {
        proof {
            assert forall|a: int, b: int|
                #![trigger before[a], before[b]]
                0 <= a < before.len() && b == a + 1 && b < before.len() implies order(before[a].bytes@, before[b].bytes@)
                == Ordering::Less by {
                assert(order(strings[a]@, strings[b]@) == Ordering::Less);
            }
            assert(rising(before));
            assert forall|a: int, b: int|
                #![trigger before[a], before[b]]
                0 <= a < b < before.len() implies before[a].bytes@ != before[b].bytes@ by {
                lemma_rising(before, a, b);
            }
        }
        return true;
    }
    let mut keys: Vec<Key> = Vec::with_capacity(strings.len());
    let mut i = 0;
    while i < strings.len()
        invariant
            i <= strings.len(),
            keys.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] keys[k] == (Key { bytes: strings[k] }),
        decreases strings.len() - i,
    {
        keys.push(Key { bytes: strings[i] });
        i += 1;
    }
    assert(keys@ =~= before);
    sort(&mut keys);
    let r = sorted_distinct(keys.as_slice());
    proof {
        if keys_distinct(keys@) {
            lemma_distinct_permuted(before, keys@);
        }
        if keys_distinct(before) {
            lemma_distinct_permuted(keys@, before);
        }
    }
    r
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn order_is_that_of_slices() {
        let strings: &[&[u8]] = &[b"", b"\0", b"a", b"a\0", b"ab", b"abc", b"b", b"\xff", b"\xff\xff"];
        for a in strings {
            for b in strings {
                assert_eq!(compare(a, b), a.cmp(b));
            }
        }
    }

    #[test]
    fn distinct_strings() {
        assert!(all_distinct(&[]));
        assert!(all_distinct(&[b""]));
        assert!(!all_distinct(&[b"", b""]));
        assert!(all_distinct(&[b"a", b"b", b"ab"]));
        assert!(!all_distinct(&[b"a", b"b", b"c", b"a"]));
        assert!(!all_distinct(&[b"b", b"a", b"b"]));
    }
}
