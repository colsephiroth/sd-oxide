// SPDX-License-Identifier: LGPL-2.1-or-later
//! Calendar expressions, the values of `OnCalendar=`: parsing, the
//! normalized form and its text, ported from `src/shared/calendarspec.c`
//! of systemd v263.
//!
//! - [`calendar_spec_from_string`] is `calendar_spec_from_string_full()`
//!   with what it reads from its surroundings passed in: the names of the
//!   local time zone ([`LocalZone`], C's `tzname[]`) and whether the last
//!   word names a time zone of the system (`timezone_is_valid()`, here
//!   [`timezone_is_valid`], which opens the file);
//! - [`calendar_spec_to_string`] is `calendar_spec_to_string()`;
//! - [`calendar_spec_valid`], [`calendar_spec_weekday_conflicts`] and
//!   [`calendar_spec_next_usec`] are the functions of those names.
//!
//! A chain of components, a linked list upstream, is a `Vec` here. The
//! parser appends where upstream prepends; the order of a chain is not
//! looked at before it is normalized, which sorts it.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - a normalized chain is sorted by start, stop and repeat, strictly, so
//!   it has no two equal components, and it holds exactly the components
//!   that were given, each normalized: nothing is lost and nothing is
//!   added ([`normalize_chain`]);
//! - a normalized component has no stop or a stop after its start, and
//!   where it has both a stop and a repeat value, the stop is reached by
//!   whole steps (`lemma_norm_component`);
//! - [`chain_valid`] returns exactly `chain_valid_spec()`, the bounds
//!   upstream checks, and with them every component of a specification
//!   that [`calendar_spec_from_string`] returns lies within the field's
//!   range (`lemma_valid_bounds`): the years 1970 to 2199, months 1 to 12,
//!   days 1 to 31, or 1 to 28 when counted from the end of the month,
//!   hours 0 to 23, minutes 0 to 59, and less than 60 seconds. Upstream
//!   is stricter than that for a list of days counted from the end of
//!   the month, and so is this (`valid_to_spec()`;
//!   docs/upstream-issues.md, 30);
//! - a number is read as its digits say, and of seconds the fraction adds
//!   less than one second or exactly one (`parse_component_decimal`).
//!
//! Not proved, and compared with v263 by the differential test
//! (`tests/calendar_differential.rs`): that the parser accepts what
//! upstream's accepts, the text of the normalized form, and the next
//! elapse.
//!
//! Local time: [`calendar_spec_next_usec`] computes in UTC, in the local
//! time zone or in the zone the expression names, with the port of
//! glibc's time zone code in [`sd_verified::tz`] and the state of
//! [`crate::localtime::Clock`] in place of the C library's. Two states of
//! that code are not followed, and answer [`Next::Unsupported`]
//! ([`tz_supported`]).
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
// The shapes below are the ones Verus reads most easily; the proofs are
// written against them.
#![allow(clippy::ptr_arg, clippy::single_match, clippy::collapsible_match, clippy::manual_map)]
#![allow(clippy::vec_init_then_push, clippy::type_complexity)]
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
    clippy::question_mark,
    clippy::needless_range_loop,
    clippy::comparison_chain,
    clippy::too_many_arguments
)]

use crate::parse::{EINVAL, ERANGE};
use sd_verified::ascii::*;
use sd_verified::bytes::*;
use sd_verified::civil::*;
use sd_verified::num::*;
use sd_verified::tz::{self, Tz};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const ENOBUFS: i32 = 105;

pub const ENOENT: i32 = 2;

pub const EDEADLK: i32 = 35;

/// `BITS_WEEKDAYS`: all seven days.
pub const BITS_WEEKDAYS: i32 = 127;

pub const MIN_YEAR: i32 = 1970;

pub const MAX_YEAR: i32 = 2199;

/// `CALENDARSPEC_COMPONENTS_MAX`
pub const COMPONENTS_MAX: usize = 240;

/// `USEC_PER_SEC` as the `int` the microsecond components are.
pub const USEC: i32 = 1000000;

/// `CalendarComponent` without its link: a single value (`stop` is -1 and
/// `repeat` is 0), a value repeated (`stop` is -1), or a range, with the
/// step in `repeat`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Component {
    pub start: i32,
    pub stop: i32,
    pub repeat: i32,
}

/// `CalendarSpec`
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CalendarSpec {
    /// Bit 0 is Monday. -1 for no restriction.
    pub weekdays_bits: i32,
    /// The days count back from the end of the month (`~`).
    pub end_of_month: bool,
    pub utc: bool,
    /// 0 or 1 where the expression names the local time zone without or
    /// with daylight saving time, -1 otherwise.
    pub dst: i32,
    pub timezone: Option<Vec<u8>>,
    pub year: Vec<Component>,
    pub month: Vec<Component>,
    pub day: Vec<Component>,
    pub hour: Vec<Component>,
    pub minute: Vec<Component>,
    pub microsecond: Vec<Component>,
}

/// The two names of the local time zone, as `get_tzname(false)` and
/// `get_tzname(true)` give them: `None` for a name that is empty.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LocalZone {
    pub std: Option<Vec<u8>>,
    pub dst: Option<Vec<u8>>,
}

// ---------------------------------------------------------------------------
// Bytes.
// ---------------------------------------------------------------------------
/// The byte at `i`, or the NUL that ends a C string.
pub open spec fn at_spec(s: Seq<u8>, i: int) -> u8 {
    if 0 <= i < s.len() {
        s[i]
    } else {
        0
    }
}

fn at(s: &[u8], i: usize) -> (r: u8)
    ensures
        r == at_spec(s@, i as int),
        r != 0 ==> i < s.len(),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

fn is_digit(c: u8) -> (r: bool)
    ensures
        r == (b'0' <= c && c <= b'9'),
{
    b'0' <= c && c <= b'9'
}

/// `strspn(s + p, " ")`, as the index it leads to.
fn skip_sp(s: &[u8], p: usize) -> (r: usize)
    requires
        p <= s.len(),
    ensures
        p <= r <= s.len(),
{
    let mut i = p;
    while i < s.len() && s[i] == b' '
        invariant
            p <= i <= s.len(),
        decreases s.len() - i,
    {
        i += 1;
    }
    i
}

/// Whether `s[p..]` starts with `lit[from..to]`, ASCII case ignored.
pub fn prefix_nocase(s: &[u8], p: usize, lit: &[u8], from: usize, to: usize) -> (r: bool)
    requires
        from <= to <= lit.len(),
    ensures
        r ==> p + (to - from) <= s.len(),
{
    if p > s.len() || to - from > s.len() - p {
        return false;
    }
    let mut i = 0;
    while i < to - from
        invariant
            i <= to - from,
            from <= to <= lit.len(),
            p + (to - from) <= s.len(),
        decreases to - from - i,
    {
        if lower(s[p + i]) != lower(lit[from + i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `endswith_no_case()`: where the suffix starts.
fn suffix_nocase(s: &[u8], lit: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(e) ==> e + lit.len() == s.len(),
{
    if lit.len() > s.len() {
        return None;
    }
    let e = s.len() - lit.len();
    if prefix_nocase(s, e, lit, 0, lit.len()) {
        Some(e)
    } else {
        None
    }
}

/// `strcaseeq()` with a word in lower case.
fn word_is(s: &[u8], lit: &[u8]) -> bool {
    eq_nocase(s, lit)
}

// ---------------------------------------------------------------------------
// Normalizing.
// ---------------------------------------------------------------------------
/// The order `component_compare()` sorts by.
pub open spec fn component_lt(a: Component, b: Component) -> bool {
    a.start < b.start || (a.start == b.start && (a.stop < b.stop || (a.stop == b.stop && a.repeat
        < b.repeat)))
}

fn component_less(a: &Component, b: &Component) -> (r: bool)
    ensures
        r == component_lt(*a, *b),
{
    a.start < b.start || (a.start == b.start && (a.stop < b.stop || (a.stop == b.stop && a.repeat
        < b.repeat)))
}

/// Sorted, and no two components equal.
pub open spec fn chain_sorted(c: Seq<Component>) -> bool {
    forall|i: int, j: int| 0 <= i < j < c.len() ==> component_lt(#[trigger] c[i], #[trigger] c[j])
}

/// `x` is one of the first `n` components of `v`, normalized.
pub open spec fn from_input(x: Component, v: Seq<Component>, n: int) -> bool {
    exists|k: int| 0 <= k < n && x == norm_component_spec(#[trigger] v[k])
}

/// What `normalize_chain()` makes of one component.
pub open spec fn norm_component_spec(c: Component) -> Component {
    let stop = if c.stop > c.start && c.repeat > 0 {
        (c.stop - (c.stop - c.start) % (c.repeat as int)) as i32
    } else {
        c.stop
    };
    if c.start == stop {
        Component { start: c.start, stop: -1i32, repeat: 0i32 }
    } else {
        Component { start: c.start, stop, repeat: c.repeat }
    }
}

/// A normalized component is a single value, or its stop lies after its
/// start; a range with a step ends on a step.
pub proof fn lemma_norm_component(c: Component)
    requires
        c.start >= 0,
        c.stop >= -1,
        c.repeat >= 0,
    ensures
        ({
            let n = norm_component_spec(c);
            &&& n.start == c.start
            &&& -1 <= n.stop <= c.stop
            &&& n.stop != n.start
            &&& (n.repeat == c.repeat || n.repeat == 0)
            &&& n.stop > n.start && n.repeat > 0 ==> (n.stop - n.start) % (n.repeat as int) == 0
                && c.stop - n.stop < n.repeat
        }),
{
    if c.stop > c.start && c.repeat > 0 {
        let len = c.stop - c.start;
        let rep = c.repeat as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, rep);
        vstd::arithmetic::div_mod::lemma_mod_bound(len, rep);
        let stop = c.stop - len % rep;
        assert(stop - c.start == rep * (len / rep));
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(len / rep, rep);
        assert((rep * (len / rep)) % rep == 0) by {
            vstd::arithmetic::mul::lemma_mul_is_commutative(rep, len / rep);
        }
    }
}

fn norm_component(c: &Component) -> (r: Component)
    ensures
        r == norm_component_spec(*c),
{
    // While counting the chain, upstream also normalizes 'stop' so that the
    // length of the range is a multiple of 'repeat'.
    let stop = if c.stop > c.start && c.repeat > 0 {
        let len = c.stop as i64 - c.start as i64;
        let m = len % (c.repeat as i64);
        assert(0 <= m <= len) by {
            vstd::arithmetic::div_mod::lemma_mod_bound(len as int, c.repeat as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len as int, c.repeat as int);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(len as int, c.repeat as int);
            vstd::arithmetic::mul::lemma_mul_nonnegative(c.repeat as int, len as int / (c.repeat as int));
        }
        (c.stop as i64 - m) as i32
    } else {
        c.stop
    };
    // Upstream also drops a repeat value that cannot be reached once
    // (start + repeat > stop); after the line above a stop that lies after
    // the start is at least one step away, so only the other half of its
    // test is left: a range from a value to itself is that value.
    if c.start == stop {
        Component { start: c.start, stop: -1, repeat: 0 }
    } else {
        Component { start: c.start, stop, repeat: c.repeat }
    }
}

/// `normalize_chain()`: each component normalized, then sorted, and equal
/// ones dropped.
// port: src/shared/calendarspec.c normalize_chain tested=calendar_differential
// port: src/shared/calendarspec.c component_compare tested=calendar_differential
pub fn normalize_chain(v: &Vec<Component>) -> (out: Vec<Component>)
    ensures
        chain_sorted(out@),
        forall|k: int| 0 <= k < v.len() ==> out@.contains(norm_component_spec(#[trigger] v[k])),
        forall|j: int| 0 <= j < out.len() ==> from_input(#[trigger] out[j], v@, v.len() as int),
        out.len() <= v.len(),
{
    let mut out: Vec<Component> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            out.len() <= i,
            chain_sorted(out@),
            forall|k: int| 0 <= k < i ==> out@.contains(norm_component_spec(#[trigger] v[k])),
            forall|j: int| 0 <= j < out.len() ==> from_input(#[trigger] out[j], v@, i as int),
        decreases v.len() - i,
    {
        let c = norm_component(&v[i]);
        let mut pos = 0;
        while pos < out.len() && component_less(&out[pos], &c)
            invariant
                pos <= out.len(),
                forall|j: int| 0 <= j < pos ==> component_lt(#[trigger] out[j], c),
            decreases out.len() - pos,
        {
            pos += 1;
        }
        let ghost before = out@;
        proof {
            assert(from_input(c, v@, i + 1)) by {
                assert(c == norm_component_spec(v[i as int]));
            }
            assert forall|j: int| 0 <= j < before.len() implies from_input(
                #[trigger] before[j],
                v@,
                i + 1,
            ) by {
                assert(from_input(before[j], v@, i as int));
                let k = choose|k: int| 0 <= k < i && before[j] == norm_component_spec(#[trigger] v[k]);
                assert(0 <= k < i + 1 && before[j] == norm_component_spec(v[k]));
            }
        }
        if pos < out.len() && out[pos].start == c.start && out[pos].stop == c.stop && out[pos].repeat
            == c.repeat {
            assert(out[pos as int] == c);
            assert(out@.contains(c));
        } else {
            out.insert(pos, c);
            proof {
                let after = out@;
                assert(after == before.insert(pos as int, c));
                assert(after[pos as int] == c);
                assert(forall|j: int| 0 <= j < pos ==> after[j] == before[j]);
                assert(forall|j: int| pos < j < after.len() ==> after[j] == before[j - 1]);
                // What stood at pos is neither less than c nor c, so it
                // is greater, and so is everything after it.
                assert forall|a: int, b: int| 0 <= a < b < after.len() implies component_lt(
                    #[trigger] after[a],
                    #[trigger] after[b],
                ) by {
                    if b < pos {
                    } else if b == pos {
                    } else if a == pos {
                        assert(!component_lt(before[pos as int], c));
                        assert(before[pos as int] != c);
                        if b - 1 > pos {
                            assert(component_lt(before[pos as int], before[b - 1]));
                        }
                    } else if a < pos {
                        assert(component_lt(before[a], before[b - 1]));
                    } else {
                        assert(component_lt(before[a - 1], before[b - 1]));
                    }
                }
                assert forall|k: int| 0 <= k < i implies after.contains(
                    norm_component_spec(#[trigger] v[k]),
                ) by {
                    let x = norm_component_spec(v[k]);
                    assert(before.contains(x));
                    let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
                    if j < pos {
                        assert(after[j] == x);
                    } else {
                        assert(after[j + 1] == x);
                    }
                }
                assert forall|j: int| 0 <= j < after.len() implies from_input(
                    #[trigger] after[j],
                    v@,
                    i + 1,
                ) by {
                    if j == pos {
                        assert(after[j] == c);
                    } else if j < pos {
                        assert(after[j] == before[j]);
                    } else {
                        assert(after[j] == before[j - 1]);
                    }
                }
            }
        }
        i += 1;
    }
    out
}

/// `fix_year()`: 12 is 2012, 89 is 1989.
// port: src/shared/calendarspec.c fix_year tested=calendar_differential
fn fix_year(v: &Vec<Component>) -> (out: Vec<Component>)
    ensures
        out.len() == v.len(),
{
    let mut out: Vec<Component> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            out.len() == i,
        decreases v.len() - i,
    {
        let c = v[i];
        let start = if c.start >= 0 && c.start < 70 {
            c.start + 2000
        } else if c.start >= 70 && c.start < 100 {
            c.start + 1900
        } else {
            c.start
        };
        let stop = if c.stop >= 0 && c.stop < 70 {
            c.stop + 2000
        } else if c.stop >= 70 && c.stop < 100 {
            c.stop + 1900
        } else {
            c.stop
        };
        out.push(Component { start, stop, repeat: c.repeat });
        i += 1;
    }
    out
}

fn is_utc(z: &Vec<u8>) -> bool {
    z.len() == 3 && z[0] == b'U' && z[1] == b'T' && z[2] == b'C'
}

/// `calendar_spec_normalize()`
// port: src/shared/calendarspec.c calendar_spec_normalize tested=calendar_differential
fn calendar_spec_normalize(c: CalendarSpec) -> (r: CalendarSpec)
    ensures
        chain_sorted(r.year@),
        chain_sorted(r.month@),
        chain_sorted(r.day@),
        chain_sorted(r.hour@),
        chain_sorted(r.minute@),
        chain_sorted(r.microsecond@),
{
    let mut utc = c.utc;
    let timezone = match c.timezone {
        Some(z) => {
            if is_utc(&z) {
                utc = true;
                None
            } else {
                Some(z)
            }
        },
        None => None,
    };
    let weekdays_bits = if c.weekdays_bits <= 0 || c.weekdays_bits >= BITS_WEEKDAYS {
        -1
    } else {
        c.weekdays_bits
    };
    let end_of_month = c.end_of_month && c.day.len() > 0;
    let year = normalize_chain(&fix_year(&c.year));
    let month = normalize_chain(&c.month);
    let day = normalize_chain(&c.day);
    let hour = normalize_chain(&c.hour);
    let minute = normalize_chain(&c.minute);
    let microsecond = normalize_chain(&c.microsecond);
    CalendarSpec {
        weekdays_bits,
        end_of_month,
        utc,
        dst: c.dst,
        timezone,
        year,
        month,
        day,
        hour,
        minute,
        microsecond,
    }
}

// ---------------------------------------------------------------------------
// Validity.
// ---------------------------------------------------------------------------
/// What `chain_valid()` asks of one component of a field that runs from
/// `from` to `to`.
pub open spec fn component_valid_spec(c: Component, from: int, to: int, end_of_month: bool) -> bool {
    &&& from <= c.start <= to
    &&& c.repeat <= to - from
    &&& if c.stop >= 0 {
        from <= c.stop <= to && c.start + c.repeat <= c.stop
    } else if end_of_month {
        c.start - c.repeat >= from
    } else {
        c.start + c.repeat <= to
    }
}

/// The upper bound `chain_valid()` holds the component at index `i`
/// against. Counted from the end of the month, a day may be at most 28;
/// upstream takes the 3 off again at every step of its recursion, so the
/// second component may be at most 25, the third 22, and so on
/// (docs/upstream-issues.md, 30).
pub open spec fn valid_to_spec(to: int, i: int, end_of_month: bool) -> int {
    if end_of_month {
        to - 3 * (i + 1)
    } else {
        to
    }
}

pub open spec fn chain_valid_spec(c: Seq<Component>, from: int, to: int, end_of_month: bool) -> bool {
    forall|i: int|
        0 <= i < c.len() ==> component_valid_spec(
            #[trigger] c[i],
            from,
            valid_to_spec(to, i, end_of_month),
            end_of_month,
        )
}

/// `chain_valid()`. The chain is looked at in its order, which after
/// [`normalize_chain`] is upstream's.
// port: src/shared/calendarspec.c chain_valid tested=calendar_differential
pub fn chain_valid(c: &Vec<Component>, from: i32, to: i32, end_of_month: bool) -> (r: bool)
    requires
        0 <= from <= to,
    ensures
        r == chain_valid_spec(c@, from as int, to as int, end_of_month),
{
    let from2 = from as i64;
    let mut to2: i64 = to as i64;
    let mut i = 0;
    while i < c.len()
        invariant
            i <= c.len(),
            0 <= from2 == from,
            to2 == if end_of_month {
                to - 3 * i
            } else {
                to as int
            },
            to2 >= 0,
            forall|j: int|
                0 <= j < i ==> component_valid_spec(
                    #[trigger] c[j],
                    from as int,
                    valid_to_spec(to as int, j, end_of_month),
                    end_of_month,
                ),
        decreases c.len() - i,
    {
        // Forbid dates more than 28 days from the end of the month
        if end_of_month {
            to2 -= 3;
        }
        assert(to2 == valid_to_spec(to as int, i as int, end_of_month));
        let start = c[i].start as i64;
        let stop = c[i].stop as i64;
        let repeat = c[i].repeat as i64;
        if start < from2 || start > to2 {
            return false;
        }
        // Avoid overly large values that could cause overflow
        if repeat > to2 - from2 {
            return false;
        }
        // c->repeat must be short enough so at least one repetition may
        // occur before the end of the interval. For dates scheduled
        // relative to the end of the month, c->start and c->stop
        // correspond to the Nth last day of the month.
        if stop >= 0 {
            if stop < from2 || stop > to2 {
                return false;
            }
            if start + repeat > stop {
                return false;
            }
        } else {
            if end_of_month && start - repeat < from2 {
                return false;
            }
            if !end_of_month && start + repeat > to2 {
                return false;
            }
        }
        i += 1;
    }
    true
}

pub open spec fn spec_valid_spec(c: CalendarSpec) -> bool {
    &&& c.weekdays_bits <= BITS_WEEKDAYS
    &&& chain_valid_spec(c.year@, MIN_YEAR as int, MAX_YEAR as int, false)
    &&& chain_valid_spec(c.month@, 1, 12, false)
    &&& chain_valid_spec(c.day@, 1, 31, c.end_of_month)
    &&& chain_valid_spec(c.hour@, 0, 23, false)
    &&& chain_valid_spec(c.minute@, 0, 59, false)
    &&& chain_valid_spec(c.microsecond@, 0, 60 * USEC - 1, false)
}

/// `calendar_spec_valid()`
// port: src/shared/calendarspec.c calendar_spec_valid tested=calendar_differential
pub fn calendar_spec_valid(c: &CalendarSpec) -> (r: bool)
    ensures
        r == spec_valid_spec(*c),
{
    if c.weekdays_bits > BITS_WEEKDAYS {
        return false;
    }
    if !chain_valid(&c.year, MIN_YEAR, MAX_YEAR, false) {
        return false;
    }
    if !chain_valid(&c.month, 1, 12, false) {
        return false;
    }
    if !chain_valid(&c.day, 1, 31, c.end_of_month) {
        return false;
    }
    if !chain_valid(&c.hour, 0, 23, false) {
        return false;
    }
    if !chain_valid(&c.minute, 0, 59, false) {
        return false;
    }
    if !chain_valid(&c.microsecond, 0, 60 * USEC - 1, false) {
        return false;
    }
    true
}

/// Every value of a component of a valid chain lies in the field's range:
/// the start, the stop where there is one, and the step is no longer than
/// the field. Counted from the end of the month, a day is at most 28.
pub proof fn lemma_valid_bounds(c: Seq<Component>, from: int, to: int, end_of_month: bool, i: int)
    requires
        chain_valid_spec(c, from, to, end_of_month),
        0 <= i < c.len(),
    ensures
        from <= c[i].start <= to,
        end_of_month ==> c[i].start <= to - 3,
        c[i].stop < 0 || c[i].start + c[i].repeat <= c[i].stop <= to,
        c[i].repeat <= to - from,
{
    assert(component_valid_spec(c[i], from, valid_to_spec(to, i, end_of_month), end_of_month));
}

// ---------------------------------------------------------------------------
// The text of a specification.
// ---------------------------------------------------------------------------
/// The names of the days, one after the other, and where each starts. The
/// first three letters of each are its short name.
fn day_names() -> (r: ([u8; 50], [usize; 8]))
    ensures
        r.1[0] == 0,
        r.1[7] == 50,
        forall|i: int| 0 <= i < 7 ==> r.1[i] + 3 <= #[trigger] r.1[i + 1],
{
    (
        [
            b'M', b'o', b'n', b'd', b'a', b'y',
            b'T', b'u', b'e', b's', b'd', b'a', b'y',
            b'W', b'e', b'd', b'n', b'e', b's', b'd', b'a', b'y',
            b'T', b'h', b'u', b'r', b's', b'd', b'a', b'y',
            b'F', b'r', b'i', b'd', b'a', b'y',
            b'S', b'a', b't', b'u', b'r', b'd', b'a', b'y',
            b'S', b'u', b'n', b'd', b'a', b'y',
        ],
        [0, 6, 13, 22, 30, 36, 44, 50],
    )
}

/// `weekday_to_string()`: `Mon` to `Sun` for 0 to 6.
// port: src/basic/time-util.c weekday_to_string tested=calendar_differential
pub fn push_weekday(out: &mut Vec<u8>, x: usize)
    requires
        x < 7,
{
    let (names, starts) = day_names();
    let s = starts[x];
    proof {
        assert(starts[x as int] + 3 <= starts[x + 1]);
        lemma_starts_bound(starts@, x + 1);
    }
    out.push(names[s]);
    out.push(names[s + 1]);
    out.push(names[s + 2]);
}

/// `fprintf(f, "%0*i", width, v)`
pub fn push_int(out: &mut Vec<u8>, v: i32, width: usize)
    requires
        width <= 16,
{
    let mut digits: [u8; 12] = [0;12];
    let mut n: usize = 0;
    let mut mag: u64 = if v < 0 {
        (-(v as i64)) as u64
    } else {
        v as u64
    };
    let ghost mag0 = mag;
    loop
        invariant
            n <= 10,
            mag <= 2147483648,
            n >= 1 ==> mag <= 214748364,
            n >= 2 ==> mag <= 21474836,
            n >= 3 ==> mag <= 2147483,
            n >= 4 ==> mag <= 214748,
            n >= 5 ==> mag <= 21474,
            n >= 6 ==> mag <= 2147,
            n >= 7 ==> mag <= 214,
            n >= 8 ==> mag <= 21,
            n >= 9 ==> mag <= 2,
            n >= 10 ==> mag == 0,
        decreases 11 - n,
    {
        if n >= 10 {
            break;
        }
        digits[n] = b'0' + (mag % 10) as u8;
        n += 1;
        mag /= 10;
        if mag == 0 {
            break;
        }
    }
    let mut len = n;
    if v < 0 {
        out.push(b'-');
        len += 1;
    }
    while len < width
        invariant
            width <= 16,
        decreases width - len,
    {
        out.push(b'0');
        len += 1;
    }
    while n > 0
        invariant
            n <= 10,
        decreases n,
    {
        n -= 1;
        out.push(digits[n]);
    }
}

fn push_str(out: &mut Vec<u8>, s: &[u8]) {
    append(out, s);
}

/// `format_weekdays()`
// port: src/shared/calendarspec.c format_weekdays tested=calendar_differential
fn format_weekdays(out: &mut Vec<u8>, bits: i32)
    requires
        0 < bits <= BITS_WEEKDAYS,
{
    let mut need_comma = false;
    // l is the day a run started with, or 7 for upstream's -1.
    let mut l: usize = 7;
    let mut x: usize = 0;
    while x < 7
        invariant
            x <= 7,
            l == 7 || l < x,
        decreases 7 - x,
    {
        let set = ((bits >> (x as i32)) & 1) == 1;
        if set {
            if l == 7 {
                if need_comma {
                    out.push(b',');
                } else {
                    need_comma = true;
                }
                push_weekday(out, x);
                l = x;
            }
        } else if l < 7 {
            if x > l + 1 {
                if x > l + 2 {
                    out.push(b'.');
                    out.push(b'.');
                } else {
                    out.push(b',');
                }
                push_weekday(out, x - 1);
            }
            l = 7;
        }
        x += 1;
    }
    if l < 7 && x > l + 1 {
        if x > l + 2 {
            out.push(b'.');
            out.push(b'.');
        } else {
            out.push(b',');
        }
        push_weekday(out, x - 1);
    }
}

/// `chain_is_star()`: the whole chain can be written as `*`.
// port: src/shared/calendarspec.c chain_is_star tested=calendar_differential
fn chain_is_star(c: &Vec<Component>, usec: bool) -> bool {
    if c.len() == 0 {
        return true;
    }
    if usec {
        let mut i = 0;
        while i < c.len()
            invariant
                i <= c.len(),
            decreases c.len() - i,
        {
            if c[i].start == 0 && c[i].stop < 0 && c[i].repeat == USEC {
                return true;
            }
            i += 1;
        }
    }
    false
}

/// `fprintf(f, ".%06i", v)`
fn push_fraction(out: &mut Vec<u8>, v: i32) {
    out.push(b'.');
    push_int(out, v, 6);
}

/// `format_chain()`
// port: src/shared/calendarspec.c format_chain tested=calendar_differential
// port: src/shared/calendarspec.c _format_chain tested=calendar_differential
fn format_chain(out: &mut Vec<u8>, space: usize, c: &Vec<Component>, usec: bool)
    requires
        space <= 16,
{
    let d: i32 = if usec {
        USEC
    } else {
        1
    };
    if chain_is_star(c, usec) {
        out.push(b'*');
        return;
    }
    let mut i = 0;
    while i < c.len()
        invariant
            i <= c.len(),
            space <= 16,
            d == 1 || d == USEC,
        decreases c.len() - i,
    {
        if i > 0 {
            out.push(b',');
        }
        let start = c[i].start;
        let stop = c[i].stop;
        let repeat = c[i].repeat;
        push_int(out, start / d, space);
        if start % d > 0 {
            push_fraction(out, start % d);
        }
        if stop > 0 {
            out.push(b'.');
            out.push(b'.');
            push_int(out, stop / d, space);
        }
        if stop % d > 0 {
            push_fraction(out, stop % d);
        }
        if repeat > 0 && !(stop > 0 && repeat == d) {
            out.push(b'/');
            push_int(out, repeat / d, 0);
        }
        if repeat % d > 0 {
            push_fraction(out, repeat % d);
        }
        i += 1;
    }
}

/// `calendar_spec_to_string()`. `zone` has the names of the local time
/// zone, for an expression that named one of them.
// port: src/shared/calendarspec.c calendar_spec_to_string tested=calendar_differential
pub fn calendar_spec_to_string(c: &CalendarSpec, zone: &LocalZone) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    if c.weekdays_bits > 0 && c.weekdays_bits <= BITS_WEEKDAYS {
        format_weekdays(&mut out, c.weekdays_bits);
        out.push(b' ');
    }
    format_chain(&mut out, 4, &c.year, false);
    out.push(b'-');
    format_chain(&mut out, 2, &c.month, false);
    out.push(if c.end_of_month {
        b'~'
    } else {
        b'-'
    });
    format_chain(&mut out, 2, &c.day, false);
    out.push(b' ');
    format_chain(&mut out, 2, &c.hour, false);
    out.push(b':');
    format_chain(&mut out, 2, &c.minute, false);
    out.push(b':');
    format_chain(&mut out, 2, &c.microsecond, true);
    if c.utc {
        out.push(b' ');
        out.push(b'U');
        out.push(b'T');
        out.push(b'C');
    } else {
        match &c.timezone {
            Some(z) => {
                out.push(b' ');
                push_str(&mut out, z.as_slice());
            },
            None => {
                // If daylight saving is explicitly on or off, show the
                // time zone used.
                let name = if c.dst == 0 {
                    &zone.std
                } else if c.dst == 1 {
                    &zone.dst
                } else {
                    &None
                };
                match name {
                    Some(z) => {
                        out.push(b' ');
                        push_str(&mut out, z.as_slice());
                    },
                    None => {},
                }
            },
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Parsing.
// ---------------------------------------------------------------------------
/// The day a name at `s[p..]` stands for, 0 for Monday, and the length of
/// the name: the long one where it is there, else the short one. This is
/// what the search through upstream's table of names finds first.
fn weekday_at(s: &[u8], p: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((nr, skip)) ==> nr < 7 && 3 <= skip && p + skip <= s.len(),
{
    let (names, starts) = day_names();
    let mut i: usize = 0;
    while i < 7
        invariant
            i <= 7,
            starts[0] == 0,
            starts[7] == 50,
            forall|k: int| 0 <= k < 7 ==> starts[k] + 3 <= #[trigger] starts[k + 1],
        decreases 7 - i,
    {
        let from = starts[i];
        let to = starts[i + 1];
        proof {
            // The names after this one are at least three letters each.
            assert(starts[i as int] + 3 <= starts[i + 1]);
            lemma_starts_bound(starts@, i + 1);
        }
        if prefix_nocase(s, p, names.as_slice(), from, to) {
            return Some((i, to - from));
        }
        if prefix_nocase(s, p, names.as_slice(), from, from + 3) {
            return Some((i, 3));
        }
        i += 1;
    }
    None
}

proof fn lemma_starts_bound(starts: Seq<usize>, k: int)
    requires
        starts.len() == 8,
        starts[7] == 50,
        forall|j: int| 0 <= j < 7 ==> starts[j] + 3 <= #[trigger] starts[j + 1],
        0 <= k <= 7,
    ensures
        starts[k] <= 50 - 3 * (7 - k),
    decreases 7 - k,
{
    if k < 7 {
        lemma_starts_bound(starts, k + 1);
        assert(starts[k] + 3 <= starts[k + 1]);
    }
}

/// `parse_weekdays()`: the bits of the days named, and where the rest of
/// the expression starts.
// port: src/shared/calendarspec.c parse_weekdays tested=calendar_differential
fn parse_weekdays(s: &[u8], start: usize) -> (r: Result<(i32, usize), i32>)
    requires
        start <= s.len(),
    ensures
        r matches Ok((bits, p)) ==> start <= p <= s.len() && 0 <= bits <= BITS_WEEKDAYS,
{
    let mut bits: i32 = 0;
    let mut p = start;
    // The day a range started with, or 7 for upstream's -1.
    let mut l: usize = 7;
    let mut first = true;
    loop
        invariant
            start <= p <= s.len(),
            0 <= bits <= BITS_WEEKDAYS,
            l <= 7,
        decreases s.len() - p,
    {
        let (nr, skip) = match weekday_at(s, p) {
            Some(x) => x,
            // Couldn't find this prefix, so let's assume the weekday was
            // not specified and let's continue with the date
            None => {
                if first {
                    return Ok((bits, p));
                }
                return Err(EINVAL);
            },
        };
        let after = at(s, p + skip);
        if !(after == 0 || after == b'-' || after == b'.' || after == b',' || after == b' ') {
            return Err(EINVAL);
        }
        bits = set_day(bits, nr);
        if l < 7 {
            if l > nr {
                return Err(EINVAL);
            }
            let mut j = l + 1;
            while j < nr
                invariant
                    j <= 7,
                    nr < 7,
                    0 <= bits <= BITS_WEEKDAYS,
                decreases 7 - j,
            {
                bits = set_day(bits, j);
                j += 1;
            }
        }
        p += skip;
        let c = at(s, p);
        // We reached the end of the string
        if c == 0 {
            return Ok((bits, p));
        }
        // We reached the end of the weekday spec part
        if c == b' ' {
            return Ok((bits, skip_sp(s, p)));
        }
        if c == b'.' {
            if l < 7 {
                return Err(EINVAL);
            }
            if at(s, p + 1) != b'.' {
                return Err(EINVAL);
            }
            l = nr;
            p += 2;
        } else if c == b'-' {
            // Support ranges with "-" for backwards compatibility
            if l < 7 {
                return Err(EINVAL);
            }
            l = nr;
            p += 1;
        } else if c == b',' {
            l = 7;
            p += 1;
        }
        // Allow a trailing comma but not an open range
        let c = at(s, p);
        if c == 0 || c == b' ' {
            if l < 7 {
                return Err(EINVAL);
            }
            return Ok((bits, skip_sp(s, p)));
        }
        first = false;
    }
}

fn set_day(bits: i32, nr: usize) -> (r: i32)
    requires
        0 <= bits <= BITS_WEEKDAYS,
        nr < 7,
    ensures
        0 <= r <= BITS_WEEKDAYS,
{
    let b: i32 = if nr == 0 {
        1
    } else if nr == 1 {
        2
    } else if nr == 2 {
        4
    } else if nr == 3 {
        8
    } else if nr == 4 {
        16
    } else if nr == 5 {
        32
    } else {
        64
    };
    let r = bits | b;
    assert(0 <= r <= 127) by (bit_vector)
        requires
            0 <= bits <= 127,
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32 || b == 64,
            r == bits | b,
    ;
    r
}

/// `parse_fractional_part_u()` for six digits: millionths, rounded by the
/// seventh digit, and where the digits end.
// port: src/basic/parse-util.c parse_fractional_part_u tested=calendar_differential
pub fn parse_fractional_part(s: &[u8], p: usize) -> (r: Result<(u32, usize), i32>)
    requires
        p <= s.len(),
    ensures
        r matches Ok((v, e)) ==> v <= 1000000 && p < e <= s.len(),
{
    if !is_digit(at(s, p)) {
        return Err(EINVAL);
    }
    let mut val: u32 = (s[p] - b'0') as u32;
    let ghost mut limit: int = 10;
    let mut q = p + 1;
    let mut i = 1;
    // accept any number of digits, strtoull is limited to 19
    while i < 6
        invariant
            1 <= i <= 6,
            p < q <= s.len(),
            val < limit,
            i == 1 ==> limit == 10,
            i == 2 ==> limit == 100,
            i == 3 ==> limit == 1000,
            i == 4 ==> limit == 10000,
            i == 5 ==> limit == 100000,
            i == 6 ==> limit == 1000000,
        decreases 6 - i,
    {
        if is_digit(at(s, q)) {
            val = val * 10 + (s[q] - b'0') as u32;
            q += 1;
        } else {
            // too few digits, pad with 0
            val *= 10;
        }
        proof {
            limit = limit * 10;
        }
        i += 1;
    }
    assert(val < 1000000);
    // maybe round up
    let c = at(s, q);
    if c >= b'5' && c <= b'9' {
        val += 1;
    }
    while q < s.len() && is_digit(s[q])
        invariant
            p < q <= s.len(),
        decreases s.len() - q,
    {
        q += 1;
    }
    Ok((val, q))
}

proof fn lemma_digits_end_ge(s: Seq<u8>, i: int)
    ensures
        digits_end(s, i, 10) >= i,
    decreases s.len() - i,
{
    if 0 <= i < s.len() && digit_spec(s[i]) < 10 {
        lemma_digits_end_ge(s, i + 1);
    }
}

/// `parse_component_decimal()`: a number, of seconds with a fraction,
/// and where it ends.
// port: src/shared/calendarspec.c parse_component_decimal tested=calendar_differential
// port: src/shared/calendarspec.c parse_one_number tested=calendar_differential
fn parse_component_decimal(s: &[u8], p: usize, usec: bool) -> (r: Result<(i32, usize), i32>)
    requires
        p <= s.len(),
    ensures
        r matches Ok((v, e)) ==> {
            let whole = digits_value(s@, p as int, digits_end(s@, p as int, 10), 10);
            &&& p < e <= s.len()
            &&& v >= 0
            &&& !usec ==> v == whole && e == digits_end(s@, p as int, 10)
            &&& usec ==> whole * 1000000 <= v <= whole * 1000000 + 1000000
        },
{
    if !is_digit(at(s, p)) {
        return Err(EINVAL);
    }
    let n = strtoull(s, p, 10);
    proof {
        // A digit is no white space and no sign: the number starts here.
        assert(!space_spec(s[p as int]));
        assert(skip_space(s@, p as int) == p);
        assert(scan_spec(s@, p as int, 10) == (p as int, 10int, false));
        assert(digit_spec(s[p as int]) < 10);
        lemma_digits_end_ge(s@, p + 1);
        assert(digits_end(s@, p as int, 10) == digits_end(s@, p + 1, 10));
    }
    if n.overflow {
        return Err(ERANGE);
    }
    let mut value = n.value;
    let mut e = n.end;
    if usec {
        value = match value.checked_mul(1000000) {
            Some(v) => v,
            None => return Err(ERANGE),
        };
        // One "." is a decimal point, but ".." is a range separator
        if at(s, e) == b'.' && at(s, e + 1) != b'.' {
            let (add, e2) = match parse_fractional_part(s, e + 1) {
                Ok(x) => x,
                Err(x) => return Err(x),
            };
            value = match value.checked_add(add as u64) {
                Some(v) => v,
                None => return Err(ERANGE),
            };
            e = e2;
        }
    }
    if value > i32::MAX as u64 {
        return Err(ERANGE);
    }
    Ok((value as i32, e))
}

/// `prepend_component()`, all of its recursion: the components up to the
/// first that no comma follows, and where they end.
// port: src/shared/calendarspec.c prepend_component tested=calendar_differential
fn parse_components(s: &[u8], p: usize, usec: bool) -> (r: Result<(Vec<Component>, usize), i32>)
    requires
        p <= s.len(),
    ensures
        r matches Ok((v, e)) ==> p < e <= s.len() && v.len() >= 1,
{
    let mut out: Vec<Component> = Vec::new();
    let mut e = p;
    let mut nesting: usize = 0;
    loop
        invariant
            p <= e <= s.len(),
            nesting > 0 ==> e > p,
            out.len() == nesting,
        decreases s.len() - e,
    {
        if nesting > COMPONENTS_MAX {
            return Err(ENOBUFS);
        }
        let (start, e1) = match parse_component_decimal(s, e, usec) {
            Ok(x) => x,
            Err(x) => return Err(x),
        };
        let mut stop: i32 = -1;
        let mut repeat: i32 = 0;
        let mut e2 = e1;
        if at(s, e2) == b'.' && at(s, e2 + 1) == b'.' {
            let (v, e3) = match parse_component_decimal(s, e2 + 2, usec) {
                Ok(x) => x,
                Err(x) => return Err(x),
            };
            stop = v;
            e2 = e3;
            repeat = if usec {
                USEC
            } else {
                1
            };
        }
        if at(s, e2) == b'/' {
            let (v, e3) = match parse_component_decimal(s, e2 + 1, usec) {
                Ok(x) => x,
                Err(x) => return Err(x),
            };
            repeat = v;
            e2 = e3;
            if repeat == 0 {
                return Err(ERANGE);
            }
        } else {
            // If no repeat value is specified for the μs component, then
            // let's explicitly refuse ranges below 1s because our default
            // repeat granularity is beyond that.
            // Overflow check
            if start > i32::MAX - repeat {
                return Err(ERANGE);
            }
            if usec && stop >= 0 && start + repeat > stop {
                return Err(EINVAL);
            }
        }
        let c = at(s, e2);
        if !(c == 0 || c == b' ' || c == b',' || c == b'-' || c == b'~' || c == b':') {
            return Err(EINVAL);
        }
        out.push(Component { start, stop, repeat });
        if c == b',' {
            e = e2 + 1;
            nesting += 1;
        } else {
            return Ok((out, e2));
        }
    }
}

/// `parse_chain()`: `*`, or components.
// port: src/shared/calendarspec.c parse_chain tested=calendar_differential
fn parse_chain(s: &[u8], p: usize, usec: bool) -> (r: Result<(Vec<Component>, usize), i32>)
    requires
        p <= s.len(),
    ensures
        r matches Ok((v, e)) ==> p < e <= s.len(),
{
    if at(s, p) == b'*' {
        let mut out: Vec<Component> = Vec::new();
        if usec {
            out.push(Component { start: 0, stop: -1, repeat: USEC });
        }
        return Ok((out, p + 1));
    }
    parse_components(s, p, usec)
}

/// `const_chain()` on an empty chain.
// port: src/shared/calendarspec.c const_chain tested=calendar_differential
fn const_chain(value: i32) -> (r: Vec<Component>) {
    let mut out: Vec<Component> = Vec::new();
    out.push(Component { start: value, stop: -1, repeat: 0 });
    out
}

/// What `parse_date()` found.
struct Date {
    /// Where the rest starts.
    p: usize,
    /// It was `@SECONDS`: the whole specification is in `at`, and no time
    /// follows.
    at: Option<Tm>,
    end_of_month: bool,
    year: Vec<Component>,
    month: Vec<Component>,
    day: Vec<Component>,
}

/// `parse_date()`
// port: src/shared/calendarspec.c parse_date tested=calendar_differential
// port: src/shared/calendarspec.c calendarspec_from_time_t tested=calendar_differential
fn parse_date(s: &[u8], p: usize) -> (r: Result<Date, i32>)
    requires
        p <= s.len(),
    ensures
        r matches Ok(d) ==> p <= d.p <= s.len() && (d.at matches Some(t) ==> tm_normal(t)),
{
    let none = Date {
        p,
        at: None,
        end_of_month: false,
        year: Vec::new(),
        month: Vec::new(),
        day: Vec::new(),
    };
    let c = at(s, p);
    if c == 0 {
        return Ok(none);
    }
    // @TIMESTAMP — UNIX time in seconds since the epoch
    if c == b'@' {
        let n = strtoull(s, p + 1, 10);
        if n.overflow {
            return Err(ERANGE);
        }
        if n.end == p + 1 {
            return Err(EINVAL);
        }
        // strtoul() negates what follows a minus sign.
        let value: u64 = if n.negative && n.value > 0 {
            u64::MAX - n.value + 1
        } else {
            n.value
        };
        // calendarspec_from_time_t()
        if value > u64::MAX / 1000000 {
            return Err(ERANGE);
        }
        let tm = match gmtime(value) {
            Some(t) => t,
            None => return Err(ERANGE),
        };
        // finito, don't parse H:M:S after that
        return Ok(
            Date {
                p: n.end,
                at: Some(tm),
                end_of_month: false,
                year: Vec::new(),
                month: Vec::new(),
                day: Vec::new(),
            },
        );
    }
    let (first, t) = match parse_chain(s, p, false) {
        Ok(x) => x,
        Err(x) => return Err(x),
    };
    // Already the end? A ':' as separator? In that case this was a time,
    // not a date
    let c = at(s, t);
    if c == 0 || c == b':' {
        return Ok(none);
    }
    let mut end_of_month = false;
    if c == b'~' {
        end_of_month = true;
    } else if c != b'-' {
        return Err(EINVAL);
    }
    let (second, t) = match parse_chain(s, t + 1, false) {
        Ok(x) => x,
        Err(x) => return Err(x),
    };
    // Got two parts, hence it's month and day
    let c = at(s, t);
    if c == 0 || c == b' ' {
        return Ok(
            Date {
                p: skip_sp(s, t),
                at: None,
                end_of_month,
                year: Vec::new(),
                month: first,
                day: second,
            },
        );
    } else if end_of_month {
        return Err(EINVAL);
    }
    if c == b'~' {
        end_of_month = true;
    } else if c != b'-' {
        return Err(EINVAL);
    }
    let (third, t) = match parse_chain(s, t + 1, false) {
        Ok(x) => x,
        Err(x) => return Err(x),
    };
    let c = at(s, t);
    if !(c == 0 || c == b' ') {
        return Err(EINVAL);
    }
    // Got three parts, hence it is year, month and day
    Ok(Date { p: skip_sp(s, t), at: None, end_of_month, year: first, month: second, day: third })
}

/// `parse_calendar_time()`: hours, minutes, microseconds, and where they
/// end.
// port: src/shared/calendarspec.c parse_calendar_time tested=calendar_differential
fn parse_calendar_time(s: &[u8], p: usize) -> (r: Result<
    (Vec<Component>, Vec<Component>, Vec<Component>, usize),
    i32,
>)
    requires
        p <= s.len(),
    ensures
        r matches Ok(x) ==> p <= x.3 <= s.len(),
{
    // If no time is specified at all, then this means 00:00:00
    if at(s, p) == 0 {
        return Ok((const_chain(0), const_chain(0), const_chain(0), p));
    }
    let (h, t) = match parse_chain(s, p, false) {
        Ok(x) => x,
        Err(x) => return Err(x),
    };
    if at(s, t) != b':' {
        return Err(EINVAL);
    }
    let (m, t) = match parse_chain(s, t + 1, false) {
        Ok(x) => x,
        Err(x) => return Err(x),
    };
    // Already at the end? Then it's hours and minutes, and seconds are 0
    let c = at(s, t);
    if c == 0 {
        return Ok((h, m, const_chain(0), t));
    }
    if c != b':' {
        return Err(EINVAL);
    }
    let (us, t) = match parse_chain(s, t + 1, true) {
        Ok(x) => x,
        Err(x) => return Err(x),
    };
    // At the end? Then it's hours, minutes and seconds
    if at(s, t) == 0 {
        return Ok((h, m, us, t));
    }
    Err(EINVAL)
}

/// The name of a time zone that `verify_timezone()` goes on to look up:
/// not empty, no `/` at its start or end and no two in a row, and only
/// letters, digits, `-`, `_`, `+` and `/`.
pub fn timezone_name_ok(name: &[u8]) -> bool {
    if name.len() == 0 {
        return false;
    }
    if name[0] == b'/' {
        return false;
    }
    let mut slash = false;
    let mut i = 0;
    while i < name.len()
        invariant
            i <= name.len(),
        decreases name.len() - i,
    {
        let c = name[i];
        if !(is_digit(c) || (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || c == b'-' || c
            == b'_' || c == b'+' || c == b'/') {
            return false;
        }
        if c == b'/' {
            if slash {
                return false;
            }
            slash = true;
        } else {
            slash = false;
        }
        i += 1;
    }
    !slash
}

/// The word after the last space of `p`: what
/// `calendar_spec_from_string_full()` asks `timezone_is_valid()` about.
pub fn last_word(p: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= p.len(),
{
    match find_last(p, p.len(), b' ') {
        Some(i) => Some(i + 1),
        None => None,
    }
}

fn lit_utc() -> (r: [u8; 4]) {
    [b' ', b'U', b'T', b'C']
}

/// One of the fixed expressions (`daily`, `weekly`, ...), or `None`.
fn keyword(s: &[u8]) -> (r: Option<CalendarSpec>) {
    let mut c = CalendarSpec {
        weekdays_bits: 0,
        end_of_month: false,
        utc: false,
        dst: -1,
        timezone: None,
        year: Vec::new(),
        month: Vec::new(),
        day: Vec::new(),
        hour: Vec::new(),
        minute: Vec::new(),
        microsecond: Vec::new(),
    };
    if word_is(s, &[b'm', b'i', b'n', b'u', b't', b'e', b'l', b'y']) {
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'h', b'o', b'u', b'r', b'l', b'y']) {
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'd', b'a', b'i', b'l', b'y']) {
        c.hour = const_chain(0);
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'm', b'o', b'n', b't', b'h', b'l', b'y']) {
        c.day = const_chain(1);
        c.hour = const_chain(0);
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'a', b'n', b'n', b'u', b'a', b'l', b'l', b'y']) || word_is(
        s,
        &[b'y', b'e', b'a', b'r', b'l', b'y'],
    ) || word_is(s, &[b'a', b'n', b'u', b'a', b'l', b'l', b'y']) {
        // "anually": backwards compatibility
        c.month = const_chain(1);
        c.day = const_chain(1);
        c.hour = const_chain(0);
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'w', b'e', b'e', b'k', b'l', b'y']) {
        c.weekdays_bits = 1;
        c.hour = const_chain(0);
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'q', b'u', b'a', b'r', b't', b'e', b'r', b'l', b'y']) {
        let mut month = const_chain(1);
        month.push(Component { start: 4, stop: -1, repeat: 0 });
        month.push(Component { start: 7, stop: -1, repeat: 0 });
        month.push(Component { start: 10, stop: -1, repeat: 0 });
        c.month = month;
        c.day = const_chain(1);
        c.hour = const_chain(0);
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else if word_is(s, &[b'b', b'i', b'a', b'n', b'n', b'u', b'a', b'l', b'l', b'y']) || word_is(
        s,
        &[b'b', b'i', b'-', b'a', b'n', b'n', b'u', b'a', b'l', b'l', b'y'],
    ) || word_is(s, &[b's', b'e', b'm', b'i', b'a', b'n', b'n', b'u', b'a', b'l', b'l', b'y'])
        || word_is(s, &[b's', b'e', b'm', b'i', b'-', b'a', b'n', b'n', b'u', b'a', b'l', b'l', b'y']) {
        let mut month = const_chain(1);
        month.push(Component { start: 7, stop: -1, repeat: 0 });
        c.month = month;
        c.day = const_chain(1);
        c.hour = const_chain(0);
        c.minute = const_chain(0);
        c.microsecond = const_chain(0);
    } else {
        return None;
    }
    Some(c)
}

/// `calendar_spec_from_string_full()`, without the warning about a day of
/// the week that contradicts the date, which is
/// [`calendar_spec_weekday_conflicts`]. `last_word_is_zone` says whether
/// the word [`last_word`] points at is a time zone of the system; it is
/// looked at only where upstream asks `timezone_is_valid()`.
// port: src/shared/calendarspec.c calendar_spec_from_string_full tested=calendar_differential
pub fn calendar_spec_from_string(p: &[u8], zone: &LocalZone, last_word_is_zone: bool) -> (r: Result<
    CalendarSpec,
    i32,
>)
    ensures
        r matches Ok(c) ==> {
            &&& spec_valid_spec(c)
            &&& chain_sorted(c.year@)
            &&& chain_sorted(c.month@)
            &&& chain_sorted(c.day@)
            &&& chain_sorted(c.hour@)
            &&& chain_sorted(c.minute@)
            &&& chain_sorted(c.microsecond@)
        },
{
    let mut utc = false;
    let mut dst: i32 = -1;
    let mut timezone: Option<Vec<u8>> = None;
    let mut n = p.len();
    let utc_lit = lit_utc();
    match suffix_nocase(p, utc_lit.as_slice()) {
        Some(e) => {
            utc = true;
            n = e;
        },
        None => {
            // Check if the local timezone was specified?
            let mut found = false;
            let mut j: i32 = 0;
            while j <= 1 && !found
                invariant
                    0 <= j <= 2,
                    n <= p.len(),
                decreases (2 - j) + if found { 0int } else { 1int },
            {
                let name = if j == 0 {
                    &zone.std
                } else {
                    &zone.dst
                };
                match name {
                    Some(z) => {
                        match suffix_nocase(p, z.as_slice()) {
                            Some(e) => {
                                if e > 0 && p[e - 1] == b' ' {
                                    // Found one of the two timezones specified
                                    n = e - 1;
                                    dst = j;
                                    found = true;
                                }
                            },
                            None => {},
                        }
                    },
                    None => {},
                }
                if !found {
                    j += 1;
                }
            }
            if !found {
                match find_last(p, p.len(), b' ') {
                    Some(ls) => {
                        if last_word_is_zone {
                            timezone = Some(to_vec(slice_subrange(p, ls + 1, p.len())));
                            n = ls;
                        }
                    },
                    None => {},
                }
            }
        },
    }
    let s = slice_subrange(p, 0, n);
    if s.len() == 0 {
        return Err(EINVAL);
    }
    let c = match keyword(s) {
        Some(k) => CalendarSpec {
            weekdays_bits: k.weekdays_bits,
            end_of_month: false,
            utc,
            dst,
            timezone,
            year: k.year,
            month: k.month,
            day: k.day,
            hour: k.hour,
            minute: k.minute,
            microsecond: k.microsecond,
        },
        None => {
            let (weekdays_bits, q) = match parse_weekdays(s, 0) {
                Ok(x) => x,
                Err(x) => return Err(x),
            };
            let date = match parse_date(s, q) {
                Ok(x) => x,
                Err(x) => return Err(x),
            };
            match date.at {
                Some(tm) => {
                    if at(s, date.p) != 0 {
                        return Err(EINVAL);
                    }
                    if tm.year > i32::MAX - 1900 {
                        return Err(ERANGE);
                    }
                    CalendarSpec {
                        weekdays_bits,
                        end_of_month: false,
                        utc: true,
                        dst,
                        timezone,
                        year: const_chain(tm.year + 1900),
                        month: const_chain(tm.mon + 1),
                        day: const_chain(tm.mday),
                        hour: const_chain(tm.hour),
                        minute: const_chain(tm.min),
                        microsecond: const_chain(tm.sec * USEC),
                    }
                },
                None => {
                    let (hour, minute, microsecond, q2) = match parse_calendar_time(s, date.p) {
                        Ok(x) => x,
                        Err(x) => return Err(x),
                    };
                    if at(s, q2) != 0 {
                        return Err(EINVAL);
                    }
                    CalendarSpec {
                        weekdays_bits,
                        end_of_month: date.end_of_month,
                        utc,
                        dst,
                        timezone,
                        year: date.year,
                        month: date.month,
                        day: date.day,
                        hour,
                        minute,
                        microsecond,
                    }
                },
            }
        },
    };
    let c = calendar_spec_normalize(c);
    if !calendar_spec_valid(&c) {
        return Err(EINVAL);
    }
    Ok(c)
}

// ---------------------------------------------------------------------------
// The next elapse, in UTC.
// ---------------------------------------------------------------------------
/// `USEC_TIMESTAMP_FORMATTABLE_MAX`: Thu 9999-12-30 23:59:59 UTC.
pub const USEC_TIMESTAMP_FORMATTABLE_MAX: u64 = 253402214399000000;

/// `MAX_CALENDAR_ITERATIONS`
pub const MAX_CALENDAR_ITERATIONS: u32 = 1000;

/// `mktime_or_timegm_usec()` with `utc` set: the time in microseconds, or
/// the error, and next to it the fields as `timegm()` left them, put
/// right wherever upstream gets as far as calling it.
pub fn timegm_usec(tm: &Tm) -> (r: (Tm, Result<u64, i32>))
    ensures
        r.1 is Ok ==> tm_normal(r.0),
{
    // early check for negative (i.e. before 1970) time_t
    if tm.year < 69 {
        return (*tm, Err(ERANGE));
    }
    // early check for possible overrun of usec_t or time_t:
    // USEC_INFINITY / USEC_PER_YEAR - 1900
    if tm.year > 584542 - 1900 {
        return (*tm, Err(ERANGE));
    }
    match timegm(tm) {
        // -1 with EOVERFLOW, and the fields untouched
        None => (*tm, Err(ERANGE)),
        Some((secs, t)) => {
            // Refuse negative times and errors
            if secs < 0 {
                return (t, Err(ERANGE));
            }
            // Never return USEC_INFINITY by accident (or overflow)
            if secs as u64 >= u64::MAX / 1000000 {
                return (t, Err(ERANGE));
            }
            (t, Ok(secs as u64 * 1000000))
        },
    }
}

/// `localtime_or_gmtime_usec()` with `utc` set.
pub fn gmtime_usec(usec: u64) -> (r: Result<Tm, i32>)
    ensures
        r matches Ok(t) ==> tm_normal(t),
{
    match gmtime(usec / 1000000) {
        Some(t) => Ok(t),
        None => Err(EINVAL),
    }
}

/// What `mktime()` and `localtime_r()` leave in the fields this code
/// computes with: as [`tm_normal`], but for the day of the week, and with
/// second 60, which a zone file with leap seconds has.
pub open spec fn tm_written(t: Tm) -> bool {
    &&& 0 <= t.mon <= 11
    &&& 1 <= t.mday <= 31
    &&& 0 <= t.hour <= 23
    &&& 0 <= t.min <= 59
    &&& 0 <= t.sec <= 60
}

fn tm_is_written(t: &Tm) -> (r: bool)
    ensures
        r == tm_written(*t),
{
    0 <= t.mon && t.mon <= 11 && 1 <= t.mday && t.mday <= 31 && 0 <= t.hour && t.hour <= 23 && 0 <= t.min
        && t.min <= 59 && 0 <= t.sec && t.sec <= 60
}

/// Whether `gmtime_r()` and `timegm()` are the plain ones of
/// [`sd_verified::civil`] in this zone: they are unless its file has leap
/// seconds.
fn plain_utc(z: &Tz) -> bool {
    z.leaps.len() == 0
}

/// `mktime_or_timegm_usec()`: the time in microseconds, or the error, and
/// next to it the fields as `timegm()` or `mktime()` left them, put right
/// wherever upstream gets as far as calling it. `z` is the state of the C
/// library's time zone code, which `mktime()` reads and changes.
///
/// `mktime()` looks at `TZ` and at the zone's file again on each call. This
/// does not: it is the caller's [`crate::localtime::Clock`] that follows
/// them, and for a `TZ` string that glibc completes with the rules of
/// `posixrules`, which it reads anew each time, the answer here is not
/// upstream's ([`tz_supported`]).
// port: src/basic/time-util.c mktime_or_timegm_usec tested=calendar_differential
pub fn mktime_or_timegm_usec(tm: &Tm, utc: bool, z: &mut Tz) -> (r: (Tm, Result<u64, i32>))
    ensures
        r.1 is Ok ==> tm_written(r.0),
{
    if utc && plain_utc(z) {
        return timegm_usec(tm);
    }
    // early check for negative (i.e. before 1970) time_t (Note that in
    // some timezones the epoch is in the year 1969!)
    if tm.year < 69 {
        return (*tm, Err(ERANGE));
    }
    // early check for possible overrun of usec_t or time_t
    if tm.year > 584542 - 1900 {
        return (*tm, Err(ERANGE));
    }
    let res = if utc {
        tz::timegm(z, tm)
    } else {
        tz::mktime(z, tm)
    };
    match res {
        None => (*tm, Err(ERANGE)),
        Some((secs, l)) => {
            let t = l.tm;
            // Refuse negative times and errors
            if secs < 0 {
                return (t, Err(ERANGE));
            }
            // Never return USEC_INFINITY by accident (or overflow)
            if secs as u64 >= u64::MAX / 1000000 {
                return (t, Err(ERANGE));
            }
            if !tm_is_written(&t) {
                // Not what the C library writes.
                z.unsupported = true;
                return (t, Err(ERANGE));
            }
            (t, Ok(secs as u64 * 1000000))
        },
    }
}

/// `localtime_or_gmtime_usec()`
// port: src/basic/time-util.c localtime_or_gmtime_usec tested=calendar_differential
pub fn localtime_or_gmtime_usec(usec: u64, utc: bool, z: &mut Tz) -> (r: Result<Tm, i32>)
    ensures
        r matches Ok(t) ==> tm_written(t) && 0 <= t.wday <= 6,
{
    match localtime_or_gmtime_usec_zone(usec, utc, z) {
        Ok((t, _)) => Ok(t),
        Err(e) => Err(e),
    }
}

/// [`localtime_or_gmtime_usec`], and with the fields the abbreviation of
/// the time zone they are in (`tm_zone`), which is `GMT` for UTC.
pub fn localtime_or_gmtime_usec_zone(usec: u64, utc: bool, z: &mut Tz) -> (r: Result<(Tm, Vec<u8>), i32>)
    ensures
        r matches Ok((t, _)) ==> tm_written(t) && 0 <= t.wday <= 6,
{
    if utc && plain_utc(z) {
        return match gmtime_usec(usec) {
            Ok(t) => {
                let gmt: [u8; 3] = [b'G', b'M', b'T'];
                Ok((t, to_vec(gmt.as_slice())))
            },
            Err(e) => Err(e),
        };
    }
    // Round down. It is not above TIME_T_MAX.
    let sec = (usec / 1000000) as i64;
    let res = if utc {
        tz::gmtime(z, sec)
    } else {
        tz::localtime(z, sec)
    };
    match res {
        Some(l) => {
            if !tm_is_written(&l.tm) || l.tm.wday < 0 || l.tm.wday > 6 {
                // Not what the C library writes.
                z.unsupported = true;
                return Err(EINVAL);
            }
            Ok((l.tm, l.zone))
        },
        None => Err(EINVAL),
    }
}

/// Whether the time zone is one this code computes in as glibc does. It
/// is not after a time glibc itself computes with an overflow, and not
/// for a `TZ` string that names daylight saving time without its rules,
/// which glibc takes from the file `posixrules` again on each call of
/// `mktime()`, moving them each time.
pub fn tz_supported(z: &Tz) -> bool {
    !z.unsupported && !z.default_names
}

/// `find_end_of_month()`: the day of the month that lies `day` days
/// before the first of the next, or -1.
// port: src/shared/calendarspec.c find_end_of_month tested=calendar_differential
fn find_end_of_month(tm: &Tm, utc: bool, z: &mut Tz, day: i32) -> i32 {
    // Upstream computes tm_mon + 1 and 1 - day in int; fields this large
    // do not come out of find_next().
    if tm.mon == i32::MAX || day == i32::MIN || day < -(i32::MAX - 1) {
        return -1;
    }
    let t = Tm {
        year: tm.year,
        mon: tm.mon + 1,
        mday: 1 - day,
        hour: tm.hour,
        min: tm.min,
        sec: tm.sec,
        wday: tm.wday,
        isdst: tm.isdst,
    };
    let (n, r) = mktime_or_timegm_usec(&t, utc, z);
    if r.is_err() || n.mon != tm.mon {
        return -1;
    }
    n.mday
}

/// `ROUND_UP(x, y)` in `int`, for a positive `x` and `y`: -1 where the
/// result does not fit.
fn round_up(x: i32, y: i32) -> (r: i32)
    requires
        x > 0,
        y > 0,
{
    let q = x as i64 / y as i64 + if x as i64 % y as i64 != 0 {
        1i64
    } else {
        0i64
    };
    assert(0 <= q <= x as int + 1) by {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x as int, y as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x as int, 1, y as int);
    }
    assert(q * y <= (x as int + 1) * y && 0 <= q * y && (x as int + 1) * y <= 4611686018427387904)
        by (nonlinear_arith)
        requires
            0 <= q <= x as int + 1,
            0 < y <= 2147483647,
            0 < x <= 2147483647,
    ;
    let m = q * y as i64;
    if m > i32::MAX as i64 {
        -1
    } else {
        m as i32
    }
}

/// `find_matching_component()`: the earliest value from `val` on that
/// the chain allows. `Ok` has whether that is another value than `val`,
/// and the value; an empty chain allows `val`. `end_of_month` is set for
/// the days of a specification that counts them from the end; `tm` is
/// used for that only.
// port: src/shared/calendarspec.c find_matching_component tested=calendar_differential
fn find_matching_component(
    c: &Vec<Component>,
    end_of_month: bool,
    utc: bool,
    z: &mut Tz,
    tm: &Tm,
    val: i32,
) -> (r: Result<
    (bool, i32),
    i32,
>) {
    if c.len() == 0 {
        return Ok((false, val));
    }
    let mut d: Option<i32> = None;
    let mut i = 0;
    while i < c.len()
        invariant
            i <= c.len(),
        decreases c.len() - i,
    {
        let (start, stop) = if end_of_month {
            let a = find_end_of_month(tm, utc, z, c[i].start);
            let b = find_end_of_month(tm, utc, z, c[i].stop);
            if b > 0 {
                (b, a)
            } else {
                (a, b)
            }
        } else {
            (c[i].start, c[i].stop)
        };
        if start >= val {
            let better = match d {
                None => true,
                Some(x) => start < x,
            };
            if better {
                d = Some(start);
            }
        } else if c[i].repeat > 0 {
            // start < val; the difference fits an int unless start is far
            // below zero, which upstream would overflow on.
            let diff = val as i64 - start as i64;
            if diff <= i32::MAX as i64 {
                let up = round_up(diff as i32, c[i].repeat);
                let k = start as i64 + up as i64;
                if i32::MIN as i64 <= k && k <= i32::MAX as i64 {
                    let k = k as i32;
                    let better = match d {
                        None => true,
                        Some(x) => k < x,
                    };
                    if better && (stop < 0 || k <= stop) {
                        d = Some(k);
                    }
                }
            }
        }
        i += 1;
    }
    match d {
        None => Err(ENOENT),
        Some(x) => Ok((val != x, x)),
    }
}

fn cmp_i32(a: i32, b: i32) -> (r: i32)
    ensures
        r == 0 <==> a == b,
        -1 <= r <= 1,
{
    if a < b {
        -1
    } else if a > b {
        1
    } else {
        0
    }
}

/// `tm_within_bounds()`: whether the fields are those of a time that
/// exists, and the fields to go on with. Where they are not, these are
/// put right, with everything below the field that carried over set to
/// its start, and with `isdst` left for `mktime()` to find.
// port: src/shared/calendarspec.c tm_within_bounds tested=calendar_differential
fn tm_within_bounds(tm: &Tm, utc: bool, z: &mut Tz) -> (r: Result<(bool, Tm), i32>)
    ensures
        r matches Ok((same, t)) ==> tm_written(t),
{
    // Set an upper bound on the year so impossible dates like "*-02-31"
    // don't cause find_next() to loop forever. tm_year contains years
    // since 1900, so adjust it accordingly.
    if tm.year > MAX_YEAR - 1900 {
        return Err(ERANGE);
    }
    let (n, r) = mktime_or_timegm_usec(tm, utc, z);
    if let Err(e) = r {
        return Err(e);
    }
    let mut t = n;
    // Did any normalization take place? If so, it was out of bounds
    // before. Normalization could skip next elapse, e.g. result of
    // normalizing 3-33 is 4-2. This skips 4-1. So reset all sub time
    // units if an upper unit was out of bounds.
    let mut cmp = cmp_i32(t.year, tm.year);
    if cmp != 0 {
        t.mon = 0;
        t.mday = 1;
        t.hour = 0;
        t.min = 0;
        t.sec = 0;
    } else {
        cmp = cmp_i32(t.mon, tm.mon);
        if cmp != 0 {
            t.mday = 1;
            t.hour = 0;
            t.min = 0;
            t.sec = 0;
        } else {
            cmp = cmp_i32(t.mday, tm.mday);
            if cmp != 0 {
                t.hour = 0;
                t.min = 0;
                t.sec = 0;
            } else {
                cmp = cmp_i32(t.hour, tm.hour);
                if cmp != 0 {
                    t.min = 0;
                    t.sec = 0;
                } else {
                    cmp = cmp_i32(t.min, tm.min);
                    if cmp != 0 {
                        t.sec = 0;
                    } else {
                        cmp = cmp_i32(t.sec, tm.sec);
                    }
                }
            }
        }
    }
    if cmp < 0 {
        // Refuse to go backward
        return Err(EDEADLK);
    }
    if cmp > 0 {
        // The reset above may have moved the time across a DST change
        // (e.g. June → January 1), so the tm_isdst of the normalized time
        // may be wrong. Let mktime() determine it again.
        t.isdst = -1;
        return Ok((false, t));
    }
    // Nothing changed: upstream leaves the caller's fields alone.
    Ok((true, *tm))
}

/// `matches_weekday()`
// port: src/shared/calendarspec.c matches_weekday tested=calendar_differential
fn matches_weekday(weekdays_bits: i32, tm: &Tm, utc: bool, z: &mut Tz) -> bool {
    if weekdays_bits < 0 || weekdays_bits >= BITS_WEEKDAYS {
        return true;
    }
    let usec = match mktime_or_timegm_usec(tm, utc, z).1 {
        Ok(u) => u,
        Err(_) => return false,
    };
    let t = match localtime_or_gmtime_usec(usec, utc, z) {
        Ok(t) => t,
        Err(_) => return false,
    };
    let k: i32 = if t.wday == 0 {
        6
    } else {
        t.wday - 1
    };
    ((weekdays_bits >> k) & 1) == 1
}

/// `tm_compare()`
// port: src/shared/calendarspec.c tm_compare tested=calendar_differential
fn tm_compare(a: &Tm, b: &Tm) -> i32 {
    let r = cmp_i32(a.year, b.year);
    if r != 0 {
        return r;
    }
    let r = cmp_i32(a.mon, b.mon);
    if r != 0 {
        return r;
    }
    let r = cmp_i32(a.mday, b.mday);
    if r != 0 {
        return r;
    }
    let r = cmp_i32(a.hour, b.hour);
    if r != 0 {
        return r;
    }
    let r = cmp_i32(a.min, b.min);
    if r != 0 {
        return r;
    }
    cmp_i32(a.sec, b.sec)
}

/// How one round of `find_next()`'s loop ends.
enum Round {
    /// `continue`, with these fields and microseconds.
    Again(Tm, i32),
    /// `continue` after `invalidate_dst = true`.
    Stuck(Tm, i32),
    /// The next elapse.
    Found(Tm, i32),
    /// `return` with an error.
    Fail(i32),
}

/// A field one higher. Upstream adds in `int`; a field at `INT_MAX` does
/// not come out of `timegm()`.
fn inc(v: i32) -> i32 {
    if v == i32::MAX {
        v
    } else {
        v + 1
    }
}

/// One round of the loop of `find_next()`. `tm` and `usec` are where the
/// search started.
fn find_next_round(
    spec: &CalendarSpec,
    z: &mut Tz,
    tm: &Tm,
    usec: i32,
    c0: Tm,
    tm_usec0: i32,
    invalidate_dst: bool,
) -> (r: Round)
    requires
        0 <= tm_usec0 < USEC,
    ensures
        r matches Round::Again(t, u) ==> 0 <= u < USEC,
        r matches Round::Stuck(t, u) ==> 0 <= u < USEC,
        r matches Round::Found(t, u) ==> 0 <= u < USEC,
{
    let utc = spec.utc;
    let mut tm_usec = tm_usec0;
    // Normalize the current date
    let mut c = mktime_or_timegm_usec(&c0, utc, z).0;
    if !invalidate_dst {
        c.isdst = spec.dst;
    }
    if c.year > i32::MAX - 1900 {
        return Round::Fail(ERANGE);
    }
    match find_matching_component(&spec.year, false, utc, z, &c, c.year + 1900) {
        Err(e) => return Round::Fail(e),
        Ok((changed, v)) => {
            if v < i32::MIN + 1900 {
                return Round::Fail(ERANGE);
            }
            c.year = v - 1900;
            if changed {
                c.mon = 0;
                c.mday = 1;
                c.hour = 0;
                c.min = 0;
                c.sec = 0;
                tm_usec = 0;
            }
        },
    }
    match tm_within_bounds(&c, utc, z) {
        Ok((true, t)) => {
            c = t;
        },
        _ => return Round::Fail(ENOENT),
    }
    let r = match find_matching_component(&spec.month, false, utc, z, &c, c.mon + 1) {
        Err(e) => Err(e),
        Ok((changed, v)) => {
            if v == i32::MIN {
                return Round::Fail(ERANGE);
            }
            c.mon = v - 1;
            if changed {
                c.mday = 1;
                c.hour = 0;
                c.min = 0;
                c.sec = 0;
                tm_usec = 0;
            }
            tm_within_bounds(&c, utc, z)
        },
    };
    match r {
        Err(_) => {
            c.year = inc(c.year);
            c.mon = 0;
            c.mday = 1;
            c.hour = 0;
            c.min = 0;
            c.sec = 0;
            return Round::Again(c, 0);
        },
        Ok((false, t)) => return Round::Again(t, tm_usec),
        Ok((true, t)) => {
            c = t;
        },
    }
    let r = match find_matching_component(&spec.day, spec.end_of_month, utc, z, &c, c.mday) {
        Err(e) => Err(e),
        Ok((changed, v)) => {
            c.mday = v;
            if changed {
                c.hour = 0;
                c.min = 0;
                c.sec = 0;
                tm_usec = 0;
            }
            tm_within_bounds(&c, utc, z)
        },
    };
    match r {
        Err(_) => {
            c.mon = inc(c.mon);
            c.mday = 1;
            c.hour = 0;
            c.min = 0;
            c.sec = 0;
            return Round::Again(c, 0);
        },
        Ok((false, t)) => return Round::Again(t, tm_usec),
        Ok((true, t)) => {
            c = t;
        },
    }
    if !matches_weekday(spec.weekdays_bits, &c, utc, z) {
        c.mday = inc(c.mday);
        c.hour = 0;
        c.min = 0;
        c.sec = 0;
        return Round::Again(c, 0);
    }
    let r = match find_matching_component(&spec.hour, false, utc, z, &c, c.hour) {
        Err(e) => Err(e),
        Ok((changed, v)) => {
            c.hour = v;
            if changed {
                c.min = 0;
                c.sec = 0;
                tm_usec = 0;
            }
            tm_within_bounds(&c, utc, z)
        },
    };
    match r {
        Err(_) => {
            c.mday = inc(c.mday);
            c.hour = 0;
            c.min = 0;
            c.sec = 0;
            return Round::Again(c, 0);
        },
        // The next hour we set might be missing if there are time zone
        // changes. Let's try again starting at normalized time.
        Ok((false, t)) => return Round::Again(t, tm_usec),
        Ok((true, t)) => {
            c = t;
        },
    }
    let r = match find_matching_component(&spec.minute, false, utc, z, &c, c.min) {
        Err(e) => Err(e),
        Ok((changed, v)) => {
            c.min = v;
            if changed {
                c.sec = 0;
                tm_usec = 0;
            }
            tm_within_bounds(&c, utc, z)
        },
    };
    match r {
        Err(_) => {
            c.hour = inc(c.hour);
            c.min = 0;
            c.sec = 0;
            return Round::Again(c, 0);
        },
        Ok((false, t)) => return Round::Again(t, tm_usec),
        Ok((true, t)) => {
            c = t;
        },
    }
    let r = match find_matching_component(&spec.microsecond, false, utc, z, &c, c.sec * USEC + tm_usec) {
        Err(e) => Err(e),
        Ok((_, v)) => {
            // A value below zero needs a component that a valid
            // specification does not have; upstream would go on with a
            // negative number of microseconds.
            if v < 0 {
                return Round::Fail(ERANGE);
            }
            tm_usec = v % USEC;
            c.sec = v / USEC;
            tm_within_bounds(&c, utc, z)
        },
    };
    match r {
        Err(_) => {
            c.min = inc(c.min);
            c.sec = 0;
            return Round::Again(c, 0);
        },
        // The seconds were carried over into the next minute, which
        // starts at 0 μs
        Ok((false, t)) => return Round::Again(t, 0),
        Ok((true, t)) => {
            c = t;
        },
    }
    let mut r = tm_compare(tm, &c);
    if r == 0 {
        r = cmp_i32(usec, tm_usec + 1);
    }
    if r >= 0 {
        // We're stuck - advance, let mktime determine DST transition and
        // try again.
        c.hour = inc(c.hour);
        return Round::Stuck(c, tm_usec);
    }
    Round::Found(c, tm_usec)
}

/// `find_next()`: `Err(ENOENT)` if the expression is not going to elapse
/// anymore.
// port: src/shared/calendarspec.c find_next tested=calendar_differential
fn find_next(spec: &CalendarSpec, z: &mut Tz, tm: &Tm, usec: i32) -> (r: Result<(Tm, i32), i32>)
    requires
        0 <= usec < USEC,
    ensures
        r matches Ok((t, u)) ==> 0 <= u < USEC,
{
    let mut c = *tm;
    let mut tm_usec = usec;
    let mut invalidate_dst = false;
    let mut iteration: u32 = 0;
    while iteration < MAX_CALENDAR_ITERATIONS
        invariant
            0 <= tm_usec < USEC,
            0 <= usec < USEC,
        decreases MAX_CALENDAR_ITERATIONS - iteration,
    {
        match find_next_round(spec, z, tm, usec, c, tm_usec, invalidate_dst) {
            Round::Fail(e) => return Err(e),
            Round::Found(t, u) => return Ok((t, u)),
            Round::Again(t, u) => {
                c = t;
                tm_usec = u;
            },
            Round::Stuck(t, u) => {
                invalidate_dst = true;
                c = t;
                tm_usec = u;
            },
        }
        iteration += 1;
    }
    // It seems we entered an infinite loop. Let's gracefully return an
    // error instead of hanging or aborting.
    Err(EDEADLK)
}

/// `calendar_spec_next_usec_impl()`: the first time after `usec` at which
/// the expression elapses, `Err(ENOENT)` if there is none, in UTC for a
/// specification with `utc` set and in the time zone of `z` otherwise.
/// The answer is upstream's where [`tz_supported`] holds afterwards.
// port: src/shared/calendarspec.c calendar_spec_next_usec_impl tested=calendar_differential
pub fn calendar_spec_next_usec_impl(spec: &CalendarSpec, usec: u64, z: &mut Tz) -> (r: Result<u64, i32>) {
    if usec > USEC_TIMESTAMP_FORMATTABLE_MAX {
        return Err(EINVAL);
    }
    let usec = usec + 1;
    let tm = match localtime_or_gmtime_usec(usec, spec.utc, z) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let tm_usec = (usec % 1000000) as i32;
    let (found, found_usec) = match find_next(spec, z, &tm, tm_usec) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    match mktime_or_timegm_usec(&found, spec.utc, z).1 {
        Ok(t) => match t.checked_add(found_usec as u64) {
            Some(v) => Ok(v),
            None => Err(ERANGE),
        },
        Err(e) => Err(e),
    }
}

/// `component_is_single_fixed()`
// port: src/shared/calendarspec.c component_is_single_fixed tested=calendar_differential
fn component_is_single_fixed(c: &Vec<Component>) -> (r: bool)
    ensures
        r ==> c.len() == 1,
{
    c.len() == 1 && c[0].repeat == 0 && (c[0].stop < 0 || c[0].stop == c[0].start)
}

/// `calendar_spec_weekday_conflicts()`: the day of the week, 0 for
/// Monday, of the one date the specification names, where the days of the
/// week it names do not include it, so that it never elapses.
// port: src/shared/calendarspec.c calendar_spec_weekday_conflicts tested=calendar_differential
pub fn calendar_spec_weekday_conflicts(spec: &CalendarSpec) -> (r: Option<i32>)
    ensures
        r matches Some(d) ==> 0 <= d <= 6,
{
    if spec.weekdays_bits <= 0 || spec.weekdays_bits >= BITS_WEEKDAYS {
        return None;
    }
    // Skip when end_of_month (~) is used: day->start holds an offset, not
    // an absolute day-of-month, so the real firing date cannot be
    // determined here.
    if spec.end_of_month {
        return None;
    }
    // Only detectable when year, month and day are each a single fixed
    // value
    if !component_is_single_fixed(&spec.year) || !component_is_single_fixed(&spec.month)
        || !component_is_single_fixed(&spec.day) {
        return None;
    }
    if spec.year[0].start < i32::MIN + 1900 || spec.month[0].start == i32::MIN {
        return None;
    }
    // CalendarSpec stores month as 1-12; struct tm uses 0-11
    let orig = Tm {
        year: spec.year[0].start - 1900,
        mon: spec.month[0].start - 1,
        mday: spec.day[0].start,
        hour: 0,
        min: 0,
        sec: 0,
        wday: 0,
        isdst: 0,
    };
    // Compute weekday in UTC to avoid TZ/DST skew; reject dates that
    // would be silently normalised (e.g. 2027-02-31 → 2027-03-03).
    let (tm, r) = timegm_usec(&orig);
    if r.is_err() || tm.year != orig.year || tm.mon != orig.mon || tm.mday != orig.mday {
        return None;
    }
    // In UTC, which the zone has no say in but for leap seconds, and
    // those do not move a midnight to another day.
    let mut z = tz::tz_new();
    if matches_weekday(spec.weekdays_bits, &tm, true, &mut z) {
        // no conflict
        return None;
    }
    Some(
        if tm.wday == 0 {
            6
        } else {
            tm.wday - 1
        },
    )
}

} // verus!

impl LocalZone {
    /// The names of a system whose local time is UTC: both are `UTC`.
    pub fn utc() -> LocalZone {
        LocalZone { std: Some(b"UTC".to_vec()), dst: Some(b"UTC".to_vec()) }
    }
}

/// What [`calendar_spec_next_usec`] answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Next {
    /// The next elapse, in microseconds.
    At(u64),
    /// Upstream's error, `ENOENT` if the expression does not elapse again.
    Err(i32),
    /// The time zone is in a state this code does not follow glibc in
    /// ([`tz_supported`]).
    Unsupported,
}

/// `calendar_spec_next_usec()`: the first time after `usec` at which the
/// expression elapses. An expression that names a time zone is computed
/// with `TZ` set to it, and `TZ` is put back afterwards, as upstream does
/// with `SAVE_TIMEZONE`; both leave their traces in the state of `clock`,
/// as they do in the C library.
// port: src/shared/calendarspec.c calendar_spec_next_usec tested=calendar_differential
// port: src/basic/time-util.c save_timezone tested=calendar_differential
// port: src/basic/time-util.c reset_timezonep tested=calendar_differential
pub fn calendar_spec_next_usec(spec: &CalendarSpec, usec: u64, clock: &mut crate::localtime::Clock) -> Next {
    let answer = |r: Result<u64, i32>, ok: bool| match (ok, r) {
        (false, _) => Next::Unsupported,
        (true, Ok(t)) => Next::At(t),
        (true, Err(e)) => Next::Err(e),
    };
    let Some(zone) = spec.timezone.as_deref().filter(|z| !z.is_empty()) else {
        let r = calendar_spec_next_usec_impl(spec, usec, clock.state());
        return answer(r, tz_supported(&clock.tz));
    };
    let saved = clock.env().map(<[u8]>::to_vec);
    clock.setenv_tzset(Some(zone));
    let r = calendar_spec_next_usec_impl(spec, usec, clock.state());
    let ok = tz_supported(&clock.tz);
    clock.setenv_tzset(saved.as_deref());
    answer(r, ok)
}

/// `timezone_is_valid()`: `verify_timezone()` without its log messages.
/// `UTC`, or a name that is spelled like one and is a file under
/// `/usr/share/zoneinfo` that starts with `TZif`.
// port: src/basic/time-util.c verify_timezone tested=calendar_differential
// port: src/basic/time-util.h timezone_is_valid tested=calendar_differential
pub fn timezone_is_valid(name: &[u8]) -> bool {
    use std::io::Read;
    use std::os::unix::ffi::OsStrExt;

    if name.is_empty() {
        return false;
    }
    // Always accept "UTC" as valid timezone, since it's the fallback, even
    // if user has no timezones installed.
    if name == b"UTC" {
        return true;
    }
    // PATH_MAX
    if !timezone_name_ok(name) || name.len() >= 4096 {
        return false;
    }
    let path = std::path::Path::new("/usr/share/zoneinfo").join(std::ffi::OsStr::from_bytes(name));
    let Ok(mut file) = std::fs::File::open(path) else {
        return false;
    };
    if !file.metadata().is_ok_and(|m| m.is_file()) {
        return false;
    }
    // Magic from tzfile(5)
    let mut magic = [0u8; 4];
    file.read_exact(&mut magic).is_ok() && &magic == b"TZif"
}

/// `calendar_spec_from_string()`, with the look at the system's time
/// zones that it needs.
pub fn from_string(p: &[u8], zone: &LocalZone) -> Result<CalendarSpec, i32> {
    let is_zone = last_word(p).and_then(|i| p.get(i..)).is_some_and(timezone_is_valid);
    calendar_spec_from_string(p, zone, is_zone)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    fn normalized(s: &str) -> Result<String, i32> {
        let zone = LocalZone::utc();
        from_string(s.as_bytes(), &zone)
            .map(|c| String::from_utf8_lossy(&calendar_spec_to_string(&c, &zone)).into_owned())
    }

    // The examples of systemd.time(7), "Calendar Events".
    #[test]
    fn man_page_examples() {
        for (input, want) in [
            ("Sat,Thu,Mon..Wed,Sat..Sun", "Mon..Thu,Sat,Sun *-*-* 00:00:00"),
            ("Mon,Sun 12-*-* 2,1:23", "Mon,Sun 2012-*-* 01,02:23:00"),
            ("Wed *-1", "Wed *-*-01 00:00:00"),
            ("Wed..Wed,Wed *-1", "Wed *-*-01 00:00:00"),
            ("Wed, 17:48", "Wed *-*-* 17:48:00"),
            ("Wed..Sat,Tue 12-10-15 1:2:3", "Tue..Sat 2012-10-15 01:02:03"),
            ("*-*-7 0:0:0", "*-*-07 00:00:00"),
            ("10-15", "*-10-15 00:00:00"),
            ("monday *-12-* 17:00", "Mon *-12-* 17:00:00"),
            ("Mon,Fri *-*-3,1,2 *:30:45", "Mon,Fri *-*-01,02,03 *:30:45"),
            ("12,14,13,12:20,10,30", "*-*-* 12,13,14:10,20,30:00"),
            ("12..14:10,20,30", "*-*-* 12..14:10,20,30:00"),
            ("mon,fri *-1/2-1,3 *:30:45", "Mon,Fri *-01/2-01,03 *:30:45"),
            ("03-05 08:05:40", "*-03-05 08:05:40"),
            ("08:05:40", "*-*-* 08:05:40"),
            ("05:40", "*-*-* 05:40:00"),
            ("Sat,Sun 12-05 08:05:40", "Sat,Sun *-12-05 08:05:40"),
            ("Sat,Sun 08:05:40", "Sat,Sun *-*-* 08:05:40"),
            ("2003-03-05 05:40", "2003-03-05 05:40:00"),
            ("05:40:23.4200004/3.1700005", "*-*-* 05:40:23.420000/3.170001"),
            ("2003-02..04-05", "2003-02..04-05 00:00:00"),
            ("2003-03-05 05:40 UTC", "2003-03-05 05:40:00 UTC"),
            ("2003-03-05", "2003-03-05 00:00:00"),
            ("03-05", "*-03-05 00:00:00"),
            ("hourly", "*-*-* *:00:00"),
            ("daily", "*-*-* 00:00:00"),
            ("daily UTC", "*-*-* 00:00:00 UTC"),
            ("monthly", "*-*-01 00:00:00"),
            ("weekly", "Mon *-*-* 00:00:00"),
            ("yearly", "*-01-01 00:00:00"),
            ("annually", "*-01-01 00:00:00"),
            ("*:2/3", "*-*-* *:02/3:00"),
        ] {
            assert_eq!(normalized(input).as_deref(), Ok(want), "{input}");
        }
    }

    #[test]
    fn errors() {
        assert_eq!(normalized(""), Err(EINVAL));
        assert_eq!(normalized("foo"), Err(EINVAL));
        assert_eq!(normalized("*:99999999999999999999"), Err(ERANGE));
        assert_eq!(normalized("*-2-30/0"), Err(ERANGE));
    }

    #[test]
    fn next_elapse() {
        let zone = LocalZone::utc();
        let spec = from_string(b"Mon..Fri *-*~3/2 12:00", &zone).unwrap();
        // 2026-01-01 00:00:00 UTC, then Thu 2026-01-29 12:00:00 UTC.
        let mut z = sd_verified::tz::tz_new();
        assert_eq!(calendar_spec_next_usec_impl(&spec, 1_767_225_600_000_000, &mut z), Ok(1_769_688_000_000_000));
        let never = from_string(b"@1234", &zone).unwrap();
        assert_eq!(calendar_spec_next_usec_impl(&never, 1_767_225_600_000_000, &mut z), Err(ENOENT));
    }
}
