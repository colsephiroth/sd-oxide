// SPDX-License-Identifier: LGPL-2.1-or-later
//! The parts of systemd v263's `src/basic/path-util.c` that unit name path
//! escaping depends on. Paths are byte strings without NUL.
//!
//! The functions inside `verus!` are checked by Verus not to panic: every
//! index is in bounds, no arithmetic overflows and every loop ends. That
//! proof is why indexing is allowed here.
//!
//! [`check_setting`] is `path_simplify_and_warn()` of
//! `src/shared/parse-helpers.c`, what most settings that take a path do with
//! it. Of a path it accepts Verus proves that it is absolute where it has to
//! be, or relative, shorter than `PATH_MAX`, and without `//` and `..`
//! components (`plain_path`).
#![allow(clippy::indexing_slicing, clippy::byte_char_slices, clippy::len_zero)]

use sd_verified::bytes::{append, bytes_eq, push_range, range_eq, tail_eq, to_vec};
use sd_verified::utf8::utf8_valid;
#[cfg(verus_keep_ghost)]
use sd_verified::utf8::utf8_valid_spec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;


verus! {

pub const NAME_MAX: usize = 255;

pub const PATH_MAX: usize = 4096;

/// A `..` component starts at `i`.
pub open spec fn dot_dot_at(p: Seq<u8>, i: int) -> bool {
    &&& 0 <= i && i + 2 <= p.len()
    &&& p[i] == b'.' && p[i + 1] == b'.'
    &&& i == 0 || p[i - 1] == b'/'
    &&& i + 2 == p.len() || p[i + 2] == b'/'
}

/// No `..` component starts at `from` or after it and before `to`.
pub open spec fn no_dot_dot_from(p: Seq<u8>, from: int, to: int) -> bool {
    forall|i: int| from <= i < to ==> !#[trigger] dot_dot_at(p, i)
}

/// A path that leads nowhere but down: no component is `..`, no two slashes
/// follow each other, and the kernel does not refuse it for its length.
pub open spec fn plain_path(p: Seq<u8>) -> bool {
    &&& 0 < p.len() < PATH_MAX
    &&& forall|i: int| !#[trigger] dot_dot_at(p, i)
    &&& forall|i: int| 0 < i < p.len() ==> !(p[i - 1] == b'/' && #[trigger] p[i] == b'/')
}

pub open spec fn is_absolute_spec(p: Seq<u8>) -> bool {
    p.len() > 0 && p[0] == b'/'
}

/// Whether `skip_slash_or_dot` steps over position `i`: a `/`, or a `.`
/// directly in front of a `/`.
pub open spec fn skip_sd_step(p: Seq<u8>, i: int) -> bool {
    0 <= i < p.len() && (p[i] == b'/' || (p[i] == b'.' && p.len() - i > 1 && p[i + 1] == b'/'))
}

/// `skip_slash_or_dot()` as a spec function: the first byte at or after
/// `from` that is not part of a run of `/` and `./`.
pub open spec fn skip_sd_spec(p: Seq<u8>, from: int) -> int
    decreases p.len() - from,
{
    if skip_sd_step(p, from) {
        skip_sd_spec(p, from + 1)
    } else {
        from
    }
}

/// `skip_slash_or_dot()`: index of the first byte at or after `from` that is
/// not part of a run of `/` and `./`.
// port: src/basic/path-util.c skip_slash_or_dot tested=escape_differential
fn skip_slash_or_dot(p: &[u8], from: usize) -> (i: usize)
    ensures
        from <= i,
        from <= p.len() ==> i <= p.len(),
        i < p.len() ==> p[i as int] != b'/',
        from < p.len() && p[from as int] == b'/' ==> i > from,
        no_dot_dot_from(p@, from as int, i as int),
        i == skip_sd_spec(p@, from as int),
{
    let mut i = from;
    while i < p.len() && (p[i] == b'/' || (p[i] == b'.' && p.len() - i > 1 && p[i + 1] == b'/'))
        invariant
            from <= i,
            from <= p.len() ==> i <= p.len(),
            no_dot_dot_from(p@, from as int, i as int),
            skip_sd_spec(p@, from as int) == skip_sd_spec(p@, i as int),
        decreases p.len() - i,
    {
        assert(skip_sd_step(p@, i as int));
        i += 1;
    }
    assert(!skip_sd_step(p@, i as int));
    i
}

pub enum Component {
    /// No more components. `next` is where upstream leaves the cursor.
    End { next: usize },
    Found { start: usize, len: usize, next: usize },
    Invalid,
}

/// [`Component`] with the positions as mathematical integers, so a
/// specification can pin down the exact result of [`find_first_component`].
pub enum CompSpec {
    End { next: int },
    Found { start: int, len: int, next: int },
    Invalid,
}

/// [`Component`] as a [`CompSpec`].
pub open spec fn comp_view(c: Component) -> CompSpec {
    match c {
        Component::End { next } => CompSpec::End { next: next as int },
        Component::Found { start, len, next } => CompSpec::Found {
            start: start as int,
            len: len as int,
            next: next as int,
        },
        Component::Invalid => CompSpec::Invalid,
    }
}

/// The end of the component that starts at `from`: the first `/` at or after
/// it, or the end of the path.
pub open spec fn seg_end_spec(p: Seq<u8>, from: int) -> int
    decreases p.len() - from,
{
    if 0 <= from < p.len() && p[from] != b'/' {
        seg_end_spec(p, from + 1)
    } else {
        from
    }
}

/// `skip_sd_spec` lands inside the path (or at its end) and on a byte that
/// is not a `/`.
pub proof fn lemma_skip_sd(p: Seq<u8>, from: int)
    requires
        0 <= from <= p.len(),
    ensures
        from <= skip_sd_spec(p, from) <= p.len(),
        skip_sd_spec(p, from) < p.len() ==> p[skip_sd_spec(p, from)] != b'/',
    decreases p.len() - from,
{
    if skip_sd_step(p, from) {
        lemma_skip_sd(p, from + 1);
    }
}

/// `seg_end_spec` lands inside the path (or at its end); from a non-`/` byte
/// it moves strictly forward.
pub proof fn lemma_seg_end(p: Seq<u8>, from: int)
    requires
        0 <= from <= p.len(),
    ensures
        from <= seg_end_spec(p, from) <= p.len(),
        0 <= from < p.len() && p[from] != b'/' ==> seg_end_spec(p, from) > from,
    decreases p.len() - from,
{
    if 0 <= from < p.len() && p[from] != b'/' {
        lemma_seg_end(p, from + 1);
    }
}

/// A component that is found moves the cursor strictly forward, staying in
/// the path: the recursion of [`simplify_spec`] shrinks.
pub proof fn lemma_ffc_advance(p: Seq<u8>, from: int, accept_dot_dot: bool)
    requires
        0 <= from <= p.len(),
    ensures
        ffc_spec(p, from, accept_dot_dot) matches CompSpec::Found { start, len, next } ==> {
            &&& from <= start
            &&& 1 <= len
            &&& start + len <= next <= p.len()
        },
        ffc_spec(p, from, accept_dot_dot) matches CompSpec::Found { next, .. } ==> from < next <= p.len(),
        ffc_spec(p, from, accept_dot_dot) matches CompSpec::End { next } ==> from <= next <= p.len(),
{
    let first = skip_sd_spec(p, from);
    lemma_skip_sd(p, from);
    if first < p.len() && !(p.len() - first == 1 && p[first] == b'.') {
        lemma_seg_end(p, first);
        let end = seg_end_spec(p, first);
        lemma_skip_sd(p, end);
    }
}

/// `path_find_first_component()` as a specification: exactly what the
/// function returns, as a [`CompSpec`].
pub open spec fn ffc_spec(p: Seq<u8>, from: int, accept_dot_dot: bool) -> CompSpec {
    let n = p.len() as int;
    let first = skip_sd_spec(p, from);
    if first >= n {
        CompSpec::End { next: first }
    } else if n - first == 1 && p[first] == b'.' {
        CompSpec::End { next: n }
    } else {
        let end = seg_end_spec(p, first);
        let len = end - first;
        if len > NAME_MAX {
            CompSpec::Invalid
        } else if !accept_dot_dot && len == 2 && p[first] == b'.' && p[first + 1] == b'.' {
            CompSpec::Invalid
        } else {
            let next0 = skip_sd_spec(p, end);
            let next = if n - next0 == 1 && p[next0] == b'.' {
                n
            } else {
                next0
            };
            CompSpec::Found { start: first, len, next }
        }
    }
}

/// `path_find_first_component()`.
// port: src/basic/path-util.c path_find_first_component tested=escape_differential
pub fn find_first_component(p: &[u8], from: usize, accept_dot_dot: bool) -> (r: Component)
    ensures
        comp_view(r) == ffc_spec(p@, from as int, accept_dot_dot),
        match r {
            Component::End { next } => from <= next && (from <= p.len() ==> next == p.len()) && (!accept_dot_dot
                ==> no_dot_dot_from(p@, from as int, next as int)),
            Component::Found { start, len, next } => {
                &&& from <= start
                &&& 1 <= len <= NAME_MAX
                &&& start + len <= next <= p.len()
                &&& p[start as int] != b'/'
                &&& next < p.len() ==> start + len < next
                &&& !accept_dot_dot ==> no_dot_dot_from(p@, from as int, next as int)
            },
            Component::Invalid => from < p.len(),
        },
{
    let n = p.len();
    let first = skip_slash_or_dot(p, from);
    if first >= n {
        return Component::End { next: first };
    }
    if n - first == 1 && p[first] == b'.' {
        return Component::End { next: n };
    }

    let mut end = first;
    while end < n && p[end] != b'/'
        invariant
            first <= end <= n,
            n == p.len(),
            forall|i: int| first <= i < end ==> p[i] != b'/',
            seg_end_spec(p@, first as int) == seg_end_spec(p@, end as int),
        decreases n - end,
    {
        end += 1;
    }
    assert(end == seg_end_spec(p@, first as int));
    let len = end - first;
    if len > NAME_MAX {
        return Component::Invalid;
    }
    if !accept_dot_dot && len == 2 && p[first] == b'.' && p[first + 1] == b'.' {
        return Component::Invalid;
    }

    let mut next = skip_slash_or_dot(p, end);
    if n - next == 1 && p[next] == b'.' {
        next = n;
    }
    proof {
        // Within the component only its first byte starts one.
        assert forall|i: int| first <= i < end && !accept_dot_dot implies !#[trigger] dot_dot_at(p@, i) by {
            if dot_dot_at(p@, i) && i == first {
                assert(p[i + 1] != b'/');
            }
        }
    }
    Component::Found { start: first, len, next }
}

/// The bytes `path_simplify()` appends after the optional leading `/`, from
/// `pos` on: it drops `.` and empty components, joins the rest with single
/// `/`, drops leading `..` of an absolute path while `beginning`, and — like
/// upstream, on a component over `NAME_MAX` bytes — copies the unparsed
/// remainder verbatim. `wrote` is whether a component was written already
/// (whether a `/` must come first). The recursion shrinks by
/// [`lemma_ffc_advance`].
pub open spec fn simp_suffix(path: Seq<u8>, pos: int, absolute: bool, beginning: bool, wrote: bool) -> Seq<u8>
    decreases path.len() - pos,
    when 0 <= pos <= path.len()
    via simp_suffix_decreases
{
    match ffc_spec(path, pos, true) {
        CompSpec::End { .. } => Seq::empty(),
        CompSpec::Invalid => (if wrote {
            seq![b'/']
        } else {
            Seq::empty()
        }) + path.subrange(pos, path.len() as int),
        CompSpec::Found { start, len, next } => {
            if absolute && beginning && len == 2 && path[start] == b'.' && path[start + 1] == b'.' {
                simp_suffix(path, next, absolute, beginning, wrote)
            } else {
                (if wrote {
                    seq![b'/']
                } else {
                    Seq::empty()
                }) + path.subrange(start, start + len) + simp_suffix(path, next, absolute, false, true)
            }
        },
    }
}

#[verifier::decreases_by]
proof fn simp_suffix_decreases(path: Seq<u8>, pos: int, absolute: bool, beginning: bool, wrote: bool) {
    lemma_ffc_advance(path, pos, true);
}

/// No byte of `s` is NUL.
pub open spec fn no_zero(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] != 0
}

/// Joining two NUL-free sequences keeps them NUL-free.
pub proof fn lemma_concat_no_zero(a: Seq<u8>, b: Seq<u8>)
    requires
        no_zero(a),
        no_zero(b),
    ensures
        no_zero(a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies (a + b)[i] != 0 by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// A subrange of a NUL-free sequence is NUL-free.
pub proof fn lemma_subrange_no_zero(s: Seq<u8>, from: int, to: int)
    requires
        no_zero(s),
        0 <= from <= to <= s.len(),
    ensures
        no_zero(s.subrange(from, to)),
{
    assert forall|i: int| 0 <= i < s.subrange(from, to).len() implies s.subrange(from, to)[i] != 0 by {
        assert(s.subrange(from, to)[i] == s[from + i]);
    }
}

/// [`simp_suffix`] only copies bytes of `path` (and adds `/`), so it stays
/// NUL-free.
pub proof fn lemma_simp_suffix_no_zero(path: Seq<u8>, pos: int, absolute: bool, beginning: bool, wrote: bool)
    requires
        no_zero(path),
        0 <= pos <= path.len(),
    ensures
        no_zero(simp_suffix(path, pos, absolute, beginning, wrote)),
    decreases path.len() - pos,
{
    lemma_ffc_advance(path, pos, true);
    match ffc_spec(path, pos, true) {
        CompSpec::End { .. } => {
            assert(simp_suffix(path, pos, absolute, beginning, wrote) =~= Seq::<u8>::empty());
        },
        CompSpec::Invalid => {
            lemma_subrange_no_zero(path, pos, path.len() as int);
            assert(no_zero(seq![b'/']));
            lemma_concat_no_zero(seq![b'/'], path.subrange(pos, path.len() as int));
        },
        CompSpec::Found { start, len, next } => {
            if absolute && beginning && len == 2 && path[start] == b'.' && path[start + 1] == b'.' {
                lemma_simp_suffix_no_zero(path, next, absolute, beginning, wrote);
            } else {
                lemma_simp_suffix_no_zero(path, next, absolute, false, true);
                lemma_subrange_no_zero(path, start, start + len);
                assert(no_zero(seq![b'/']));
                let head = (if wrote {
                    seq![b'/']
                } else {
                    Seq::<u8>::empty()
                }) + path.subrange(start, start + len);
                lemma_concat_no_zero(seq![b'/'], path.subrange(start, start + len));
                lemma_concat_no_zero(head, simp_suffix(path, next, absolute, false, true));
            }
        },
    }
}

/// `path_simplify()` of a NUL-free path is NUL-free.
pub proof fn lemma_simplify_no_zero(path: Seq<u8>)
    requires
        no_zero(path),
    ensures
        no_zero(simplify_spec(path)),
{
    if path.len() != 0 {
        let absolute = path[0] == b'/';
        let start_pos = if absolute {
            1int
        } else {
            0int
        };
        let base = if absolute {
            seq![b'/']
        } else {
            Seq::<u8>::empty()
        };
        lemma_simp_suffix_no_zero(path, start_pos, absolute, true, false);
        assert(no_zero(base));
        lemma_concat_no_zero(base, simp_suffix(path, start_pos, absolute, true, false));
        assert(no_zero(seq![b'.']));
    }
}

/// `path_simplify()` as a specification: the optional leading `/`, then
/// [`simp_suffix`], then `.` for a path that would otherwise be empty.
pub open spec fn simplify_spec(path: Seq<u8>) -> Seq<u8> {
    if path.len() == 0 {
        Seq::empty()
    } else {
        let absolute = path[0] == b'/';
        let out = (if absolute {
            seq![b'/']
        } else {
            Seq::empty()
        }) + simp_suffix(path, if absolute {
            1int
        } else {
            0int
        }, absolute, true, false);
        if out.len() == 0 {
            seq![b'.']
        } else {
            out
        }
    }
}

/// `path_simplify()`: drop redundant slashes and `.` components. An absolute
/// path also loses leading `..` components.
// port: src/basic/path-util.h path_simplify tested=escape_differential
// port: src/basic/path-util.c path_simplify_full partial
#[verifier::rlimit(20)]
pub fn simplify(path: &[u8]) -> (out: Vec<u8>)
    ensures
        out.len() <= path.len(),
        is_absolute_spec(out@) == is_absolute_spec(path@),
        out@ == simplify_spec(path@),
{
    let mut out = Vec::new();
    if path.is_empty() {
        assert(out@ =~= simplify_spec(path@));
        return out;
    }

    let absolute = path[0] == b'/';
    if absolute {
        out.push(b'/');
    }
    let base = out.len();
    let mut beginning = true;
    let mut pos = base;
    let ghost base_bytes = if absolute {
        seq![b'/']
    } else {
        Seq::<u8>::empty()
    };
    assert(out@ =~= base_bytes);
    let ghost goal = base_bytes + simp_suffix(path@, base as int, absolute, true, false);

    loop
        invariant
            base <= pos <= path.len(),
            path.len() > 0,
            absolute == is_absolute_spec(path@),
            base == if absolute { 1int } else { 0int },
            base <= out.len() <= pos,
            // The slash after the last component has not been written yet.
            base < out.len() && pos < path.len() ==> out.len() < pos,
            absolute ==> out[0] == b'/',
            !absolute && out.len() > 0 ==> out[0] != b'/',
            !absolute && out.len() == 0 ==> pos == 0,
            base_bytes == if absolute { seq![b'/'] } else { Seq::<u8>::empty() },
            goal == base_bytes + simp_suffix(path@, base as int, absolute, true, false),
            out@ + simp_suffix(path@, pos as int, absolute, beginning, out.len() > base) == goal,
        decreases path.len() - pos,
    {
        let ghost owrote = out.len() > base;
        let ghost obits = out@;
        let ghost opos = pos;
        match find_first_component(path, pos, true) {
            Component::End { .. } => {
                assert(ffc_spec(path@, opos as int, true) is End);
                assert(simp_suffix(path@, opos as int, absolute, beginning, owrote) =~= Seq::<u8>::empty());
                assert(out@ =~= goal);
                assert(goal =~= (if absolute {
                    seq![b'/']
                } else {
                    Seq::<u8>::empty()
                }) + simp_suffix(path@, if absolute {
                    1int
                } else {
                    0int
                }, absolute, true, false));
                if out.is_empty() {
                    out.push(b'.');
                }
                assert(out@ =~= simplify_spec(path@));
                return out;
            },
            Component::Found { start, len, next } => {
                assert(ffc_spec(path@, opos as int, true) == CompSpec::Found {
                    start: start as int,
                    len: len as int,
                    next: next as int,
                });
                pos = next;
                let dot_dot = len == 2 && path[start] == b'.' && path[start + 1] == b'.';
                if absolute && beginning && dot_dot {
                    assert(simp_suffix(path@, opos as int, absolute, beginning, owrote) == simp_suffix(
                        path@,
                        next as int,
                        absolute,
                        beginning,
                        owrote,
                    ));
                    continue;
                }
                beginning = false;
                let ghost appended = (if owrote {
                    seq![b'/']
                } else {
                    Seq::<u8>::empty()
                }) + path@.subrange(start as int, start + len);
                if out.len() > base {
                    out.push(b'/');
                }
                push_range(&mut out, path, start, start + len);
                proof {
                    assert(out@ =~= obits + appended);
                    assert(simp_suffix(path@, opos as int, absolute, beginning, owrote) =~= appended
                        + simp_suffix(path@, next as int, absolute, false, true));
                    assert(out.len() > base);
                }
            },
            Component::Invalid => {
                // Upstream refuses to simplify the rest and copies it as is.
                assert(ffc_spec(path@, opos as int, true) is Invalid);
                let ghost appended = (if owrote {
                    seq![b'/']
                } else {
                    Seq::<u8>::empty()
                }) + path@.subrange(opos as int, path.len() as int);
                if out.len() > base {
                    out.push(b'/');
                }
                push_range(&mut out, path, pos, path.len());
                proof {
                    assert(out@ =~= obits + appended);
                    assert(simp_suffix(path@, opos as int, absolute, beginning, owrote) =~= appended);
                    assert(out@ =~= goal);
                    assert(out.len() > 0);
                    assert(out@ =~= simplify_spec(path@));
                }
                return out;
            },
        }
    }
}

/// `a` and `b` with a slash between them unless one is there already. An
/// empty one is left out.
pub open spec fn join_spec(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    if b.len() == 0 {
        a
    } else if a.len() == 0 || a.last() == b'/' || b[0] == b'/' {
        a + b
    } else {
        a + seq![b'/'] + b
    }
}

/// `path_join()` of two strings.
// port: src/basic/path-util.c path_extend_internal partial
pub fn join(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == join_spec(a@, b@),
{
    let mut out = to_vec(a);
    if b.len() == 0 {
        return out;
    }
    if a.len() > 0 && a[a.len() - 1] != b'/' && b[0] != b'/' {
        out.push(b'/');
    }
    append(&mut out, b);
    assert(out@ =~= join_spec(a@, b@));
    out
}

/// `path_is_valid_full()`.
// port: src/basic/path-util.c path_is_valid_full tested=escape_differential
fn is_valid_full(p: &[u8], accept_dot_dot: bool) -> (r: bool)
    ensures
        r ==> 0 < p.len() < PATH_MAX,
        r && !accept_dot_dot ==> no_dot_dot_from(p@, 0, p.len() as int),
{
    if p.is_empty() {
        return false;
    }
    let mut pos = 0;
    loop
        invariant
            pos < p.len(),
            !accept_dot_dot ==> no_dot_dot_from(p@, 0, pos as int),
        decreases p.len() - pos,
    {
        match find_first_component(p, pos, accept_dot_dot) {
            Component::Invalid => return false,
            Component::End { next } => pos = next,
            Component::Found { next, .. } => pos = next,
        }
        if pos >= PATH_MAX {
            return false;
        }
        if pos >= p.len() {
            return true;
        }
    }
}

/// Whether `a` directly followed by `b` occurs in `p`.
fn contains_pair(p: &[u8], a: u8, b: u8) -> (r: bool)
    ensures
        r == exists|i: int| 0 < i < p.len() && p[i - 1] == a && #[trigger] p[i] == b,
{
    let mut i = 1;
    while i < p.len()
        invariant
            1 <= i,
            forall|j: int| 0 < j < i && j < p.len() ==> !(p[j - 1] == a && #[trigger] p[j] == b),
        decreases p.len() - i,
    {
        if p[i - 1] == a && p[i] == b {
            return true;
        }
        i += 1;
    }
    false
}

/// `path_is_valid()`.
// port: src/basic/path-util.h path_is_valid
pub fn is_valid(p: &[u8]) -> (r: bool)
    ensures
        r ==> 0 < p.len() < PATH_MAX,
{
    is_valid_full(p, true)
}

/// `path_is_safe()`: a valid path without a `..` component.
// port: src/basic/path-util.h path_is_safe tested=cgroup_differential
pub fn is_safe(p: &[u8]) -> (r: bool)
    ensures
        r ==> 0 < p.len() < PATH_MAX,
        r ==> no_dot_dot_from(p@, 0, p.len() as int),
{
    is_valid_full(p, false)
}

/// `path_is_normalized()`.
// port: src/basic/path-util.c path_is_normalized tested=escape_differential
pub fn is_normalized(p: &[u8]) -> (r: bool)
    ensures
        r ==> plain_path(p@),
{
    let n = p.len();
    if !is_safe(p) {
        return false;
    }
    // ".", a leading "./" and a trailing "/."
    if n == 1 && p[0] == b'.' {
        return false;
    }
    if n >= 2 && ((p[0] == b'.' && p[1] == b'/') || (p[n - 2] == b'/' && p[n - 1] == b'.')) {
        return false;
    }
    // "/./" and "//"
    let mut i = 2;
    while i < n
        invariant
            2 <= i,
            n == p.len(),
        decreases n - i,
    {
        if p[i - 2] == b'/' && p[i - 1] == b'.' && p[i] == b'/' {
            return false;
        }
        i += 1;
    }
    !contains_pair(p, b'/', b'/')
}

/// `path_startswith()`: where in `path` the rest after the components of
/// `prefix` starts, or `None` when `prefix` doesn't match component by
/// component. Both must be absolute or both relative. The rest is empty
/// when the two are equivalent.
// port: src/basic/path-util.h path_startswith tested=resolve_differential
pub fn startswith_at(path: &[u8], prefix: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= path.len(),
{
    startswith_full_at(path, prefix, false, false)
}

/// `path_startswith_full()`. `leading_slash` is
/// `PATH_STARTSWITH_RETURN_LEADING_SLASH`: the rest starts at the slash in
/// front of it, and there has to be one. `refuse_dot_dot` is
/// `PATH_STARTSWITH_REFUSE_DOT_DOT`.
// port: src/basic/path-util.c path_startswith_full tested=cgroup_differential
pub(crate) fn startswith_full_at(path: &[u8], prefix: &[u8], leading_slash: bool, refuse_dot_dot: bool) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= path.len(),
        r matches Some(i) ==> leading_slash ==> i < path.len() && path[i as int] == b'/',
{
    let path_abs = !path.is_empty() && path[0] == b'/';
    let prefix_abs = !prefix.is_empty() && prefix[0] == b'/';
    if path_abs != prefix_abs {
        return None;
    }
    let mut pp = 0;
    let mut qp = 0;
    loop
        invariant
            pp <= path.len(),
            qp <= prefix.len(),
        decreases path.len() - pp,
    {
        let m = find_first_component(path, pp, !refuse_dot_dot);
        let n = find_first_component(prefix, qp, !refuse_dot_dot);
        match n {
            Component::Invalid => return None,
            Component::End { .. } => {
                let at = match m {
                    Component::Invalid => return None,
                    Component::Found { start, .. } => start,
                    Component::End { next } => next,
                };
                if !leading_slash {
                    return Some(at);
                }
                if at == 0 || at > path.len() || path[at - 1] != b'/' {
                    return None;
                }
                return Some(at - 1);
            },
            Component::Found { start: b, len: bl, next: bn } => match m {
                Component::Found { start: a, len: al, next: an } => {
                    if al != bl || !range_eq(path, a, prefix, b, al) {
                        return None;
                    }
                    pp = an;
                    qp = bn;
                },
                _ => return None,
            },
        }
    }
}

/// `hidden_or_backup_file()`: a file name that directory listings pass
/// over: hidden, a backup, or left behind by a package manager.
// port: src/basic/path-util.c hidden_or_backup_file tested=settings_differential
pub fn hidden_or_backup_file(name: &[u8]) -> bool
{
    let n = name.len();
    if n == 0 {
        return false;
    }
    if name[0] == b'.' || name[n - 1] == b'~' {
        return true;
    }
    let a: [u8; 10] = [b'l', b'o', b's', b't', b'+', b'f', b'o', b'u', b'n', b'd'];
    let b: [u8; 11] = [b'a', b'q', b'u', b'o', b't', b'a', b'.', b'u', b's', b'e', b'r'];
    let c: [u8; 12] = [b'a', b'q', b'u', b'o', b't', b'a', b'.', b'g', b'r', b'o', b'u', b'p'];
    if bytes_eq(name, &a) || bytes_eq(name, &b) || bytes_eq(name, &c) {
        return true;
    }
    let mut dot = n;
    while dot > 0 && name[dot - 1] != b'.'
        invariant
            dot <= n,
            n == name.len(),
        decreases dot,
    {
        dot -= 1;
    }
    if dot == 0 {
        return false;
    }
    // What follows the last dot.
    let e = dot;
    tail_eq(name, e, &[b'i', b'g', b'n', b'o', b'r', b'e'])
        || tail_eq(name, e, &[b'r', b'p', b'm', b'n', b'e', b'w'])
        || tail_eq(name, e, &[b'r', b'p', b'm', b's', b'a', b'v', b'e'])
        || tail_eq(name, e, &[b'r', b'p', b'm', b'o', b'r', b'i', b'g'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'o', b'l', b'd'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'n', b'e', b'w'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b't', b'm', b'p'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'd', b'i', b's', b't'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'b', b'a', b'k'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'b', b'a', b'c', b'k', b'u', b'p'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'r', b'e', b'm', b'o', b'v', b'e'])
        || tail_eq(name, e, &[b'u', b'c', b'f', b'-', b'n', b'e', b'w'])
        || tail_eq(name, e, &[b'u', b'c', b'f', b'-', b'o', b'l', b'd'])
        || tail_eq(name, e, &[b'u', b'c', b'f', b'-', b'd', b'i', b's', b't'])
        || tail_eq(name, e, &[b's', b'w', b'p'])
        || tail_eq(name, e, &[b'b', b'a', b'k'])
        || tail_eq(name, e, &[b'o', b'l', b'd'])
        || tail_eq(name, e, &[b'n', b'e', b'w'])
}

/// `skip_slash_or_dot_backward()`: from `q` back to the last byte of a
/// component, over slashes and `.` components. `None` when there is none.
// port: src/basic/path-util.c skip_slash_or_dot_backward tested=settings_differential
fn skip_slash_or_dot_backward(p: &[u8], q: usize) -> (r: Option<usize>)
    requires
        q < p.len(),
    ensures
        r matches Some(i) ==> i <= q,
{
    let mut i = q;
    loop
        invariant
            i <= q < p.len(),
        decreases i,
    {
        let skip = p[i] == b'/' || (i > 0 && p[i - 1] == b'/' && p[i] == b'.') || (i == 0 && p[i] == b'.');
        if !skip {
            return Some(i);
        }
        if i == 0 {
            return None;
        }
        i -= 1;
    }
}

/// `path_find_last_component()` from the end of the path: where the last
/// component starts and how long it is. `Ok(None)` for the root directory,
/// `.` and the empty path.
// port: src/basic/path-util.c path_find_last_component partial
#[allow(clippy::result_unit_err)]
pub fn find_last_component(p: &[u8], accept_dot_dot: bool) -> (r: Result<Option<(usize, usize)>, ()>)
    ensures
        r matches Ok(Some((start, len))) ==> 1 <= len <= NAME_MAX && start + len <= p.len(),
{
    if p.len() == 0 {
        return Ok(None);
    }
    let last = match skip_slash_or_dot_backward(p, p.len() - 1) {
        None => return Ok(None),
        Some(q) => q,
    };
    let end = last + 1;
    let mut begin = last;
    while begin > 0 && p[begin - 1] != b'/'
        invariant
            begin <= last < p.len(),
        decreases begin,
    {
        begin -= 1;
    }
    // The byte at `last` is no slash, but a lone "." after a slash was
    // skipped, so the component is not empty.
    let len = end - begin;
    if len > NAME_MAX {
        return Err(());
    }
    if !accept_dot_dot && len == 2 && p[begin] == b'.' && p[begin + 1] == b'.' {
        return Err(());
    }
    Ok(Some((begin, len)))
}

/// `path_extract_directory()`: the directory part of a path, simplified.
/// `EADDRNOTAVAIL` (99) for the root directory and `.`, `EINVAL` (22) for
/// a path that is not valid, `EDESTADDRREQ` (89) for a bare file name.
// port: src/basic/path-util.h path_extract_directory tested=install_differential
pub fn extract_directory(p: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == 22 || e == 99 || e == 89,
{
    let (start, _len) = match extract_filename(p) {
        Ok(range) => range,
        Err(e) => return Err(if e == 99 { 99 } else { 22 }),
    };
    let dir = simplify(slice_subrange(p, 0, start));
    if dir.len() == 0 || (dir.len() == 1 && dir[0] == b'.') {
        return Err(89);
    }
    Ok(dir)
}

/// `path_equal()`: the same components, both absolute or both relative.
/// Paths with a component that is too long are compared as they are
/// written, where upstream compares what follows that component.
// port: src/basic/path-util.c path_compare partial
pub(crate) fn equal(a: &[u8], b: &[u8]) -> bool {
    bytes_eq(simplify(a).as_slice(), simplify(b).as_slice())
}

/// `path_equal_filename()`: both have a file name, and it is the same.
/// Two paths without one are equal when both are the root directory or
/// `.`, or when both are invalid and written the same.
// port: src/basic/path-util.c path_compare_filename tested=install_differential
pub(crate) fn equal_filename(a: &[u8], b: &[u8]) -> bool {
    match (extract_filename(a), extract_filename(b)) {
        (Ok((sa, la)), Ok((sb, lb))) => bytes_eq(slice_subrange(a, sa, sa + la), slice_subrange(b, sb, sb + lb)),
        (Err(ea), Err(eb)) => if ea == 99 || eb == 99 {
            ea == eb
        } else {
            bytes_eq(a, b)
        },
        _ => false,
    }
}

/// `path_extract_filename()`: where the file name of a path starts and how
/// long it is. `EADDRNOTAVAIL` for the root directory and `.`, `EINVAL`
/// for a path that is not valid or ends in `..`.
// port: src/basic/path-util.h path_extract_filename tested=settings_differential
// port: src/basic/path-util.c path_split_prefix_filename partial
pub fn extract_filename(p: &[u8]) -> (r: Result<(usize, usize), i32>)
    ensures
        r matches Ok((start, len)) ==> 1 <= len <= NAME_MAX && start + len <= p.len(),
{
    if p.len() == 0 {
        return Err(22);
    }
    match find_last_component(p, false) {
        Err(_) => Err(22),
        Ok(None) => Err(99),
        Ok(Some(range)) => {
            if !is_valid(p) {
                Err(22)
            } else {
                Ok(range)
            }
        },
    }
}

/// `is_device_path()`: the path is below `/dev/` or `/sys/`, with something
/// after the prefix. Nothing is resolved.
// port: src/basic/path-util.c is_device_path tested=name_differential
pub(crate) fn is_device_path(path: &[u8]) -> bool {
    let dev: [u8; 5] = [b'/', b'd', b'e', b'v', b'/'];
    let sys: [u8; 5] = [b'/', b's', b'y', b's', b'/'];
    // A path is below at most one of the two, so the order does not matter.
    match startswith_at(path, &dev) {
        Some(i) => i < path.len(),
        None => match startswith_at(path, &sys) {
            Some(i) => i < path.len(),
            None => false,
        },
    }
}

/// Why a setting refuses a path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathProblem {
    InvalidUtf8,
    NotAbsolute,
    NotRelative,
    InvalidLength,
    NotNormalized,
    BelowApiVfs,
}

impl PathProblem {
    /// What is wrong, after "path".
    pub fn describe(&self) -> &'static str {
        match self {
            PathProblem::InvalidUtf8 => "is not valid UTF-8",
            PathProblem::NotAbsolute => "is not absolute",
            PathProblem::NotRelative => "is not relative",
            PathProblem::InvalidLength => "has invalid length",
            PathProblem::NotNormalized => "is not normalized",
            PathProblem::BelowApiVfs => "is below API VFS",
        }
    }
}

/// `path_below_api_vfs()`
// port: src/basic/mountpoint-util.c path_below_api_vfs tested=settings_differential
pub(crate) fn below_api_vfs(p: &[u8]) -> bool {
    let dev: [u8; 4] = [b'/', b'd', b'e', b'v'];
    let proc: [u8; 5] = [b'/', b'p', b'r', b'o', b'c'];
    let sys: [u8; 4] = [b'/', b's', b'y', b's'];
    startswith_at(p, &dev).is_some() || startswith_at(p, &proc).is_some() || startswith_at(p, &sys).is_some()
}

/// What `path_simplify_and_warn()` makes of a path: the simplified path, or
/// why it will not do. `relative` is `PATH_CHECK_RELATIVE` in place of
/// `PATH_CHECK_ABSOLUTE`, `non_api_vfs` is `PATH_CHECK_NON_API_VFS`.
// port: src/shared/parse-helpers.c path_simplify_and_warn partial
pub(crate) fn check_setting(p: &[u8], non_api_vfs: bool, relative: bool) -> (r: Result<Vec<u8>, PathProblem>)
    ensures
        r matches Ok(s) ==> {
            &&& plain_path(s@)
            &&& s.len() <= p.len()
            &&& is_absolute_spec(s@) == !relative
            &&& is_absolute_spec(p@) == !relative
            &&& utf8_valid_spec(p@, 0)
        },
{
    if !utf8_valid(p) {
        return Err(PathProblem::InvalidUtf8);
    }
    let absolute = p.len() > 0 && p[0] == b'/';
    if !relative && !absolute {
        return Err(PathProblem::NotAbsolute);
    }
    if relative && absolute {
        return Err(PathProblem::NotRelative);
    }
    let s = simplify(p);
    if !is_valid(s.as_slice()) {
        Err(PathProblem::InvalidLength)
    } else if !is_normalized(s.as_slice()) {
        Err(PathProblem::NotNormalized)
    } else if non_api_vfs && below_api_vfs(s.as_slice()) {
        Err(PathProblem::BelowApiVfs)
    } else {
        Ok(s)
    }
}

} // verus!

/// `path_startswith()`, giving the rest of `path`.
pub(crate) fn startswith<'a>(path: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    startswith_at(path, prefix).and_then(|i| path.get(i..))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hidden_and_backup_files() {
        assert!(hidden_or_backup_file(b".hidden"));
        assert!(hidden_or_backup_file(b"file~"));
        assert!(hidden_or_backup_file(b"lost+found"));
        assert!(hidden_or_backup_file(b"a.b.dpkg-old"));
        assert!(!hidden_or_backup_file(b"dpkg-old"));
        assert!(!hidden_or_backup_file(b"a.dpkg-old.x"));
        assert!(!hidden_or_backup_file(b"file"));
    }

    #[test]
    fn device_paths() {
        // The examples from upstream's comment on is_device_path().
        for p in ["/dev/sda", "/dev/sda/foo", "/sys/class", "/dev/..", "/sys/..", "/./dev/foo"] {
            assert!(is_device_path(p.as_bytes()), "{p}");
        }
        for p in ["/../dev/sda", "/dev", "/sys", "/usr/path", "/usr/../dev/sda", "/dev/", "dev/sda"] {
            assert!(!is_device_path(p.as_bytes()), "{p}");
        }
    }

    #[test]
    fn startswith_examples() {
        assert_eq!(startswith(b"/foo/bar", b"/foo"), Some(&b"bar"[..]));
        assert_eq!(startswith(b"//foo//bar/", b"/foo/"), Some(&b"bar/"[..]));
        assert_eq!(startswith(b"/foo", b"/foo"), Some(&b""[..]));
        assert_eq!(startswith(b"/foobar", b"/foo"), None);
        assert_eq!(startswith(b"foo/bar", b"/foo"), None);
    }

    #[test]
    fn simplify_matches_upstream_examples() {
        assert_eq!(simplify(b"///foo//./bar/."), b"/foo/bar");
        assert_eq!(simplify(b".//./foo//./bar/."), b"foo/bar");
        assert_eq!(simplify(b"/../foo/bar"), b"/foo/bar");
        assert_eq!(simplify(b"/../foo/bar/.."), b"/foo/bar/..");
        assert_eq!(simplify(b"./"), b".");
        assert_eq!(simplify(b"/"), b"/");
        assert_eq!(simplify(b"/.."), b"/");
    }

    #[test]
    fn normalized() {
        assert!(is_normalized(b"/foo/bar"));
        assert!(is_normalized(b"/foo/bar/"));
        assert!(!is_normalized(b"/foo/../bar"));
        assert!(!is_normalized(b"/foo//bar"));
        assert!(!is_normalized(b"."));
    }
}
