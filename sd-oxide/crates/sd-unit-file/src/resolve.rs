// SPDX-License-Identifier: LGPL-2.1-or-later
//! The decisions of unit file resolution, ported from systemd v263 and kept
//! free of any file system or environment access: `lookup.rs` gathers the
//! facts (directory listings, symlink targets, masks, environment
//! variables) and hands them to the functions here as byte strings.
//!
//! What is ported, and from where:
//!
//! - the unit search path: `lookup_paths_init()` and
//!   `user_unit_search_dirs()` in `src/libsystemd/sd-path/path-lookup.c`,
//!   with the parts of `sd-path.c` they use ([`search_path`]);
//! - the map from unit names to unit files and aliases:
//!   `unit_file_build_name_map()`, `unit_file_resolve_symlink()`,
//!   `unit_validate_alias_symlink_or_warn()`, `unit_ids_map_get()` and
//!   `unit_file_find_fragment()` in `src/shared/unit-file.c` ([`wanted`],
//!   [`symlink_target`], [`ids_get`], [`build_names`], [`find_fragment`]);
//! - drop-ins: `unit_file_expand_dropin_names()` and
//!   `unit_file_find_dropin_dirs()` in `src/shared/dropin.c`, and what
//!   `conf_files_list_strv()` in `src/basic/conf-files.c` does with the
//!   directories found ([`dropin_names`], [`dropin_dirs`],
//!   [`dropin_file_ok`], [`merge_dropins`]).
//!
//! The loops over bytes and numbers this is built from (comparing, copying
//! and searching byte strings) are in the `sd-verified` crate, proved
//! there.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop and every recursion ends. This includes
//!   `path::startswith_at()`;
//! - [`parse`] returns exactly `parse_spec()`, the definition of a valid
//!   unit name and its parts, and [`name_template`] exactly
//!   `template_spec()`;
//! - every search path [`search_path`] returns has no two equal entries;
//! - [`find`] returns the first entry with the name asked for, so a name
//!   found in an earlier search directory wins, and [`wanted`] takes a
//!   directory entry exactly when it is a valid unit name not yet found;
//! - [`ids_get`] returns exactly `ids_get_spec()`: at most eight alias hops,
//!   and the template in place of an alias target that has no entry;
//! - [`fragment`] returns exactly `fragment_spec()`, and when
//!   [`find_fragment`] succeeds its unit file is that one: the name's own,
//!   else for an instance its template's;
//! - [`dropin_names`] returns exactly `dropin_names_spec()`, and its first
//!   entry is the name itself;
//! - [`merge_dropins`] returns drop-ins strictly ascending by file name
//!   (bytewise, as `strcmp()` orders them), so no name twice; each comes from
//!   the first directory that lists its name; and every listed name is there.
//!
//! Not proved, only free of panics: that the search path has the entries
//! upstream's has, alias validation ([`validate_alias`],
//! [`symlink_target`]), the set of names of a unit ([`find_fragment`]'s
//! second result, [`build_names`]), [`replace_instance`], and the order of
//! [`dropin_dirs`]. The specifications themselves are only as right as
//! their reading of upstream; the differential test
//! (`tests/resolve_differential.rs`) compares the results with v263 for all
//! of the above. `name.rs` builds the rest of unit name handling on
//! `parse()` and `parse_spec()`.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and knows the bytes of an array literal but
// not those of a byte string.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains, clippy::byte_char_slices)]
// The rest ask for another spelling of the same code. It is spelled the way
// the proofs follow it: explicit matches and lengths, and `&Vec` where the
// specification talks about the vector.
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::len_zero,
    clippy::match_like_matches_macro,
    clippy::ptr_arg,
    clippy::question_mark,
    clippy::single_match,
    clippy::vec_init_then_push
)]

use crate::path;
use sd_verified::bytes::{append, bytes_eq, contains, ends_with, find_first, find_last, tail_eq, to_vec, uniq};
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::{
    index, lemma_index, lemma_rindex, lemma_views_push, no_dups, opt_int, rindex, views,
};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// ---------------------------------------------------------------------------
// Unit names. Follows `unit_name_is_valid()` and friends in
// `src/basic/unit-name.c`, as far as resolution needs them.
// ---------------------------------------------------------------------------

/// `UnitType`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    Service,
    Mount,
    Swap,
    Socket,
    Target,
    Device,
    Automount,
    Timer,
    Path,
    Slice,
    Scope,
}

/// `unit_type_from_string()`.
pub open spec fn type_spec(s: Seq<u8>) -> Option<Ty> {
    if s == seq![b's', b'e', b'r', b'v', b'i', b'c', b'e'] {
        Some(Ty::Service)
    } else if s == seq![b'm', b'o', b'u', b'n', b't'] {
        Some(Ty::Mount)
    } else if s == seq![b's', b'w', b'a', b'p'] {
        Some(Ty::Swap)
    } else if s == seq![b's', b'o', b'c', b'k', b'e', b't'] {
        Some(Ty::Socket)
    } else if s == seq![b't', b'a', b'r', b'g', b'e', b't'] {
        Some(Ty::Target)
    } else if s == seq![b'd', b'e', b'v', b'i', b'c', b'e'] {
        Some(Ty::Device)
    } else if s == seq![b'a', b'u', b't', b'o', b'm', b'o', b'u', b'n', b't'] {
        Some(Ty::Automount)
    } else if s == seq![b't', b'i', b'm', b'e', b'r'] {
        Some(Ty::Timer)
    } else if s == seq![b'p', b'a', b't', b'h'] {
        Some(Ty::Path)
    } else if s == seq![b's', b'l', b'i', b'c', b'e'] {
        Some(Ty::Slice)
    } else if s == seq![b's', b'c', b'o', b'p', b'e'] {
        Some(Ty::Scope)
    } else {
        None
    }
}

/// The unit type that `n[from..]` names.
pub fn type_of(n: &[u8], from: usize) -> (r: Option<Ty>)
    requires
        from <= n.len(),
    ensures
        r == type_spec(n@.subrange(from as int, n.len() as int)),
{
    let service: [u8; 7] = [b's', b'e', b'r', b'v', b'i', b'c', b'e'];
    let mount: [u8; 5] = [b'm', b'o', b'u', b'n', b't'];
    let swap: [u8; 4] = [b's', b'w', b'a', b'p'];
    let socket: [u8; 6] = [b's', b'o', b'c', b'k', b'e', b't'];
    let target: [u8; 6] = [b't', b'a', b'r', b'g', b'e', b't'];
    let device: [u8; 6] = [b'd', b'e', b'v', b'i', b'c', b'e'];
    let automount: [u8; 9] = [b'a', b'u', b't', b'o', b'm', b'o', b'u', b'n', b't'];
    let timer: [u8; 5] = [b't', b'i', b'm', b'e', b'r'];
    let path: [u8; 4] = [b'p', b'a', b't', b'h'];
    let slice: [u8; 5] = [b's', b'l', b'i', b'c', b'e'];
    let scope: [u8; 5] = [b's', b'c', b'o', b'p', b'e'];
    assert(service@ =~= seq![b's', b'e', b'r', b'v', b'i', b'c', b'e']);
    assert(mount@ =~= seq![b'm', b'o', b'u', b'n', b't']);
    assert(swap@ =~= seq![b's', b'w', b'a', b'p']);
    assert(socket@ =~= seq![b's', b'o', b'c', b'k', b'e', b't']);
    assert(target@ =~= seq![b't', b'a', b'r', b'g', b'e', b't']);
    assert(device@ =~= seq![b'd', b'e', b'v', b'i', b'c', b'e']);
    assert(automount@ =~= seq![b'a', b'u', b't', b'o', b'm', b'o', b'u', b'n', b't']);
    assert(timer@ =~= seq![b't', b'i', b'm', b'e', b'r']);
    assert(path@ =~= seq![b'p', b'a', b't', b'h']);
    assert(slice@ =~= seq![b's', b'l', b'i', b'c', b'e']);
    assert(scope@ =~= seq![b's', b'c', b'o', b'p', b'e']);
    if tail_eq(n, from, &service) {
        Some(Ty::Service)
    } else if tail_eq(n, from, &mount) {
        Some(Ty::Mount)
    } else if tail_eq(n, from, &swap) {
        Some(Ty::Swap)
    } else if tail_eq(n, from, &socket) {
        Some(Ty::Socket)
    } else if tail_eq(n, from, &target) {
        Some(Ty::Target)
    } else if tail_eq(n, from, &device) {
        Some(Ty::Device)
    } else if tail_eq(n, from, &automount) {
        Some(Ty::Automount)
    } else if tail_eq(n, from, &timer) {
        Some(Ty::Timer)
    } else if tail_eq(n, from, &path) {
        Some(Ty::Path)
    } else if tail_eq(n, from, &slice) {
        Some(Ty::Slice)
    } else if tail_eq(n, from, &scope) {
        Some(Ty::Scope)
    } else {
        None
    }
}

/// `unit_type_may_alias()`.
// port: src/shared/unit-file.h unit_type_may_alias tested=resolve_differential
pub fn may_alias(t: Ty) -> bool {
    match t {
        Ty::Service | Ty::Socket | Ty::Target | Ty::Device | Ty::Timer | Ty::Path => true,
        _ => false,
    }
}

/// `unit_type_may_template()`.
// port: src/shared/unit-file.h unit_type_may_template tested=resolve_differential
pub fn may_template(t: Ty) -> bool {
    match t {
        Ty::Service | Ty::Socket | Ty::Target | Ty::Timer | Ty::Path => true,
        _ => false,
    }
}

/// `VALID_CHARS_WITH_AT`.
pub open spec fn valid_char_spec(c: u8) -> bool {
    (b'a' <= c <= b'z') || (b'A' <= c <= b'Z') || (b'0' <= c <= b'9') || c == b':' || c == b'-'
        || c == b'_' || c == b'.' || c == b'\\' || c == b'@'
}

pub(crate) fn valid_char(c: u8) -> (r: bool)
    ensures
        r == valid_char_spec(c),
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') || c == b':'
        || c == b'-' || c == b'_' || c == b'.' || c == b'\\' || c == b'@'
}

pub open spec fn all_valid_spec(s: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> valid_char_spec(#[trigger] s[j])
}

pub(crate) fn all_valid(s: &[u8], from: usize, end: usize) -> (r: bool)
    requires
        from <= end <= s.len(),
    ensures
        r == all_valid_spec(s@.subrange(from as int, end as int)),
{
    let mut i = from;
    while i < end
        invariant
            from <= i <= end <= s.len(),
            forall|j: int| from <= j < i ==> valid_char_spec(#[trigger] s[j]),
        decreases end - i,
    {
        if !valid_char(s[i]) {
            assert(s@.subrange(from as int, end as int)[i - from] == s[i as int]);
            return false;
        }
        i += 1;
    }
    assert forall|j: int| 0 <= j < end - from implies valid_char_spec(
        #[trigger] s@.subrange(from as int, end as int)[j],
    ) by {
        assert(s@.subrange(from as int, end as int)[j] == s[from + j]);
    }
    true
}

/// Where the parts of a valid unit name are: the first `@`, if any, the
/// last `.`, and the type that follows it.
pub struct Parts {
    pub at: Option<usize>,
    pub dot: usize,
    pub ty: Ty,
}

/// `unit_name_is_valid(n, UNIT_NAME_ANY)`, with the parts of the name.
pub open spec fn parse_spec(n: Seq<u8>) -> Option<Parts> {
    let dot = rindex(n, b'.');
    if n.len() == 0 || n.len() >= 256 || dot <= 0 {
        None
    } else {
        let ty = type_spec(n.subrange(dot + 1, n.len() as int));
        let at = index(n.subrange(0, dot), b'@');
        if ty is None || !all_valid_spec(n.subrange(0, dot)) || at == 0 {
            None
        } else {
            Some(
                Parts { at: if at < 0 {
                    None
                } else {
                    Some(at as usize)
                }, dot: dot as usize, ty: ty->0 },
            )
        }
    }
}

impl Parts {
    /// `UNIT_NAME_INSTANCE`: something between the `@` and the type.
    pub open spec fn is_instance_spec(self) -> bool {
        self.at matches Some(a) && a + 1 < self.dot
    }

    /// `UNIT_NAME_TEMPLATE`: nothing between the `@` and the type.
    pub open spec fn is_template_spec(self) -> bool {
        self.at matches Some(a) && a + 1 == self.dot
    }

    pub open spec fn wf(self, n: Seq<u8>) -> bool {
        &&& 0 < self.dot < n.len() < 256
        &&& self.at matches Some(a) ==> 0 < a < self.dot && n[a as int] == b'@'
    }

    pub fn is_instance(&self) -> (r: bool)
        ensures
            r == self.is_instance_spec(),
    {
        match self.at {
            Some(a) => a < usize::MAX && a + 1 < self.dot,
            None => false,
        }
    }

    pub fn is_template(&self) -> (r: bool)
        ensures
            r == self.is_template_spec(),
    {
        match self.at {
            Some(a) => a < usize::MAX && a + 1 == self.dot,
            None => false,
        }
    }

    /// Where the prefix ends: at the `@`, or at the type.
    pub fn prefix_len(&self) -> (r: usize)
        ensures
            r == (match self.at {
                Some(a) => a,
                None => self.dot,
            }),
    {
        match self.at {
            Some(a) => a,
            None => self.dot,
        }
    }
}

/// The parts of `n`, when it is a valid unit name.
pub fn parse(n: &[u8]) -> (r: Option<Parts>)
    ensures
        r == parse_spec(n@),
        r matches Some(p) ==> p.wf(n@),
{
    let len = n.len();
    if len == 0 || len >= 256 {
        return None;
    }
    assert(n@.subrange(0, len as int) =~= n@);
    let dot = match find_last(n, len, b'.') {
        None => return None,
        Some(d) => d,
    };
    if dot == 0 {
        return None;
    }
    let ty = match type_of(n, dot + 1) {
        None => return None,
        Some(t) => t,
    };
    if !all_valid(n, 0, dot) {
        return None;
    }
    match find_first(n, dot, b'@') {
        None => Some(Parts { at: None, dot, ty }),
        Some(a) => if a == 0 {
            None
        } else {
            Some(Parts { at: Some(a), dot, ty })
        },
    }
}

/// `unit_name_template()`: the name without its instance. `None` for a
/// name without `@`, and for anything that is not a unit name.
pub open spec fn template_spec(n: Seq<u8>) -> Option<Seq<u8>> {
    match parse_spec(n) {
        Some(p) => match p.at {
            Some(a) => Some(n.subrange(0, a + 1) + n.subrange(p.dot as int, n.len() as int)),
            None => None,
        },
        None => None,
    }
}

pub fn name_template(n: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        match r {
            Some(v) => template_spec(n@) == Some(v@),
            None => template_spec(n@) is None,
        },
{
    match parse(n) {
        Some(p) => match p.at {
            Some(a) => {
                let mut out = Vec::new();
                append(&mut out, slice_subrange(n, 0, a + 1));
                append(&mut out, slice_subrange(n, p.dot, n.len()));
                assert(out@ =~= n@.subrange(0, a + 1) + n@.subrange(p.dot as int, n.len() as int));
                Some(out)
            },
            None => None,
        },
        None => None,
    }
}

/// `unit_name_replace_instance()`: `original`, a template or an instance,
/// with `instance` in place of its own. `None` when either is not valid or
/// the result is too long.
pub fn replace_instance(original: &[u8], instance: &[u8]) -> Option<Vec<u8>> {
    let p = match parse(original) {
        Some(p) => p,
        None => return None,
    };
    let a = match p.at {
        Some(a) => a,
        None => return None,
    };
    if instance.len() == 0 || !all_valid(instance, 0, instance.len()) {
        return None;
    }
    let mut out = Vec::new();
    append(&mut out, slice_subrange(original, 0, a + 1));
    append(&mut out, instance);
    append(&mut out, slice_subrange(original, p.dot, original.len()));
    match parse(out.as_slice()) {
        Some(q) => if q.is_instance() {
            Some(out)
        } else {
            None
        },
        None => None,
    }
}

} // verus!

verus! {

// ---------------------------------------------------------------------------
// Drop-in names. Follows `unit_file_expand_dropin_names()` in
// `src/shared/dropin.c`.
// ---------------------------------------------------------------------------

/// `unit_name_build()`, without its checks: `prefix[@instance]suffix`, where
/// `suffix` starts with the dot.
pub open spec fn build_spec(prefix: Seq<u8>, at: bool, instance: Seq<u8>, suffix: Seq<u8>) -> Seq<u8> {
    if at {
        prefix + seq![b'@'] + instance + suffix
    } else {
        prefix + suffix
    }
}

fn build(prefix: &[u8], at: bool, instance: &[u8], suffix: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == build_spec(prefix@, at, instance@, suffix@),
{
    let mut out = Vec::new();
    append(&mut out, prefix);
    if at {
        out.push(b'@');
        append(&mut out, instance);
    }
    append(&mut out, suffix);
    assert(out@ =~= build_spec(prefix@, at, instance@, suffix@));
    out
}

/// How long the next shorter prefix of `p` that ends in a dash is: `foo-`
/// for `foo-bar`, and also for `foo-bar-`, whose own trailing dash does not
/// count. `None` when there is none, or only a leading dash.
pub open spec fn chop_spec(p: Seq<u8>) -> Option<int> {
    let n = rindex(p, b'-');
    if n <= 0 {
        None
    } else if n + 1 != p.len() {
        Some(n + 1)
    } else {
        let m = rindex(p.subrange(0, n), b'-');
        if m <= 0 {
            None
        } else {
            Some(m + 1)
        }
    }
}

fn chop(p: &[u8]) -> (r: Option<usize>)
    ensures
        match r {
            Some(l) => chop_spec(p@) == Some(l as int) && 0 < l < p.len(),
            None => chop_spec(p@) is None,
        },
{
    assert(p@.subrange(0, p.len() as int) =~= p@);
    let n = match find_last(p, p.len(), b'-') {
        None => return None,
        Some(n) => n,
    };
    if n == 0 {
        return None;
    }
    if n + 1 != p.len() {
        return Some(n + 1);
    }
    // A trailing dash: chop it off and try again, once.
    match find_last(p, n, b'-') {
        None => None,
        Some(m) => if m == 0 {
            None
        } else {
            Some(m + 1)
        },
    }
}

/// The names whose drop-in directories apply to the unit
/// `prefix[@instance]suffix`, most specific first: the name itself, for an
/// instance its template and what follows from that, then the same for
/// every shorter prefix that ends in a dash. For `foo-bar@x.service`:
/// `foo-bar@x.service`, `foo-bar@.service`, `foo-.service`,
/// `foo-@x.service`, `foo-@.service`. The dash prefixes of a template are
/// plain names, as upstream builds them.
pub open spec fn expand_spec(prefix: Seq<u8>, at: bool, instance: Seq<u8>, suffix: Seq<u8>) -> Seq<Seq<u8>>
    decreases prefix.len(), (if at && instance.len() > 0 { 1nat } else { 0nat }),
{
    let is_instance = at && instance.len() > 0;
    let own = seq![build_spec(prefix, at, instance, suffix)];
    let template = if is_instance {
        expand_spec(prefix, true, Seq::empty(), suffix)
    } else {
        Seq::empty()
    };
    let shorter = match chop_spec(prefix) {
        Some(l) => if 0 < l < prefix.len() {
            expand_spec(
                prefix.subrange(0, l),
                is_instance,
                if is_instance { instance } else { Seq::empty() },
                suffix,
            )
        } else {
            Seq::empty()
        },
        None => Seq::empty(),
    };
    own + template + shorter
}

fn expand(prefix: &[u8], at: bool, instance: &[u8], suffix: &[u8], out: &mut Vec<Vec<u8>>)
    ensures
        views(final(out)@) == views(old(out)@) + expand_spec(prefix@, at, instance@, suffix@),
    decreases prefix.len(), (if at && instance.len() > 0 { 1nat } else { 0nat }),
{
    let is_instance = at && instance.len() > 0;
    let empty = slice_subrange(instance, 0, 0);
    assert(empty@ =~= Seq::<u8>::empty());
    let own = build(prefix, at, instance, suffix);
    proof {
        lemma_views_push(out@, own);
    }
    out.push(own);
    let ghost v1 = views(out@);
    if is_instance {
        expand(prefix, true, empty, suffix, out);
    }
    let ghost v2 = views(out@);
    match chop(prefix) {
        Some(l) => {
            expand(slice_subrange(prefix, 0, l), is_instance, if is_instance { instance } else { empty }, suffix, out);
        },
        None => {},
    }
    assert(views(out@) =~= views(old(out)@) + expand_spec(prefix@, at, instance@, suffix@));
}

/// `unit_file_expand_dropin_names()`: the names whose drop-in directories
/// apply to `name`. Anything that is not a unit name, such as a bare unit
/// type, stands for itself only.
pub open spec fn dropin_names_spec(name: Seq<u8>) -> Seq<Seq<u8>> {
    match parse_spec(name) {
        None => seq![name],
        Some(p) => match p.at {
            Some(a) => expand_spec(
                name.subrange(0, a as int),
                true,
                name.subrange(a + 1, p.dot as int),
                name.subrange(p.dot as int, name.len() as int),
            ),
            None => expand_spec(
                name.subrange(0, p.dot as int),
                false,
                Seq::empty(),
                name.subrange(p.dot as int, name.len() as int),
            ),
        },
    }
}

// port: src/shared/dropin.c unit_file_expand_dropin_names tested=resolve_differential
pub fn dropin_names(name: &[u8]) -> (r: Vec<Vec<u8>>)
    ensures
        views(r@) == dropin_names_spec(name@),
        r.len() >= 1,
        r[0]@ == name@,
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    assert(views(out@) =~= Seq::<Seq<u8>>::empty());
    match parse(name) {
        None => {
            let own = to_vec(name);
            proof {
                lemma_views_push(out@, own);
            }
            out.push(own);
            assert(views(out@) =~= seq![name@]);
        },
        Some(p) => {
            let suffix = slice_subrange(name, p.dot, name.len());
            match p.at {
                Some(a) => {
                    let prefix = slice_subrange(name, 0, a);
                    let instance = slice_subrange(name, a + 1, p.dot);
                    expand(prefix, true, instance, suffix, &mut out);
                    assert(build_spec(prefix@, true, instance@, suffix@) =~= name@);
                    assert(views(out@) =~= expand_spec(prefix@, true, instance@, suffix@));
                },
                None => {
                    let prefix = slice_subrange(name, 0, p.dot);
                    let empty = slice_subrange(name, 0, 0);
                    assert(empty@ =~= Seq::<u8>::empty());
                    expand(prefix, false, empty, suffix, &mut out);
                    assert(build_spec(prefix@, false, empty@, suffix@) =~= name@);
                    assert(views(out@) =~= expand_spec(prefix@, false, empty@, suffix@));
                },
            }
            assert(views(out@)[0] == name@);
        },
    }
    assert(views(out@)[0] == out[0]@);
    out
}

// ---------------------------------------------------------------------------
// The shape and the order of the drop-in name list (resolve.md).
// ---------------------------------------------------------------------------

/// For a name with no `@` (`at == false`), every name `expand_spec` returns
/// is the type suffix kept behind a prefix of `prefix` cut back to a dash;
/// the full name `prefix + suffix` comes first; and the names are strictly
/// decreasing in length, so the most specific drop-in directory comes first
/// and none repeats.
pub proof fn lemma_expand_plain(prefix: Seq<u8>, suffix: Seq<u8>)
    requires
        prefix.len() >= 1,
    ensures
        ({
            let s = expand_spec(prefix, false, Seq::<u8>::empty(), suffix);
            &&& s.len() >= 1
            &&& s[0] == prefix + suffix
            &&& (forall|i: int|
                0 <= i < s.len() ==> exists|k: int|
                    0 < k <= prefix.len() && (#[trigger] s[i]) == prefix.subrange(0, k) + suffix)
            &&& (forall|i: int, j: int| #![trigger s[i], s[j]]
                0 <= i < j < s.len() ==> s[i].len() > s[j].len())
        }),
    decreases prefix.len(),
{
    let empty = Seq::<u8>::empty();
    let s = expand_spec(prefix, false, empty, suffix);
    let own = seq![build_spec(prefix, false, empty, suffix)];
    assert(build_spec(prefix, false, empty, suffix) == prefix + suffix);
    // `at == false` means `is_instance` is false: no template, and the
    // shorter call keeps `at == false`.
    match chop_spec(prefix) {
        Some(l) => {
            if 0 < l < prefix.len() {
                let sub = prefix.subrange(0, l);
                lemma_expand_plain(sub, suffix);
                let rest = expand_spec(sub, false, empty, suffix);
                assert(s == own + rest);
                assert(s.len() == 1 + rest.len());
                // Every element is a dash-cut prefix of `prefix`.
                assert forall|i: int| 0 <= i < s.len() implies exists|k: int|
                    0 < k <= prefix.len() && (#[trigger] s[i]) == prefix.subrange(0, k) + suffix by {
                    if i == 0 {
                        assert(prefix.subrange(0, prefix.len() as int) =~= prefix);
                        assert(s[0] == prefix.subrange(0, prefix.len() as int) + suffix);
                    } else {
                        assert(s[i] == rest[i - 1]);
                        let k = choose|k: int|
                            0 < k <= sub.len() && rest[i - 1] == sub.subrange(0, k) + suffix;
                        assert(0 < k <= sub.len() && rest[i - 1] == sub.subrange(0, k) + suffix);
                        assert(sub.subrange(0, k) =~= prefix.subrange(0, k));
                        assert(s[i] == prefix.subrange(0, k) + suffix);
                    }
                }
                // Strictly decreasing lengths.
                assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] s[i].len()
                    > #[trigger] s[j].len() by {
                    // The length of any element: its prefix cut plus the suffix.
                    assert(s[j] == rest[j - 1]);
                    let kj = choose|k: int|
                        0 < k <= sub.len() && rest[j - 1] == sub.subrange(0, k) + suffix;
                    assert(0 < kj <= sub.len() && rest[j - 1] == sub.subrange(0, kj) + suffix);
                    assert(s[j].len() == kj + suffix.len());
                    if i == 0 {
                        assert(s[0].len() == prefix.len() + suffix.len());
                        assert(kj <= l < prefix.len());
                    } else {
                        assert(s[i] == rest[i - 1]);
                        // The inner list is strictly decreasing (IH).
                        assert(rest[i - 1].len() > rest[j - 1].len());
                    }
                }
            } else {
                assert(s == own);
                assert(s.len() == 1);
                assert(prefix.subrange(0, prefix.len() as int) =~= prefix);
                assert(s[0] == prefix.subrange(0, prefix.len() as int) + suffix);
            }
        },
        None => {
            assert(s == own);
            assert(s.len() == 1);
            assert(prefix.subrange(0, prefix.len() as int) =~= prefix);
            assert(s[0] == prefix.subrange(0, prefix.len() as int) + suffix);
        },
    }
}

/// `parse_spec` accepts a name only with the dot past the start and inside
/// the name: the same well-formedness the executable `parse` guarantees.
pub proof fn lemma_parse_wf(n: Seq<u8>)
    ensures
        parse_spec(n) matches Some(p) ==> p.wf(n),
{
    let dot = rindex(n, b'.');
    lemma_rindex(n, b'.');
    if parse_spec(n) is Some {
        let at = index(n.subrange(0, dot), b'@');
        lemma_index(n.subrange(0, dot), b'@');
        if at >= 0 {
            assert(n.subrange(0, dot)[at] == n[at]);
        }
    }
}

/// resolve.md, drop-in directory order. For a valid unit name with no `@`,
/// such as `foo-bar-baz.service`, the names whose drop-in directories apply
/// are the name itself first, then the names made by cutting the
/// dash-separated prefix back one dash at a time and keeping the type
/// (`foo-bar-.service`, then `foo-.service`): strictly decreasing in length,
/// so the most specific comes first and none is repeated. Every name shares
/// the type suffix and is a prefix of the unit's own prefix. The first entry
/// is the unit's own name. (An instance name also brings in its template's
/// directories; `expand_spec` and the differential test pin that order.)
pub proof fn lemma_dropin_names_plain(name: Seq<u8>)
    requires
        parse_spec(name) matches Some(p) && p.at is None,
    ensures
        ({
            let p = parse_spec(name).unwrap();
            let prefix = name.subrange(0, p.dot as int);
            let suffix = name.subrange(p.dot as int, name.len() as int);
            let s = dropin_names_spec(name);
            &&& s.len() >= 1
            &&& s[0] == name
            &&& (forall|i: int|
                0 <= i < s.len() ==> exists|k: int|
                    0 < k <= prefix.len() && (#[trigger] s[i]) == prefix.subrange(0, k) + suffix)
            &&& (forall|i: int, j: int| #![trigger s[i], s[j]]
                0 <= i < j < s.len() ==> s[i].len() > s[j].len())
        }),
{
    let p = parse_spec(name).unwrap();
    let prefix = name.subrange(0, p.dot as int);
    let suffix = name.subrange(p.dot as int, name.len() as int);
    // No `@`, so `dropin_names_spec` is the plain expansion.
    assert(p.at is None);
    assert(dropin_names_spec(name) == expand_spec(prefix, false, Seq::<u8>::empty(), suffix));
    // `parse_spec` returns `Some` only when the dot is past the start.
    lemma_parse_wf(name);
    assert(0 < p.dot < name.len());
    assert(prefix.len() == p.dot);
    lemma_expand_plain(prefix, suffix);
    assert(prefix + suffix =~= name);
}

} // verus!

verus! {

// ---------------------------------------------------------------------------
// The map from unit names to unit files. Follows `src/shared/unit-file.c`.
// ---------------------------------------------------------------------------

/// What a name in a search directory stands for.
pub enum Target {
    /// A unit file: a regular file, or a symlink that leaves the search
    /// path (a linked unit file, or a mask). `path` is the entry itself,
    /// not where a symlink points. `masked` says the file is empty or
    /// `/dev/null`.
    File { path: Vec<u8>, masked: bool },
    /// A symlink to another unit name in the search path.
    Alias { name: Vec<u8> },
}

/// One name found in the search path. A list of these, in the order the
/// search directories give them, is upstream's `unit_ids_map`: the first
/// entry with a name is the one that counts.
pub struct IdEntry {
    pub name: Vec<u8>,
    pub target: Target,
}

/// The first entry at or after `from` that has the name `key`.
pub open spec fn first_idx(m: Seq<IdEntry>, key: Seq<u8>, from: int) -> Option<int>
    decreases m.len() - from,
{
    if from < 0 || from >= m.len() {
        None
    } else if m[from].name@ == key {
        Some(from)
    } else {
        first_idx(m, key, from + 1)
    }
}

pub open spec fn opt_idx(r: Option<usize>) -> Option<int> {
    match r {
        Some(i) => Some(i as int),
        None => None,
    }
}

/// `hashmap_get(unit_ids_map, key)`.
pub fn find(m: &Vec<IdEntry>, key: &[u8]) -> (r: Option<usize>)
    ensures
        opt_idx(r) == first_idx(m@, key@, 0),
        r matches Some(i) ==> i < m.len() && m[i as int].name@ == key@,
{
    let mut i = 0;
    while i < m.len()
        invariant
            i <= m.len(),
            first_idx(m@, key@, 0) == first_idx(m@, key@, i as int),
        decreases m.len() - i,
    {
        if bytes_eq(m[i].name.as_slice(), key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether a directory entry called `name` goes into the map: it is a valid
/// unit name, and no earlier search directory had it.
pub fn wanted(m: &Vec<IdEntry>, name: &[u8]) -> (r: bool)
    ensures
        r == (parse_spec(name@) is Some && first_idx(m@, name@, 0) is None),
{
    parse(name).is_some() && find(m, name).is_none()
}

/// The result of following a name through the map.
#[derive(PartialEq, Eq, Debug)]
pub enum Get {
    /// The entry with this index, a unit file.
    Found(usize),
    /// `-ENOENT`: no entry with the name.
    NotFound,
    /// `-ENXIO`: an alias points to a name that has no entry.
    Broken,
    /// `-ELOOP`: more than `FOLLOW_MAX` aliases in a row.
    Loop,
}

pub open spec fn alias_name(e: IdEntry) -> Option<Seq<u8>> {
    match e.target {
        Target::Alias { name } => Some(name@),
        Target::File { .. } => None,
    }
}

/// `unit_ids_map_get()`, `n` hops in: `id` is the alias target reached,
/// `None` at the start. Each hop looks up the current name, or, for an
/// alias target without an entry, its template; a file ends the search, an
/// alias goes on, for at most eight hops.
pub open spec fn ids_get_spec(m: Seq<IdEntry>, name: Seq<u8>, id: Option<Seq<u8>>, n: nat) -> Get
    decreases 8 - n,
{
    if n >= 8 {
        Get::Loop
    } else {
        let t = match id {
            None => first_idx(m, name, 0),
            Some(i) => match first_idx(m, i, 0) {
                Some(t) => Some(t),
                None => match template_spec(i) {
                    Some(template) => first_idx(m, template, 0),
                    None => None,
                },
            },
        };
        match t {
            None => if id is None {
                Get::NotFound
            } else {
                Get::Broken
            },
            Some(t) => match m[t].target {
                Target::File { .. } => Get::Found(t as usize),
                Target::Alias { name: a } => ids_get_spec(m, name, Some(a@), n + 1),
            },
        }
    }
}

fn alias_of(e: &IdEntry) -> (r: &[u8])
    requires
        alias_name(*e) is Some,
    ensures
        Some(r@) == alias_name(*e),
{
    match &e.target {
        Target::Alias { name } => name.as_slice(),
        Target::File { path, .. } => path.as_slice(),
    }
}

pub open spec fn cur_id(m: Seq<IdEntry>, cur: Option<usize>) -> Option<Seq<u8>> {
    match cur {
        Some(c) => alias_name(m[c as int]),
        None => None,
    }
}

/// `unit_ids_map_get()`: follow `name` through aliases to a unit file.
// port: src/shared/unit-file.c unit_ids_map_get tested=resolve_differential
pub fn ids_get(m: &Vec<IdEntry>, name: &[u8]) -> (r: Get)
    ensures
        r == ids_get_spec(m@, name@, None, 0),
        r matches Get::Found(i) ==> i < m.len() && alias_name(m[i as int]) is None,
{
    let mut cur: Option<usize> = None;
    let mut n: usize = 0;
    while n < 8
        invariant
            n <= 8,
            cur matches Some(c) ==> c < m.len() && alias_name(m[c as int]) is Some,
            ids_get_spec(m@, name@, None, 0) == ids_get_spec(m@, name@, cur_id(m@, cur), n as nat),
        decreases 8 - n,
    {
        let mut t = match cur {
            None => find(m, name),
            Some(c) => find(m, alias_of(&m[c])),
        };
        if t.is_none() {
            let id = match cur {
                None => return Get::NotFound,
                Some(c) => alias_of(&m[c]),
            };
            // The alias target has no entry of its own. For an instance,
            // go on with its template.
            match name_template(id) {
                None => return Get::Broken,
                Some(template) => {
                    t = find(m, template.as_slice());
                    if t.is_none() {
                        return Get::Broken;
                    }
                },
            }
        }
        let i = match t {
            Some(i) => i,
            None => return Get::Broken,
        };
        match &m[i].target {
            Target::File { .. } => return Get::Found(i),
            Target::Alias { .. } => {
                cur = Some(i);
            },
        }
        n += 1;
    }
    Get::Loop
}

/// What looking for a unit's file gives.
#[derive(PartialEq, Eq, Debug)]
pub enum Fragment {
    /// Not a valid unit name.
    Invalid,
    /// `-ELOOP` on the way.
    Loop,
    /// No unit file. Not an error: a unit may consist of drop-ins only.
    Missing,
    /// The entry with this index.
    Found(usize),
}

/// `unit_file_find_fragment()`'s choice of unit file: the one `name` leads
/// to; failing that, for an instance, the one its template leads to.
pub open spec fn fragment_spec(m: Seq<IdEntry>, name: Seq<u8>) -> Fragment {
    match parse_spec(name) {
        None => Fragment::Invalid,
        Some(p) => match ids_get_spec(m, name, None, 0) {
            Get::Found(i) => Fragment::Found(i),
            Get::Loop => Fragment::Loop,
            _ => if p.is_instance_spec() {
                match ids_get_spec(m, template_spec(name)->0, None, 0) {
                    Get::Found(i) => Fragment::Found(i),
                    Get::Loop => Fragment::Loop,
                    _ => Fragment::Missing,
                }
            } else {
                Fragment::Missing
            },
        },
    }
}

pub fn fragment(m: &Vec<IdEntry>, name: &[u8]) -> (r: Fragment)
    ensures
        r == fragment_spec(m@, name@),
        r matches Fragment::Found(i) ==> i < m.len() && alias_name(m[i as int]) is None,
{
    let p = match parse(name) {
        None => return Fragment::Invalid,
        Some(p) => p,
    };
    match ids_get(m, name) {
        Get::Found(i) => return Fragment::Found(i),
        Get::Loop => return Fragment::Loop,
        _ => {},
    }
    if !p.is_instance() {
        return Fragment::Missing;
    }
    match name_template(name) {
        None => Fragment::Missing,
        Some(template) => match ids_get(m, template.as_slice()) {
            Get::Found(i) => Fragment::Found(i),
            Get::Loop => Fragment::Loop,
            _ => Fragment::Missing,
        },
    }
}

/// `unit_validate_alias_symlink_or_warn()`: whether a symlink called `src`
/// may make that name an alias of the unit `dst`. Both are file names.
pub fn validate_alias(src: &[u8], dst: &[u8]) -> bool {
    validate_alias_errno(src, dst).is_ok()
}

/// As [`validate_alias`], with upstream's error: `EINVAL` (22) when the
/// name of the symlink is no unit name or of a type without aliases,
/// `ELOOP` (40) for an alias to itself, `EXDEV` (18) when the two names
/// do not go together.
// port: src/shared/unit-file.c unit_validate_alias_symlink_or_warn tested=resolve_differential
pub fn validate_alias_errno(src: &[u8], dst: &[u8]) -> (r: Result<(), i32>)
    ensures
        r matches Err(e) ==> e == 22 || e == 40 || e == 18,
{
    let s = match parse(src) {
        None => return Err(22),
        Some(s) => s,
    };
    if !may_alias(s.ty) {
        return Err(22);
    }
    if s.at.is_some() && !may_template(s.ty) {
        return Err(22);
    }
    if bytes_eq(src, dst) {
        return Err(40);
    }
    let d = match parse(dst) {
        None => return Err(18),
        Some(d) => d,
    };
    let same_kind = (s.at.is_none() && d.at.is_none()) || (s.is_template() && d.is_template()) || (
    s.is_instance() && d.is_instance());
    if !(same_kind || (s.is_instance() && d.is_template())) {
        return Err(18);
    }
    if d.is_instance() {
        match (s.at, d.at) {
            (Some(a), Some(b)) => {
                if !bytes_eq(slice_subrange(src, a + 1, s.dot), slice_subrange(dst, b + 1, d.dot)) {
                    return Err(18);
                }
            },
            _ => return Err(18),
        }
    }
    if s.ty == d.ty {
        Ok(())
    } else {
        Err(18)
    }
}

/// Where the last component of `p` starts, trailing slashes aside.
fn basename(p: &[u8]) -> (r: (usize, usize))
    ensures
        r.0 <= r.1 <= p.len(),
{
    let mut end = p.len();
    while end > 0 && p[end - 1] == b'/'
        invariant
            end <= p.len(),
        decreases end,
    {
        end -= 1;
    }
    match find_last(p, end, b'/') {
        Some(i) => (i + 1, end),
        None => (0, end),
    }
}

/// `unit_file_resolve_symlink()`, once the link is read: what the symlink
/// `filename` in the search directory `dir` stands for, where `simplified`
/// is its target as an absolute path without `.` and `..`, and `search` the
/// search path with its directories also resolved. A target inside the
/// search path makes an alias, if the names allow it (`None` if not);
/// anything else is a linked unit file.
// port: src/shared/unit-file.c unit_file_resolve_symlink tested=resolve_differential
pub fn symlink_target(dir: &[u8], filename: &[u8], simplified: &[u8], search: &Vec<Vec<u8>>) -> Option<Target> {
    let mut inside = false;
    let mut i = 0;
    while i < search.len() && !inside
        invariant
            i <= search.len(),
        decreases search.len() - i,
    {
        inside = path::startswith_at(simplified, search[i].as_slice()).is_some();
        i += 1;
    }
    if inside {
        let (start, end) = basename(simplified);
        let target_name = slice_subrange(simplified, start, end);
        if validate_alias(filename, target_name) {
            Some(Target::Alias { name: to_vec(target_name) })
        } else {
            None
        }
    } else {
        let mut path = to_vec(dir);
        path.push(b'/');
        append(&mut path, filename);
        Some(Target::File { path, masked: false })
    }
}

/// Upstream's `unit_name_map`: for a unit file's name, every name that
/// leads to it, itself included.
pub struct NameEntry {
    pub name: Vec<u8>,
    pub aliases: Vec<Vec<u8>>,
}

fn names_find(names: &Vec<NameEntry>, key: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < names.len(),
{
    let mut i = 0;
    while i < names.len()
        invariant
            i <= names.len(),
        decreases names.len() - i,
    {
        if bytes_eq(names[i].name.as_slice(), key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The second half of `unit_file_build_name_map()`: the reverse map. A name
/// that leads to a masked file, or nowhere, is left out. An instance name
/// that leads to a template counts as an alias of that template's instance.
// port: src/shared/unit-file.c unit_file_build_name_map tested=resolve_differential
pub fn build_names(m: &Vec<IdEntry>) -> Vec<NameEntry> {
    let mut names: Vec<NameEntry> = Vec::new();
    let mut s = 0;
    while s < m.len()
        invariant
            s <= m.len(),
        decreases m.len() - s,
    {
        let src = m[s].name.as_slice();
        s += 1;
        let i = match ids_get(m, src) {
            Get::Found(i) => i,
            _ => continue,
        };
        match &m[i].target {
            Target::File { masked, .. } => if *masked {
                continue;
            },
            Target::Alias { .. } => continue,
        }
        let mut dst = to_vec(m[i].name.as_slice());
        let template = match parse(dst.as_slice()) {
            Some(d) => d.is_template(),
            None => false,
        };
        if template {
            match parse(src) {
                Some(p) => match p.at {
                    Some(a) => if p.is_instance() {
                        match replace_instance(dst.as_slice(), slice_subrange(src, a + 1, p.dot)) {
                            Some(d) => dst = d,
                            None => continue,
                        }
                    },
                    None => {},
                },
                None => continue,
            }
        }
        match names_find(&names, dst.as_slice()) {
            Some(e) => {
                let mut entry = names.remove(e);
                entry.aliases.push(to_vec(src));
                names.insert(e, entry);
            },
            None => {
                let mut aliases = Vec::new();
                aliases.push(to_vec(src));
                names.push(NameEntry { name: dst, aliases });
            },
        }
    }
    names
}

fn set_put(set: &mut Vec<Vec<u8>>, name: &[u8]) {
    let mut i = 0;
    while i < set.len()
        invariant
            i <= set.len(),
        decreases set.len() - i,
    {
        if bytes_eq(set[i].as_slice(), name) {
            return;
        }
        i += 1;
    }
    set.push(to_vec(name));
}

/// `add_names()`. `instance` is the instance of the unit asked for, if it
/// is an instance. `false` stands for upstream's errors.
// port: src/shared/unit-file.c add_names tested=resolve_differential
fn add_names(
    m: &Vec<IdEntry>,
    names: &Vec<NameEntry>,
    fragment_basename: Option<&[u8]>,
    is_template: bool,
    instance: Option<&[u8]>,
    set: &mut Vec<Vec<u8>>,
    name: &[u8],
) -> bool {
    if !is_template {
        set_put(set, name);
    }
    let e = match names_find(names, name) {
        Some(e) => e,
        None => return true,
    };
    let aliases = &names[e].aliases;
    let mut k = 0;
    while k < aliases.len()
        invariant
            k <= aliases.len(),
        decreases aliases.len() - k,
    {
        let alias = aliases[k].as_slice();
        k += 1;
        let alias_is_template = match parse(alias) {
            Some(p) => p.is_template(),
            None => false,
        };
        match instance {
            Some(inst) => if alias_is_template {
                let full = match replace_instance(alias, inst) {
                    Some(f) => f,
                    None => return false,
                };
                // Leave out aliases that point somewhere else.
                match ids_get(m, full.as_slice()) {
                    Get::Loop => return false,
                    Get::Found(i) => match fragment_basename {
                        Some(b) => if !bytes_eq(m[i].name.as_slice(), b) {
                            continue;
                        },
                        None => {},
                    },
                    _ => {},
                }
                set_put(set, full.as_slice());
                continue;
            },
            None => {},
        }
        set_put(set, alias);
    }
    true
}

/// A unit's file and names.
pub struct Found {
    /// The index of the unit file's entry, if there is one.
    pub fragment: Option<usize>,
    /// Every name the unit has, in the order found: the name asked for
    /// first, unless it is a template without a file.
    pub names: Vec<Vec<u8>>,
}

pub open spec fn found_spec(f: Option<usize>) -> Fragment {
    match f {
        Some(i) => Fragment::Found(i),
        None => Fragment::Missing,
    }
}

/// `unit_file_find_fragment()`. An error is `Fragment::Invalid` or
/// `Fragment::Loop`.
// port: src/shared/unit-file.c unit_file_find_fragment tested=resolve_differential
pub fn find_fragment(m: &Vec<IdEntry>, names: &Vec<NameEntry>, unit_name: &[u8]) -> (r: Result<Found, Fragment>)
    ensures
        match r {
            Ok(f) => {
                &&& found_spec(f.fragment) == fragment_spec(m@, unit_name@)
                &&& f.fragment matches Some(i) ==> i < m.len() && alias_name(m[i as int]) is None
            },
            Err(e) => e != Fragment::Missing && !(e is Found),
        },
{
    let p = match parse(unit_name) {
        None => return Err(Fragment::Invalid),
        Some(p) => p,
    };
    let instance = match p.at {
        Some(a) => if p.is_instance() {
            Some(slice_subrange(unit_name, a + 1, p.dot))
        } else {
            None
        },
        None => None,
    };
    let mut set = Vec::new();
    if !add_names(m, names, None, p.is_template(), instance, &mut set, unit_name) {
        return Err(Fragment::Invalid);
    }
    let found = match fragment(m, unit_name) {
        Fragment::Found(i) => Some(i),
        Fragment::Missing => None,
        Fragment::Loop => return Err(Fragment::Loop),
        Fragment::Invalid => return Err(Fragment::Invalid),
    };
    match found {
        Some(i) => {
            // The unit file's own name, with the instance put in, is one of
            // the unit's names too, and so are its aliases.
            let base = m[i].name.as_slice();
            if !bytes_eq(base, unit_name) {
                if !add_names(m, names, Some(base), p.is_template(), instance, &mut set, base) {
                    return Err(Fragment::Invalid);
                }
            }
        },
        None => {},
    }
    Ok(Found { fragment: found, names: set })
}

} // verus!

verus! {

// ---------------------------------------------------------------------------
// The search path. Follows `lookup_paths_init()` in
// `src/libsystemd/sd-path/path-lookup.c`.
// ---------------------------------------------------------------------------

/// `RuntimeScope`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    /// The system manager's units.
    System,
    /// User units that the administrator and packages provide, as every
    /// user's manager sees them.
    Global,
    /// One user's manager.
    User,
}

/// Everything the search path depends on. The environment variables are
/// `None` when unset.
pub struct PathInput {
    pub scope: Scope,
    /// The directory to look in instead of `/`: absolute, simplified, and
    /// not `/` itself.
    pub root: Option<Vec<u8>>,
    /// `LOOKUP_PATHS_SPLIT_USR`: also search `/lib/systemd/system`.
    pub split_usr: bool,
    /// Search the generator directories: `LOOKUP_PATHS_EXCLUDE_GENERATED`
    /// is not set.
    pub generated: bool,
    /// The working directory, for relative entries, or the `errno` with
    /// which it cannot be had; that only counts if there is such an entry.
    pub cwd: Result<Vec<u8>, i32>,
    /// `$SYSTEMD_UNIT_PATH`.
    pub unit_path: Option<Vec<u8>>,
    /// `$HOME`, as set.
    pub home: Option<Vec<u8>>,
    /// What `get_home_dir()` gives: a valid, absolute `$HOME`, simplified,
    /// or else the user's home directory from the user database.
    pub home_dir: Option<Vec<u8>>,
    pub xdg_config_home: Option<Vec<u8>>,
    pub xdg_config_dirs: Option<Vec<u8>>,
    pub xdg_data_home: Option<Vec<u8>>,
    pub xdg_data_dirs: Option<Vec<u8>>,
    pub xdg_runtime_dir: Option<Vec<u8>>,
}

/// Why there is no search path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathError {
    /// `-EINVAL`: `$SYSTEMD_UNIT_PATH` starts with a colon or has an empty
    /// entry, or a root directory was given for a user manager.
    Invalid,
    /// No home directory to find the user's configuration in.
    NoHome,
    /// There is a relative entry, and no working directory: the `errno`.
    NoCwd(i32),
}

/// `ENOMEM`
const ENOMEM: i32 = 12;

fn is_absolute(p: &[u8]) -> bool {
    p.len() > 0 && p[0] == b'/'
}

/// `sd_path_lookup()` with a suffix: joined, then simplified.
// port: src/libsystemd/sd-path/sd-path.c sd_path_lookup partial
fn lookup(dir: &[u8], suffix: &[u8]) -> Vec<u8> {
    path::simplify(path::join(dir, suffix).as_slice())
}

/// `strv_split(s, ":")`: the entries between colons, empty ones dropped.
/// Nothing is unescaped or unquoted.
pub fn split_colon(s: &[u8]) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut cur: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
        decreases s.len() - i,
    {
        if s[i] == b':' {
            if cur.len() > 0 {
                out.push(cur);
                cur = Vec::new();
            }
        } else {
            cur.push(s[i]);
        }
        i += 1;
    }
    if cur.len() > 0 {
        out.push(cur);
    }
    out
}

/// `path_is_valid_search_path()`.
// port: src/libsystemd/sd-path/path-lookup.c path_is_valid_search_path tested=resolve_differential
fn valid_search_path(e: &[u8]) -> bool {
    if e.len() > 1 && e[0] == b':' {
        return false;
    }
    let mut i = 1;
    while i < e.len()
        invariant
            1 <= i,
        decreases e.len() - i,
    {
        if e[i - 1] == b':' && e[i] == b':' {
            return false;
        }
        i += 1;
    }
    true
}

fn lit(out: &mut Vec<Vec<u8>>, s: &[u8]) {
    out.push(to_vec(s));
}

fn lit_opt(out: &mut Vec<Vec<u8>>, s: &Option<Vec<u8>>) {
    match s {
        Some(v) => out.push(to_vec(v.as_slice())),
        None => {},
    }
}

/// An environment variable that only counts when it is an absolute path.
fn absolute(v: &Option<Vec<u8>>) -> Option<&[u8]> {
    match v {
        Some(p) => if is_absolute(p.as_slice()) {
            Some(p.as_slice())
        } else {
            None
        },
        None => None,
    }
}

/// `search_from_environment()` in `sd-path.c`, with `suffix` put after
/// each entry: the list in `env_search` if set, else `first` and `second`,
/// behind `env_home` if that is absolute, else `$HOME/home_suffix`.
// port: src/libsystemd/sd-path/sd-path.c search_from_environment partial
fn search_dirs(
    env_home: &Option<Vec<u8>>,
    home: &Option<Vec<u8>>,
    home_suffix: &[u8],
    env_search: &Option<Vec<u8>>,
    first: &[u8],
    second: Option<&[u8]>,
    suffix: &[u8],
) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = Vec::new();
    match absolute(env_home) {
        Some(e) => out.push(path::join(e, suffix)),
        None => match absolute(home) {
            Some(h) => out.push(path::join(path::join(h, home_suffix).as_slice(), suffix)),
            None => {},
        },
    }
    match env_search {
        Some(e) => {
            let l = split_colon(e.as_slice());
            let mut i = 0;
            while i < l.len()
                invariant
                    i <= l.len(),
                decreases l.len() - i,
            {
                out.push(path::join(l[i].as_slice(), suffix));
                i += 1;
            }
        },
        None => {
            out.push(path::join(first, suffix));
            match second {
                Some(s) => out.push(path::join(s, suffix)),
                None => {},
            }
        },
    }
    out
}

/// The directories below `$XDG_RUNTIME_DIR` and the user's configuration.
struct UserDirs {
    persistent_config: Vec<u8>,
    persistent_control: Vec<u8>,
    persistent_attached: Vec<u8>,
    runtime_config: Option<Vec<u8>>,
    runtime_control: Option<Vec<u8>>,
    runtime_attached: Option<Vec<u8>>,
    generator: Option<Vec<u8>>,
    generator_early: Option<Vec<u8>>,
    generator_late: Option<Vec<u8>>,
    transient: Option<Vec<u8>>,
}

fn user_dirs(input: &PathInput) -> Result<UserDirs, PathError> {
    let config: Vec<u8> = match absolute(&input.xdg_config_home) {
        Some(e) => to_vec(e),
        None => match &input.home_dir {
            Some(h) => path::join(h.as_slice(), b".config"),
            None => return Err(PathError::NoHome),
        },
    };
    let mut d = UserDirs {
        persistent_config: lookup(config.as_slice(), b"systemd/user"),
        persistent_control: lookup(config.as_slice(), b"systemd/user.control"),
        persistent_attached: lookup(config.as_slice(), b"systemd/user.attached"),
        runtime_config: None,
        runtime_control: None,
        runtime_attached: None,
        generator: None,
        generator_early: None,
        generator_late: None,
        transient: None,
    };
    // Without $XDG_RUNTIME_DIR there are no runtime directories at all.
    match absolute(&input.xdg_runtime_dir) {
        Some(rt) => {
            d.runtime_config = Some(lookup(rt, b"systemd/user"));
            d.runtime_control = Some(lookup(rt, b"systemd/user.control"));
            d.runtime_attached = Some(lookup(rt, b"systemd/user.attached"));
            d.transient = Some(lookup(rt, b"/systemd/transient"));
            if input.generated {
                let prefix = lookup(rt, b"/systemd");
                d.generator = Some(path::join(prefix.as_slice(), b"generator"));
                d.generator_early = Some(path::join(prefix.as_slice(), b"generator.early"));
                d.generator_late = Some(path::join(prefix.as_slice(), b"generator.late"));
            }
        },
        None => {},
    }
    Ok(d)
}

fn extend(out: &mut Vec<Vec<u8>>, l: &Vec<Vec<u8>>) {
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
        decreases l.len() - i,
    {
        out.push(to_vec(l[i].as_slice()));
        i += 1;
    }
}

/// `path_strv_make_absolute_cwd()`: every entry absolute and simplified.
/// The working directory is only asked for at a relative entry.
// port: src/basic/path-util.c path_strv_make_absolute_cwd tested=resolve_differential
fn make_absolute(l: &Vec<Vec<u8>>, cwd: &Result<Vec<u8>, i32>) -> (r: Result<Vec<Vec<u8>>, PathError>)
    ensures
        cwd is Ok ==> r is Ok,
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
        decreases l.len() - i,
    {
        let p = l[i].as_slice();
        if is_absolute(p) {
            out.push(path::simplify(p));
        } else {
            match cwd {
                Ok(d) => out.push(path::simplify(path::join(d.as_slice(), p).as_slice())),
                Err(e) => return Err(PathError::NoCwd(*e)),
            }
        }
        i += 1;
    }
    Ok(out)
}

/// The default search path of a scope, before `strv_uniq()`.
fn default_dirs(input: &PathInput) -> Result<Vec<Vec<u8>>, PathError> {
    let mut add: Vec<Vec<u8>> = Vec::new();
    match input.scope {
        Scope::System => {
            lit(&mut add, b"/etc/systemd/system.control");
            lit(&mut add, b"/run/systemd/system.control");
            lit(&mut add, b"/run/systemd/transient");
            if input.generated {
                lit(&mut add, b"/run/systemd/generator.early");
            }
            lit(&mut add, b"/etc/systemd/system");
            lit(&mut add, b"/etc/systemd/system.attached");
            lit(&mut add, b"/run/systemd/system");
            lit(&mut add, b"/run/systemd/system.attached");
            if input.generated {
                lit(&mut add, b"/run/systemd/generator");
            }
            lit(&mut add, b"/usr/local/lib/systemd/system");
            lit(&mut add, b"/usr/lib/systemd/system");
            if input.split_usr {
                lit(&mut add, b"/lib/systemd/system");
            }
            if input.generated {
                lit(&mut add, b"/run/systemd/generator.late");
            }
            Ok(add)
        },
        Scope::Global => {
            lit(&mut add, b"/etc/systemd/user");
            lit(&mut add, b"/run/systemd/user");
            lit(&mut add, b"/usr/local/share/systemd/user");
            lit(&mut add, b"/usr/share/systemd/user");
            lit(&mut add, b"/usr/local/lib/systemd/user");
            lit(&mut add, b"/usr/lib/systemd/user");
            Ok(add)
        },
        Scope::User => {
            let d = match user_dirs(input) {
                Ok(d) => d,
                Err(e) => return Err(e),
            };
            let config_dirs = search_dirs(
                &input.xdg_config_home,
                &input.home,
                b".config",
                &input.xdg_config_dirs,
                b"/etc",
                None,
                b"/systemd/user",
            );
            let data_dirs = search_dirs(
                &input.xdg_data_home,
                &input.home,
                b".local/share",
                &input.xdg_data_dirs,
                b"/usr/local/share",
                Some(b"/usr/share"),
                b"/systemd/user",
            );
            lit(&mut add, d.persistent_control.as_slice());
            lit_opt(&mut add, &d.runtime_control);
            lit_opt(&mut add, &d.transient);
            lit_opt(&mut add, &d.generator_early);
            lit(&mut add, d.persistent_config.as_slice());
            lit(&mut add, d.persistent_attached.as_slice());
            extend(&mut add, &config_dirs);
            // The global configuration ranks below the user's own of the
            // same kind.
            lit(&mut add, b"/etc/systemd/user");
            lit_opt(&mut add, &d.runtime_config);
            lit_opt(&mut add, &d.runtime_attached);
            lit(&mut add, b"/run/systemd/user");
            lit_opt(&mut add, &d.generator);
            extend(&mut add, &data_dirs);
            lit(&mut add, b"/usr/local/lib/systemd/user");
            lit(&mut add, b"/usr/local/share/systemd/user");
            lit(&mut add, b"/usr/lib/systemd/user");
            lit(&mut add, b"/usr/share/systemd/user");
            lit_opt(&mut add, &d.generator_late);
            match make_absolute(&add, &input.cwd) {
                Ok(l) => Ok(l),
                // user_unit_search_dirs() returns NULL, whatever went wrong
                Err(_) => Err(PathError::NoCwd(ENOMEM)),
            }
        },
    }
}

/// `generator_binary_paths_internal()`: where the generators of a manager
/// are looked for. `env` is `$SYSTEMD_GENERATOR_PATH` (or
/// `$SYSTEMD_ENVIRONMENT_GENERATOR_PATH`), which replaces `defaults`, or
/// goes in front of them if it ends in a colon; a default that is already
/// in the list is not added again. `get_paths_from_environ()` is the first
/// half: a list that starts with a colon or has an empty entry is refused,
/// and relative entries are made absolute with `cwd` (`safe_getcwd()`'s
/// error is returned if there is one and it is needed).
// port: src/libsystemd/sd-path/path-lookup.c get_paths_from_environ tested=path_differential
// port: src/libsystemd/sd-path/path-lookup.c generator_binary_paths_internal tested=path_differential
pub fn generator_paths(env: Option<&[u8]>, cwd: &Result<Vec<u8>, i32>, defaults: &Vec<Vec<u8>>) -> (r: Result<
    Vec<Vec<u8>>,
    PathError,
>)
    ensures
        env is None ==> r is Ok,
{
    let mut paths: Vec<Vec<u8>> = Vec::new();
    let mut add = true;
    match env {
        Some(e) => {
            if !valid_search_path(e) {
                return Err(PathError::Invalid);
            }
            add = e.len() > 0 && e[e.len() - 1] == b':';
            paths = match make_absolute(&split_colon(e), cwd) {
                Ok(l) => l,
                Err(e) => return Err(e),
            };
        },
        None => {},
    }
    if add {
        let mut i = 0;
        while i < defaults.len()
            invariant
                i <= defaults.len(),
            decreases defaults.len() - i,
        {
            if !contains(&paths, defaults[i].as_slice()) {
                paths.push(to_vec(defaults[i].as_slice()));
            }
            i += 1;
        }
    }
    Ok(paths)
}

/// `lookup_paths_init()`'s `search_path`: the directories to look for unit
/// files in, most important first. `$SYSTEMD_UNIT_PATH` replaces the
/// default directories, or goes in front of them if it ends in a colon.
// port: src/libsystemd/sd-path/path-lookup.c lookup_paths_init partial
pub fn search_path(input: &PathInput) -> (r: Result<Vec<Vec<u8>>, PathError>)
    ensures
        r matches Ok(v) ==> no_dups(views(v@)),
{
    if input.root.is_some() && input.scope == Scope::User {
        return Err(PathError::Invalid);
    }
    // Upstream fails on these before it looks at $SYSTEMD_UNIT_PATH.
    if input.scope == Scope::User {
        match user_dirs(input) {
            Ok(_) => {},
            Err(e) => return Err(e),
        }
    }
    let mut paths: Vec<Vec<u8>> = Vec::new();
    let mut defaults = true;
    match &input.unit_path {
        Some(e) => {
            let e = e.as_slice();
            if !valid_search_path(e) {
                return Err(PathError::Invalid);
            }
            defaults = e.len() > 0 && e[e.len() - 1] == b':';
            paths = match make_absolute(&split_colon(e), &input.cwd) {
                Ok(l) => l,
                Err(e) => return Err(e),
            };
        },
        None => {},
    }
    if defaults {
        match default_dirs(input) {
            Ok(add) => extend(&mut paths, &add),
            Err(e) => return Err(e),
        }
    }
    match &input.root {
        Some(root) => {
            let mut prefixed: Vec<Vec<u8>> = Vec::new();
            let mut i = 0;
            while i < paths.len()
                invariant
                    i <= paths.len(),
                decreases paths.len() - i,
            {
                prefixed.push(path::join(root.as_slice(), paths[i].as_slice()));
                i += 1;
            }
            paths = prefixed;
        },
        None => {},
    }
    Ok(uniq(&paths))
}

// ---------------------------------------------------------------------------
// Drop-ins. Follows `unit_file_find_dropin_dirs()` in `src/shared/dropin.c`
// and `conf_files_list_strv()` in `src/basic/conf-files.c`.
// ---------------------------------------------------------------------------

/// `unit_file_find_dropin_dirs()` before anything is looked at: the
/// directories that may hold drop-ins for a unit with these names, in the
/// order they are searched. For each name in turn, each search directory,
/// and in it the directory of the name, of its template and of its dash
/// prefixes; last, in each search directory, the one for the unit type,
/// such as `service.d`. `suffix` is `.d`.
// port: src/shared/dropin.c unit_file_find_dropin_dirs tested=resolve_differential
pub fn dropin_dirs(search: &Vec<Vec<u8>>, names: &Vec<Vec<u8>>, suffix: &[u8]) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut n = 0;
    while n < names.len()
        invariant
            n <= names.len(),
        decreases names.len() - n,
    {
        let candidates = dropin_names(names[n].as_slice());
        let mut s = 0;
        while s < search.len()
            invariant
                s <= search.len(),
            decreases search.len() - s,
        {
            let mut c = 0;
            while c < candidates.len()
                invariant
                    c <= candidates.len(),
                    s < search.len(),
                decreases candidates.len() - c,
            {
                let mut dir = to_vec(search[s].as_slice());
                dir.push(b'/');
                append(&mut dir, candidates[c].as_slice());
                append(&mut dir, suffix);
                out.push(dir);
                c += 1;
            }
            s += 1;
        }
        n += 1;
    }
    // All names of a unit have the same type, so the first will do.
    if names.len() > 0 {
        let name = names[0].as_slice();
        match parse(name) {
            Some(p) => {
                let mut s = 0;
                while s < search.len()
                    invariant
                        s <= search.len(),
                        p.wf(name@),
                    decreases search.len() - s,
                {
                    let mut dir = to_vec(search[s].as_slice());
                    dir.push(b'/');
                    append(&mut dir, slice_subrange(name, p.dot + 1, name.len()));
                    append(&mut dir, suffix);
                    out.push(dir);
                    s += 1;
                }
            },
            None => {},
        }
    }
    out
}

/// Whether a file in a drop-in directory counts: its name ends in `.conf`
/// and `hidden_or_backup_file()` does not hold. Of that function's tests
/// only the leading dot can apply to a name with this ending.
pub fn dropin_file_ok(name: &[u8]) -> bool {
    let conf: [u8; 5] = [b'.', b'c', b'o', b'n', b'f'];
    ends_with(name, &conf) && name[0] != b'.'
}

/// Whether an entry of a `.wants`, `.requires` or `.upholds` directory
/// counts: `conf_files_list_strv()` without a suffix keeps every name that
/// `hidden_or_backup_file()` does not hold for.
pub fn dependency_file_ok(name: &[u8]) -> bool {
    !path::hidden_or_backup_file(name)
}

/// `unit_symlink_name_compatible()`: a symlink named `symlink` may point to
/// a unit file named `target`: the same name, an instance to its template,
/// or, when the unit that has the symlink is an instance itself
/// (`instance_propagation`), a template to itself.
// port: src/shared/unit-file.c unit_symlink_name_compatible tested=settings_differential
pub fn symlink_name_compatible(symlink: &[u8], target: &[u8], instance_propagation: bool) -> bool {
    let p1 = parse(symlink);
    let same = bytes_eq(symlink, target);
    match &p1 {
        Some(p) => {
            if same && !p.is_template() {
                return true;
            }
        },
        None => {},
    }
    let template = match name_template(symlink) {
        Some(t) => t,
        None => return false,
    };
    let (instance1, template1) = match &p1 {
        Some(p) => (p.is_instance(), p.is_template()),
        None => (false, false),
    };
    let template2 = match parse(target) {
        Some(p) => p.is_template(),
        None => false,
    };
    if !template2 || !bytes_eq(template.as_slice(), target) {
        return false;
    }
    instance1 || (instance_propagation && template1)
}

/// How `strcmp()` orders byte strings.
pub open spec fn lex_lt(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len(),
{
    if b.len() == 0 {
        false
    } else if a.len() == 0 {
        true
    } else if a[0] != b[0] {
        a[0] < b[0]
    } else {
        lex_lt(a.skip(1), b.skip(1))
    }
}

proof fn lemma_lex_irreflexive(a: Seq<u8>)
    ensures
        !lex_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lex_irreflexive(a.skip(1));
    }
}

proof fn lemma_lex_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        lex_lt(a, b),
        lex_lt(b, c),
    ensures
        lex_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_lex_transitive(a.skip(1), b.skip(1), c.skip(1));
    }
}

enum Order {
    Less,
    Equal,
    Greater,
}

fn compare(a: &[u8], b: &[u8]) -> (r: Order)
    ensures
        match r {
            Order::Less => lex_lt(a@, b@),
            Order::Equal => a@ == b@,
            Order::Greater => lex_lt(b@, a@),
        },
{
    let mut i = 0;
    assert(a@.skip(0) =~= a@ && b@.skip(0) =~= b@);
    loop
        invariant
            i <= a.len(),
            i <= b.len(),
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
            lex_lt(a@, b@) == lex_lt(a@.skip(i as int), b@.skip(i as int)),
            lex_lt(b@, a@) == lex_lt(b@.skip(i as int), a@.skip(i as int)),
        decreases a.len() - i,
    {
        if i >= b.len() {
            if i >= a.len() {
                assert(a@ =~= b@);
                return Order::Equal;
            }
            return Order::Greater;
        }
        if i >= a.len() {
            return Order::Less;
        }
        if a[i] != b[i] {
            if a[i] < b[i] {
                return Order::Less;
            }
            return Order::Greater;
        }
        assert(a@.skip(i as int).skip(1) =~= a@.skip(i + 1));
        assert(b@.skip(i as int).skip(1) =~= b@.skip(i + 1));
        i += 1;
    }
}

/// A drop-in file: its name, and which of the directories it is in.
pub struct DropIn {
    pub dir: usize,
    pub name: Vec<u8>,
}

/// The directory listing `l` has the name `n`.
pub open spec fn listed(l: Seq<Vec<u8>>, n: Seq<u8>) -> bool {
    exists|k: int| 0 <= k < l.len() && l[k]@ == n
}

pub open spec fn has(o: Seq<DropIn>, n: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < o.len() && o[i].name@ == n
}

/// Strictly ascending by name.
pub open spec fn sorted(o: Seq<DropIn>) -> bool {
    forall|i: int, j: int| 0 <= i < j < o.len() ==> lex_lt(o[i].name@, o[j].name@)
}

/// The drop-in is in its directory, and in none before it.
pub open spec fn from_first(ls: Seq<Vec<Vec<u8>>>, e: DropIn) -> bool {
    &&& e.dir < ls.len()
    &&& listed(ls[e.dir as int]@, e.name@)
    &&& forall|d: int| 0 <= d < e.dir ==> !listed(#[trigger] ls[d]@, e.name@)
}

/// Where `name` is in `out`, or goes.
fn position(out: &Vec<DropIn>, name: &[u8]) -> (r: (usize, bool))
    requires
        sorted(out@),
    ensures
        r.0 <= out.len(),
        forall|i: int| 0 <= i < r.0 ==> lex_lt(out[i].name@, name@),
        r.1 ==> r.0 < out.len() && out[r.0 as int].name@ == name@,
        !r.1 ==> forall|i: int| r.0 <= i < out.len() ==> lex_lt(name@, out[i].name@),
{
    let mut pos = 0;
    while pos < out.len()
        invariant
            pos <= out.len(),
            sorted(out@),
            forall|i: int| 0 <= i < pos ==> lex_lt(out[i].name@, name@),
        decreases out.len() - pos,
    {
        match compare(out[pos].name.as_slice(), name) {
            Order::Less => {},
            Order::Equal => return (pos, true),
            Order::Greater => {
                assert forall|i: int| pos <= i < out.len() implies lex_lt(name@, out[i].name@) by {
                    if i > pos {
                        lemma_lex_transitive(name@, out[pos as int].name@, out[i].name@);
                    }
                }
                return (pos, false);
            },
        }
        pos += 1;
    }
    (pos, false)
}

proof fn lemma_has_insert(o: Seq<DropIn>, pos: int, e: DropIn, n: Seq<u8>)
    requires
        0 <= pos <= o.len(),
        has(o, n) || e.name@ == n,
    ensures
        has(o.insert(pos, e), n),
{
    let u = o.insert(pos, e);
    if e.name@ == n {
        assert(u[pos].name@ == n);
    } else {
        let i = choose|i: int| 0 <= i < o.len() && o[i].name@ == n;
        if i < pos {
            assert(u[i].name@ == n);
        } else {
            assert(u[i + 1].name@ == n);
        }
    }
}

/// What `conf_files_list_strv()` makes of directory listings, given in the
/// order the directories are searched: for each file name the first
/// directory that has it, sorted by file name.
// port: src/basic/conf-files.c conf_files_list_strv partial
pub fn merge_dropins(ls: &Vec<Vec<Vec<u8>>>) -> (out: Vec<DropIn>)
    ensures
        sorted(out@),
        forall|i: int| 0 <= i < out.len() ==> from_first(ls@, #[trigger] out[i]),
        forall|d: int, k: int|
            0 <= d < ls.len() && 0 <= k < ls[d].len() ==> has(out@, #[trigger] ls[d][k]@),
{
    let mut out: Vec<DropIn> = Vec::new();
    let mut d = 0;
    while d < ls.len()
        invariant
            d <= ls.len(),
            sorted(out@),
            forall|i: int| 0 <= i < out.len() ==> from_first(ls@, #[trigger] out[i]),
            forall|e: int, k: int| 0 <= e < d && 0 <= k < ls[e].len() ==> has(out@, #[trigger] ls[e][k]@),
        decreases ls.len() - d,
    {
        let mut k = 0;
        while k < ls[d].len()
            invariant
                d < ls.len(),
                k <= ls[d as int].len(),
                sorted(out@),
                forall|i: int| 0 <= i < out.len() ==> from_first(ls@, #[trigger] out[i]),
                forall|e: int, k: int| 0 <= e < d && 0 <= k < ls[e].len() ==> has(out@, #[trigger] ls[e][k]@),
                forall|j: int| 0 <= j < k ==> has(out@, #[trigger] ls[d as int][j]@),
            decreases ls[d as int].len() - k,
        {
            let name = ls[d][k].as_slice();
            let (pos, dup) = position(&out, name);
            if dup {
                assert(has(out@, name@));
            } else {
                let ghost old_out = out@;
                let entry = DropIn { dir: d, name: to_vec(name) };
                out.insert(pos, entry);
                proof {
                    let new_out = out@;
                    assert(new_out == old_out.insert(pos as int, entry));
                    // Still sorted.
                    assert forall|i: int, j: int| 0 <= i < j < new_out.len() implies lex_lt(
                        new_out[i].name@,
                        new_out[j].name@,
                    ) by {
                        if j < pos {
                            assert(new_out[i] == old_out[i] && new_out[j] == old_out[j]);
                        } else if j == pos {
                            assert(new_out[i] == old_out[i]);
                        } else if i < pos {
                            assert(new_out[i] == old_out[i] && new_out[j] == old_out[j - 1]);
                        } else if i == pos {
                            assert(new_out[j] == old_out[j - 1]);
                        } else {
                            assert(new_out[i] == old_out[i - 1] && new_out[j] == old_out[j - 1]);
                        }
                    }
                    // No earlier directory lists the name: its entry would
                    // be in `out` already.
                    assert forall|e: int| 0 <= e < d implies !listed(#[trigger] ls@[e]@, name@) by {
                        if listed(ls@[e]@, name@) {
                            let kk = choose|kk: int| 0 <= kk < ls@[e]@.len() && ls@[e]@[kk]@ == name@;
                            assert(has(old_out, ls[e][kk]@));
                            let i = choose|i: int| 0 <= i < old_out.len() && old_out[i].name@ == name@;
                            lemma_lex_irreflexive(name@);
                        }
                    }
                    assert(ls@[d as int]@[k as int]@ == name@);
                    assert(listed(ls@[d as int]@, name@));
                    assert(from_first(ls@, entry));
                    assert forall|i: int| 0 <= i < new_out.len() implies from_first(ls@, #[trigger] new_out[i]) by {
                        if i < pos {
                            assert(new_out[i] == old_out[i]);
                        } else if i > pos {
                            assert(new_out[i] == old_out[i - 1]);
                        }
                    }
                    assert forall|e: int, kk: int| 0 <= e < d && 0 <= kk < ls[e].len() implies has(
                        new_out,
                        #[trigger] ls[e][kk]@,
                    ) by {
                        lemma_has_insert(old_out, pos as int, entry, ls[e][kk]@);
                    }
                    assert forall|j: int| 0 <= j <= k implies has(new_out, #[trigger] ls[d as int][j]@) by {
                        lemma_has_insert(old_out, pos as int, entry, ls[d as int][j]@);
                    }
                }
            }
            k += 1;
        }
        d += 1;
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::{self, NameFlags, NameKind, UnitName};

    fn strs(l: &[Vec<u8>]) -> Vec<String> {
        l.iter().map(|n| String::from_utf8_lossy(n).into_owned()).collect()
    }

    /// `name.rs` validates with `parse()` too, but builds templates and
    /// instances with its own functions; the two must agree.
    #[test]
    fn names_agree_with_name_rs() {
        const PIECES: &[&str] = &[
            "a", "foo", "-", "--", "@", "@@", ".", "..", "_", ":", "\\", "\\x2d", "service", ".service", ".socket",
            ".mount", ".device", ".slice", ".swap", ".timer", ".path", ".scope", ".target", ".automount", ".wants",
            ".d", "/", " ", "*", "\u{e9}", "0", "A",
        ];
        // xorshift64*, as in the differential tests.
        let mut state = 0x5d0c_1de5_u64;
        let mut next = move |n: usize| {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            (state.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
        };
        let mut valid = 0;
        for round in 0..200_000 {
            let mut n = String::new();
            for _ in 0..1 + next(6) {
                n.push_str(PIECES.get(next(PIECES.len())).copied().unwrap_or("a"));
            }
            if round % 64 == 0 {
                // Around the length limit.
                n = format!("{}{n}", "x".repeat(240 + next(20)));
            }
            let ours = parse(n.as_bytes());
            let theirs = UnitName::parse(&n).ok();
            assert_eq!(ours.is_some(), theirs.is_some(), "{n:?}");
            assert_eq!(ours.is_some(), name::is_valid(&n, NameFlags::ANY), "{n:?}");
            assert_eq!(
                name_template(n.as_bytes()).map(|t| String::from_utf8_lossy(&t).into_owned()),
                name::template(&n).ok(),
                "{n:?}"
            );
            let instance = PIECES.get(next(PIECES.len())).copied().unwrap_or("a");
            assert_eq!(
                replace_instance(n.as_bytes(), instance.as_bytes()).map(|t| String::from_utf8_lossy(&t).into_owned()),
                name::replace_instance(&n, instance).ok(),
                "{n:?} {instance:?}"
            );
            let (Some(p), Some(u)) = (ours, theirs) else {
                continue;
            };
            valid += 1;
            let kind = if p.is_instance() {
                NameKind::Instance
            } else if p.is_template() {
                NameKind::Template
            } else {
                NameKind::Plain
            };
            assert_eq!(kind, u.kind(), "{n:?}");
            assert_eq!(n.get(..p.prefix_len()), Some(u.prefix()), "{n:?}");
            assert_eq!(n.get(p.dot + 1..), Some(u.unit_type().as_str()), "{n:?}");
            assert_eq!(format!("{:?}", p.ty).to_lowercase(), u.unit_type().as_str(), "{n:?}");
        }
        assert!(valid > 10_000, "only {valid} valid names generated");
    }

    #[test]
    fn dropin_name_expansion() {
        let names = |n: &str| strs(&dropin_names(n.as_bytes()));
        assert_eq!(names("foo.service"), ["foo.service"]);
        assert_eq!(names("service"), ["service"]);
        assert_eq!(names("not a unit"), ["not a unit"]);
        assert_eq!(names("foo-bar-waldo.service"), ["foo-bar-waldo.service", "foo-bar-.service", "foo-.service"]);
        assert_eq!(names("foo-bar-.service"), ["foo-bar-.service", "foo-.service"]);
        assert_eq!(names("-foo.service"), ["-foo.service"]);
        assert_eq!(names("foo--bar.service"), ["foo--bar.service", "foo--.service", "foo-.service"]);
        assert_eq!(names("foo@.service"), ["foo@.service"]);
        assert_eq!(names("foo@bar.service"), ["foo@bar.service", "foo@.service"]);
        // The dash prefixes of a template are plain names.
        assert_eq!(names("foo-bar@.service"), ["foo-bar@.service", "foo-.service"]);
        assert_eq!(
            names("foo-bar@x-y.service"),
            ["foo-bar@x-y.service", "foo-bar@.service", "foo-.service", "foo-@x-y.service", "foo-@.service"]
        );
    }

    fn file(name: &str, path: &str) -> IdEntry {
        IdEntry { name: name.into(), target: Target::File { path: path.into(), masked: false } }
    }

    fn alias(name: &str, to: &str) -> IdEntry {
        IdEntry { name: name.into(), target: Target::Alias { name: to.into() } }
    }

    /// The example in upstream's comment on `unit_file_find_fragment()`.
    #[test]
    fn fragments_and_names() {
        let m = vec![
            file("foo.service", "/u/foo.service"),
            alias("foo-alias.service", "foo.service"),
            file("foo@.service", "/u/foo@.service"),
            alias("foo-alias@.service", "foo@.service"),
            file("foo@inst.service", "/u/foo@inst.service"),
        ];
        let names = build_names(&m);
        let find = |n: &str| {
            let f = find_fragment(&m, &names, n.as_bytes()).ok();
            let fragment = f.as_ref().and_then(|f| f.fragment).and_then(|i| m.get(i)).map(|e| String::from_utf8_lossy(&e.name).into_owned());
            let mut all = f.map(|f| strs(&f.names)).unwrap_or_default();
            all.sort();
            (fragment.unwrap_or_default(), all.join(" "))
        };
        assert_eq!(find("foo.service"), ("foo.service".into(), "foo-alias.service foo.service".into()));
        assert_eq!(find("foo-alias.service"), ("foo.service".into(), "foo-alias.service foo.service".into()));
        assert_eq!(find("foo@.service"), ("foo@.service".into(), "foo-alias@.service foo@.service".into()));
        assert_eq!(find("foo-alias@.service"), ("foo@.service".into(), "foo-alias@.service foo@.service".into()));
        // An instance served by its template also gets the template's name,
        // which upstream's comment leaves out but its code adds.
        assert_eq!(
            find("foo@bar.service"),
            ("foo@.service".into(), "foo-alias@bar.service foo@.service foo@bar.service".into())
        );
        assert_eq!(
            find("foo-alias@bar.service"),
            ("foo@.service".into(), "foo-alias@bar.service foo@.service foo@bar.service".into())
        );
        // The comment promises `foo@inst.service` here, with both instance
        // names. The code gives the template: only an alias target falls
        // back to its template, and `foo-alias@inst.service` is no entry.
        assert_eq!(
            find("foo-alias@inst.service"),
            ("foo@.service".into(), "foo-alias@inst.service foo@.service".into())
        );
        assert_eq!(find("foo@inst.service"), ("foo@inst.service".into(), "foo@inst.service".into()));
        assert_eq!(find("bar.service"), (String::new(), "bar.service".into()));
        assert_eq!(find("not a unit"), (String::new(), String::new()));
    }

    #[test]
    fn alias_chains() {
        let mut m: Vec<IdEntry> = (0..9).map(|i| alias(&format!("a{i}.service"), &format!("a{}.service", i + 1))).collect();
        m.push(file("a9.service", "/u/a9.service"));
        m.push(alias("broken.service", "nowhere.service"));
        m.push(alias("x@i.service", "y@i.service"));
        m.push(file("y@.service", "/u/y@.service"));
        // Eight hops are followed, the ninth is not.
        assert_eq!(ids_get(&m, b"a2.service"), Get::Found(9));
        assert_eq!(ids_get(&m, b"a1.service"), Get::Loop);
        assert_eq!(ids_get(&m, b"nowhere.service"), Get::NotFound);
        assert_eq!(ids_get(&m, b"broken.service"), Get::Broken);
        // An alias target without a file falls back to its template.
        assert_eq!(ids_get(&m, b"x@i.service"), Get::Found(12));
        assert_eq!(fragment(&m, b"y@other.service"), Fragment::Found(12));
        assert_eq!(fragment(&m, b"z@other.service"), Fragment::Missing);
    }

    #[test]
    fn alias_validation() {
        assert!(validate_alias(b"a.service", b"b.service"));
        assert!(validate_alias(b"a@.service", b"b@.service"));
        assert!(validate_alias(b"a@x.service", b"b@x.service"));
        assert!(validate_alias(b"a@x.service", b"b@.service"));
        assert!(!validate_alias(b"a.service", b"a.service"));
        assert!(!validate_alias(b"a.service", b"b.socket"));
        assert!(!validate_alias(b"a@x.service", b"b@y.service"));
        assert!(!validate_alias(b"a@.service", b"b@x.service"));
        assert!(!validate_alias(b"a.service", b"b@.service"));
        assert!(!validate_alias(b"a.mount", b"b.mount"));
        assert!(!validate_alias(b"a.service", b"system"));
    }

    #[test]
    fn dropins_merge_by_name() {
        let l = |names: &[&str]| names.iter().map(|n| n.as_bytes().to_vec()).collect::<Vec<_>>();
        let merged = merge_dropins(&vec![l(&["20-b.conf", "10-a.conf"]), l(&[]), l(&["10-a.conf", "30-c.conf", "B.conf"])]);
        let got: Vec<(usize, String)> = merged.iter().map(|d| (d.dir, String::from_utf8_lossy(&d.name).into_owned())).collect();
        assert_eq!(
            got,
            [(0, "10-a.conf".into()), (0, "20-b.conf".into()), (2, "30-c.conf".into()), (2, "B.conf".into())]
        );
        assert!(dropin_file_ok(b"10-a.conf"));
        assert!(!dropin_file_ok(b".hidden.conf"));
        assert!(!dropin_file_ok(b".conf"));
        assert!(!dropin_file_ok(b"a.conf~"));
        assert!(!dropin_file_ok(b"conf"));
    }
}
