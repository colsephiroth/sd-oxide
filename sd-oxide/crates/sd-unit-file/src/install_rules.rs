// SPDX-License-Identifier: LGPL-2.1-or-later
//! The decisions behind the state of a unit file, ported from systemd
//! v263's `src/shared/install.c`: what the symlinks found in the search
//! path add up to (`find_symlinks_in_scope()`), what a symlink in a unit
//! directory means for a unit (`direct_symlink_matches()`), which names
//! `systemctl enable` would give a unit (`is_symlink_with_known_name()`),
//! and where the root directory ends in a path (`skip_root()`).
//! `install.rs` does the file system access around them.
//!
//! Everything here is in `verus!` and is checked by [Verus]. A plain build
//! erases the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing in this module panics: every index is in bounds, no
//!   arithmetic overflows, every loop ends;
//! - [`ScopeFindings::add`] is exactly `add_spec()`, one turn of
//!   upstream's loop over the search path, and [`ScopeFindings::state`]
//!   exactly `state_spec()`, its order of precedence: a symlink in the
//!   persistent configuration directory decides at once, then runtime,
//!   then the vendor's enablement, then (for an instance) any other
//!   symlink, then the links of the unit's own name.
//!   `scope_state_spec()` is the two over a whole search path;
//! - by `scope_state_spec()` a unit is never enabled, in either form, nor
//!   static by its symlinks, unless a directory held a symlink for it
//!   (`lemma_no_symlink_no_flag`, `lemma_enabled_needs_symlink`);
//! - [`direct_symlink`] returns exactly `direct_spec()`;
//! - [`skip_root`] returns a position inside the path at which a `/`
//!   stands, or the path's start when there is no root directory;
//! - [`dependency_dir_suffix`] returns where one of `.wants`, `.requires`
//!   and `.upholds` starts, exactly when the name ends in one;
//! - [`temporary_name`] of a file name is a hidden file name of at most 255
//!   bytes that still starts like the name it stands in for.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(clippy::indexing_slicing, clippy::len_zero, clippy::needless_return, clippy::ptr_arg, clippy::byte_char_slices)]

use crate::name::{instance_range, replace_instance_bytes, NameKind};
use crate::path::startswith_at;
use sd_verified::bytes::{bytes_eq, push_range};
use sd_verified::hex::hexchar;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `UnitFileState`, without the invalid value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnitFileState {
    Enabled,
    EnabledRuntime,
    Linked,
    LinkedRuntime,
    Alias,
    Masked,
    MaskedRuntime,
    Static,
    Disabled,
    Indirect,
    Generated,
    Transient,
    Bad,
}

/// `InstallMode`, without the invalid value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstallMode {
    Regular,
    Linked,
    Alias,
    Masked,
}

/// What `find_symlinks()` reports for one directory of the search path.
#[derive(Debug, Clone, Copy)]
pub struct DirFindings {
    /// A symlink for the unit is there: the function's positive result.
    pub found: bool,
    /// It is in a dependency directory, and is one that enabling makes.
    pub enablement: bool,
    /// A symlink of the unit's own name leads to a file of that name.
    pub same_name_link: bool,
}

/// Which kind of directory of the search path this is.
#[derive(Debug, Clone, Copy)]
pub struct Place {
    /// `lp->persistent_config`
    pub persistent_config: bool,
    /// `path_is_runtime()`
    pub runtime: bool,
    /// `path_is_vendor()`
    pub vendor: bool,
}

/// The flags `find_symlinks_in_scope()` gathers over the search path.
#[derive(Debug, Clone, Copy)]
pub struct ScopeFindings {
    pub enabled: bool,
    pub enabled_in_runtime: bool,
    pub enabled_at_all: bool,
    pub aliased_at_all: bool,
    pub same_name_link_config: bool,
    pub same_name_link_runtime: bool,
}

/// One step of the loop in `find_symlinks_in_scope()`.
pub open spec fn add_spec(s: ScopeFindings, f: DirFindings, p: Place) -> ScopeFindings {
    if s.enabled {
        s
    } else if f.found {
        if p.persistent_config {
            ScopeFindings { enabled: true, ..s }
        } else if p.runtime {
            ScopeFindings { enabled_in_runtime: true, ..s }
        } else if f.enablement && p.vendor {
            ScopeFindings { enabled_at_all: true, ..s }
        } else {
            ScopeFindings { aliased_at_all: true, ..s }
        }
    } else if f.same_name_link {
        if p.persistent_config {
            ScopeFindings { same_name_link_config: true, ..s }
        } else if p.runtime {
            ScopeFindings { same_name_link_runtime: true, ..s }
        } else {
            s
        }
    } else {
        s
    }
}

pub open spec fn empty_spec() -> ScopeFindings {
    ScopeFindings {
        enabled: false,
        enabled_in_runtime: false,
        enabled_at_all: false,
        aliased_at_all: false,
        same_name_link_config: false,
        same_name_link_runtime: false,
    }
}

/// The flags after these directories, first to last.
pub open spec fn fold_spec(dirs: Seq<(DirFindings, Place)>) -> ScopeFindings
    decreases dirs.len(),
{
    if dirs.len() == 0 {
        empty_spec()
    } else {
        add_spec(fold_spec(dirs.drop_last()), dirs.last().0, dirs.last().1)
    }
}

/// What the flags mean: the end of `find_symlinks_in_scope()`.
pub open spec fn state_spec(s: ScopeFindings, instance: bool) -> Option<UnitFileState> {
    if s.enabled {
        Some(UnitFileState::Enabled)
    } else if s.enabled_in_runtime {
        Some(UnitFileState::EnabledRuntime)
    } else if s.enabled_at_all {
        Some(UnitFileState::Enabled)
    } else if s.aliased_at_all && instance {
        Some(UnitFileState::Static)
    } else if s.same_name_link_config {
        Some(UnitFileState::Linked)
    } else if s.same_name_link_runtime {
        Some(UnitFileState::LinkedRuntime)
    } else {
        None
    }
}

/// `find_symlinks_in_scope()` for the whole search path.
pub open spec fn scope_state_spec(dirs: Seq<(DirFindings, Place)>, instance: bool) -> Option<UnitFileState> {
    state_spec(fold_spec(dirs), instance)
}

/// A directory without a symlink for the unit changes none of the flags
/// that mean enabled or static.
pub proof fn lemma_no_symlink_no_flag(s: ScopeFindings, f: DirFindings, p: Place)
    requires
        !f.found,
    ensures
        add_spec(s, f, p).enabled == s.enabled,
        add_spec(s, f, p).enabled_in_runtime == s.enabled_in_runtime,
        add_spec(s, f, p).enabled_at_all == s.enabled_at_all,
        add_spec(s, f, p).aliased_at_all == s.aliased_at_all,
{
}

/// No directory holds a symlink for the unit: nothing reports it enabled.
pub proof fn lemma_enabled_needs_symlink(dirs: Seq<(DirFindings, Place)>, instance: bool)
    requires
        forall|i: int| 0 <= i < dirs.len() ==> !(#[trigger] dirs[i]).0.found,
    ensures
        state_spec(fold_spec(dirs), instance) != Some(UnitFileState::Enabled),
        state_spec(fold_spec(dirs), instance) != Some(UnitFileState::EnabledRuntime),
        state_spec(fold_spec(dirs), instance) != Some(UnitFileState::Static),
{
    lemma_nothing_found(dirs);
}

proof fn lemma_nothing_found(dirs: Seq<(DirFindings, Place)>)
    requires
        forall|i: int| 0 <= i < dirs.len() ==> !(#[trigger] dirs[i]).0.found,
    ensures
        !fold_spec(dirs).enabled,
        !fold_spec(dirs).enabled_in_runtime,
        !fold_spec(dirs).enabled_at_all,
        !fold_spec(dirs).aliased_at_all,
    decreases dirs.len(),
{
    if dirs.len() > 0 {
        let rest = dirs.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i]).0.found by {
            assert(rest[i] == dirs[i]);
        }
        lemma_nothing_found(rest);
        assert(!dirs[dirs.len() - 1].0.found);
        lemma_no_symlink_no_flag(fold_spec(rest), dirs.last().0, dirs.last().1);
    }
}

/// Some directory of the search path holds a symlink for the unit in the
/// persistent configuration directory.
pub open spec fn has_persistent(dirs: Seq<(DirFindings, Place)>) -> bool {
    exists|i: int| 0 <= i < dirs.len() && (#[trigger] dirs[i]).0.found && dirs[i].1.persistent_config
}

/// Some directory holds a symlink for the unit in a runtime directory (one
/// that is not persistent configuration).
pub open spec fn has_runtime(dirs: Seq<(DirFindings, Place)>) -> bool {
    exists|i: int|
        0 <= i < dirs.len() && (#[trigger] dirs[i]).0.found && !dirs[i].1.persistent_config && dirs[i].1.runtime
}

/// One step sets `enabled` exactly when it was set before or this directory
/// is a persistent-configuration directory that holds a symlink.
proof fn lemma_add_step(s: ScopeFindings, f: DirFindings, p: Place)
    ensures
        add_spec(s, f, p).enabled == (s.enabled || (f.found && p.persistent_config)),
{
}

/// The `enabled` flag is set exactly by a persistent-configuration symlink,
/// whatever else the search path holds and in whatever order.
proof fn lemma_enabled_iff_persistent(dirs: Seq<(DirFindings, Place)>)
    ensures
        fold_spec(dirs).enabled == has_persistent(dirs),
    decreases dirs.len(),
{
    if dirs.len() > 0 {
        let rest = dirs.drop_last();
        let last = dirs.last();
        lemma_enabled_iff_persistent(rest);
        lemma_add_step(fold_spec(rest), last.0, last.1);
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == dirs[i] by {}
        assert(has_persistent(dirs) == (has_persistent(rest) || (last.0.found && last.1.persistent_config))) by {
            if has_persistent(dirs) {
                let i = choose|i: int|
                    0 <= i < dirs.len() && (#[trigger] dirs[i]).0.found && dirs[i].1.persistent_config;
                if i < rest.len() {
                    assert(rest[i].0.found && rest[i].1.persistent_config);
                }
            }
            if has_persistent(rest) {
                let i = choose|i: int|
                    0 <= i < rest.len() && (#[trigger] rest[i]).0.found && rest[i].1.persistent_config;
                assert(dirs[i].0.found && dirs[i].1.persistent_config);
            }
            if last.0.found && last.1.persistent_config {
                assert(dirs[dirs.len() - 1].0.found && dirs[dirs.len() - 1].1.persistent_config);
            }
        }
    }
}

/// Without a persistent symlink, the `enabled_in_runtime` flag is set
/// exactly by a runtime symlink, whatever else is there and in what order.
proof fn lemma_runtime_iff(dirs: Seq<(DirFindings, Place)>)
    requires
        !has_persistent(dirs),
    ensures
        fold_spec(dirs).enabled_in_runtime == has_runtime(dirs),
        !fold_spec(dirs).enabled,
    decreases dirs.len(),
{
    lemma_enabled_iff_persistent(dirs);
    if dirs.len() > 0 {
        let rest = dirs.drop_last();
        let last = dirs.last();
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == dirs[i] by {}
        assert(!has_persistent(rest)) by {
            if has_persistent(rest) {
                let i = choose|i: int|
                    0 <= i < rest.len() && (#[trigger] rest[i]).0.found && rest[i].1.persistent_config;
                assert(dirs[i].0.found && dirs[i].1.persistent_config);
            }
        }
        lemma_runtime_iff(rest);
        lemma_enabled_iff_persistent(rest);
        assert(!(last.0.found && last.1.persistent_config)) by {
            if last.0.found && last.1.persistent_config {
                assert(dirs[dirs.len() - 1].0.found && dirs[dirs.len() - 1].1.persistent_config);
            }
        }
        assert(has_runtime(dirs) == (has_runtime(rest) || (last.0.found && !last.1.persistent_config
            && last.1.runtime))) by {
            if has_runtime(dirs) {
                let i = choose|i: int|
                    0 <= i < dirs.len() && (#[trigger] dirs[i]).0.found && !dirs[i].1.persistent_config
                        && dirs[i].1.runtime;
                if i < rest.len() {
                    assert(rest[i].0.found && !rest[i].1.persistent_config && rest[i].1.runtime);
                }
            }
            if has_runtime(rest) {
                let i = choose|i: int|
                    0 <= i < rest.len() && (#[trigger] rest[i]).0.found && !rest[i].1.persistent_config
                        && rest[i].1.runtime;
                assert(dirs[i].0.found && !dirs[i].1.persistent_config && dirs[i].1.runtime);
            }
        }
    }
}

/// A persistent symlink outweighs a runtime one, and a runtime one the
/// vendor's: whatever else the search path holds, and in whatever order the
/// directories are visited, the state a persistent symlink gives is
/// `Enabled`, and, failing that, a runtime symlink gives `EnabledRuntime`.
pub proof fn lemma_scope_precedence(dirs: Seq<(DirFindings, Place)>, instance: bool)
    ensures
        has_persistent(dirs) ==> state_spec(fold_spec(dirs), instance) == Some(UnitFileState::Enabled),
        !has_persistent(dirs) && has_runtime(dirs) ==> state_spec(fold_spec(dirs), instance) == Some(
            UnitFileState::EnabledRuntime,
        ),
{
    lemma_enabled_iff_persistent(dirs);
    if !has_persistent(dirs) {
        lemma_runtime_iff(dirs);
    }
}

impl ScopeFindings {
    pub fn new() -> (r: ScopeFindings)
        ensures
            r == empty_spec(),
    {
        ScopeFindings {
            enabled: false,
            enabled_in_runtime: false,
            enabled_at_all: false,
            aliased_at_all: false,
            same_name_link_config: false,
            same_name_link_runtime: false,
        }
    }

    /// Take in what one directory holds. True when that settles it: the
    /// unit is enabled, whatever the later directories hold.
    // port: src/shared/install.c find_symlinks_in_scope partial
    pub fn add(&mut self, f: DirFindings, p: Place) -> (done: bool)
        requires
            !old(self).enabled,
        ensures
            *final(self) == add_spec(*old(self), f, p),
            done == final(self).enabled,
    {
        if f.found {
            if p.persistent_config {
                self.enabled = true;
                return true;
            }
            if p.runtime {
                self.enabled_in_runtime = true;
            } else if f.enablement && p.vendor {
                // The vendor installed a symlink below /usr in a directory
                // that [Install] names. PID 1 acts on it as on one in /etc.
                self.enabled_at_all = true;
            } else {
                // An alias, a dependency the vendor installed besides, or
                // a symlink in one of the remaining directories.
                self.aliased_at_all = true;
            }
        } else if f.same_name_link {
            if p.persistent_config {
                self.same_name_link_config = true;
            } else if p.runtime {
                self.same_name_link_runtime = true;
            }
        }
        false
    }

    /// The state the symlinks give, if any. `instance`: the unit is an
    /// instance, for which any other symlink means "static".
    pub fn state(&self, instance: bool) -> (r: Option<UnitFileState>)
        ensures
            r == state_spec(*self, instance),
    {
        if self.enabled {
            Some(UnitFileState::Enabled)
        } else if self.enabled_in_runtime {
            Some(UnitFileState::EnabledRuntime)
        } else if self.enabled_at_all {
            Some(UnitFileState::Enabled)
        } else if self.aliased_at_all && instance {
            Some(UnitFileState::Static)
        } else if self.same_name_link_config {
            Some(UnitFileState::Linked)
        } else if self.same_name_link_runtime {
            Some(UnitFileState::LinkedRuntime)
        } else {
            None
        }
    }
}

/// What a symlink that is the unit file means, in
/// `unit_file_load_or_readlink()`: `masked` when it leads to `/dev/null`
/// or an empty file, `inside` when it leads into the search path.
pub fn symlink_mode(masked: bool, inside: bool) -> (r: InstallMode)
    ensures
        masked ==> r == InstallMode::Masked,
        !masked ==> r == if inside { InstallMode::Alias } else { InstallMode::Linked },
{
    if masked {
        InstallMode::Masked
    } else if inside {
        InstallMode::Alias
    } else {
        InstallMode::Linked
    }
}

/// How much of a name `temporary_name()` keeps: `NAME_MAX` without `.#` and
/// 16 digits.
pub const TEMPORARY_NAME_KEEPS: usize = 237;

/// What stands in for the file `name` while it is replaced, in the same
/// directory: `.#NAME` and `random` in 16 hexadecimal digits, `name` cut so
/// that the whole fits in a file name.
// port: src/basic/tmpfile-util.c tempfn_random partial
// port: src/basic/tmpfile-util.c tempfn_build partial
// port: src/basic/string-util.c strshorten partial
pub fn temporary_name(name: &[u8], random: u64) -> (r: Vec<u8>)
    ensures
        r.len() <= 255,
        r.len() == 18 + if name.len() < TEMPORARY_NAME_KEEPS { name.len() } else { TEMPORARY_NAME_KEEPS },
        r[0] == b'.' && r[1] == b'#',
        r@.subrange(2, r.len() - 16) == name@.subrange(0, r.len() - 18),
        (forall|i: int| 0 <= i < name.len() ==> name[i] != b'/' && name[i] != 0) ==> forall|i: int|
            0 <= i < r.len() ==> r[i] != b'/' && r[i] != 0,
{
    let keep = if name.len() < TEMPORARY_NAME_KEEPS { name.len() } else { TEMPORARY_NAME_KEEPS };
    let mut out: Vec<u8> = Vec::new();
    out.push(b'.');
    out.push(b'#');
    push_range(&mut out, name, 0, keep);
    let ghost start = seq![b'.', b'#'] + name@.subrange(0, keep as int);
    assert(out@ =~= start);
    let mut shift: u32 = 64;
    while shift > 0
        invariant
            shift <= 64,
            shift % 4 == 0,
            keep <= name.len(),
            keep <= TEMPORARY_NAME_KEEPS,
            start == seq![b'.', b'#'] + name@.subrange(0, keep as int),
            out.len() == start.len() + (64 - shift) / 4,
            forall|i: int| 0 <= i < start.len() ==> out[i] == start[i],
            forall|i: int| start.len() <= i < out.len() ==> out[i] != b'/' && out[i] != 0,
        decreases shift,
    {
        shift -= 4;
        assert((random >> shift) & 15 < 16) by (bit_vector);
        let nibble = ((random >> shift) & 15) as u8;
        out.push(hexchar(nibble));
    }
    assert(out[0] == start[0] && out[1] == start[1]);
    assert forall|i: int| 0 <= i < keep implies out[i + 2] == name[i] by {
        assert(start[i + 2] == name[i]);
    }
    assert(out@.subrange(2, out.len() - 16) =~= name@.subrange(0, keep as int));
    assert forall|i: int| 2 <= i < 2 + keep implies out[i] == name[i - 2] by {
        assert(start[i] == name[i - 2]);
    }
    out
}

/// The state of a unit file that no symlink of its `[Install]` section
/// points to: the end of `unit_file_lookup_state_cached()`.
pub fn unlinked_state(other_names: bool, has_rules: bool, has_also: bool) -> (r: UnitFileState)
    ensures
        r == if other_names {
            UnitFileState::Indirect
        } else if has_rules {
            UnitFileState::Disabled
        } else if has_also {
            UnitFileState::Indirect
        } else {
            UnitFileState::Static
        },
{
    if other_names {
        UnitFileState::Indirect
    } else if has_rules {
        UnitFileState::Disabled
    } else if has_also {
        UnitFileState::Indirect
    } else {
        UnitFileState::Static
    }
}

/// What a symlink in a unit directory is to a unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Direct {
    /// Neither named like the unit nor leading to a file named like it.
    Unrelated,
    /// Named like the unit and leading to a file of that name: a unit
    /// file linked in.
    SameName,
    /// One of the two: another name for the unit, if the caller accepts
    /// the name.
    Candidate,
}

pub open spec fn direct_spec(unit: Seq<u8>, name: Seq<u8>, target: Option<Seq<u8>>, ignore_same_name: bool) -> Direct {
    let found_dest = target == Some(unit);
    let found_path = !ignore_same_name && name == unit;
    if found_path && found_dest {
        Direct::SameName
    } else if !found_path && !found_dest {
        Direct::Unrelated
    } else {
        Direct::Candidate
    }
}

/// `direct_symlink_matches()` before the name is looked at: the symlink
/// `name` leads to a file called `target_name`.
// port: src/shared/install.c direct_symlink_matches tested=install_differential
pub fn direct_symlink(unit: &[u8], name: &[u8], target_name: Option<&[u8]>, ignore_same_name: bool) -> (r: Direct)
    ensures
        r == direct_spec(
            unit@,
            name@,
            match target_name {
                Some(t) => Some(t@),
                None => None,
            },
            ignore_same_name,
        ),
{
    let found_dest = match target_name {
        Some(t) => bytes_eq(t, unit),
        None => false,
    };
    let found_path = !ignore_same_name && bytes_eq(name, unit);
    if found_path && found_dest {
        Direct::SameName
    } else if !found_path && !found_dest {
        Direct::Unrelated
    } else {
        Direct::Candidate
    }
}

/// The instance of an instance name.
pub fn instance_of(name: &[u8]) -> (r: Option<&[u8]>) {
    match instance_range(name) {
        Some((NameKind::Instance, Some((a, b)))) => Some(slice_subrange(name, a, b)),
        _ => None,
    }
}

/// Whether `name` is a name `systemctl enable` gives the unit: its own,
/// one of its aliases, or for a template the default instance.
// port: src/shared/install.c is_symlink_with_known_name tested=install_differential
pub fn known_name(unit: &[u8], aliases: &Vec<Vec<u8>>, default_instance: Option<&[u8]>, name: &[u8]) -> (r: bool)
    ensures
        name@ == unit@ ==> r,
{
    if bytes_eq(name, unit) {
        return true;
    }
    let mut i = 0;
    while i < aliases.len()
        invariant
            i <= aliases.len(),
        decreases aliases.len() - i,
    {
        if bytes_eq(aliases[i].as_slice(), name) {
            return true;
        }
        i += 1;
    }
    match default_instance {
        Some(instance) => match instance_range(unit) {
            Some((NameKind::Template, _)) => match replace_instance_bytes(unit, instance, false) {
                Ok(s) => bytes_eq(s.as_slice(), name),
                Err(_) => false,
            },
            _ => false,
        },
        None => false,
    }
}

/// `skip_root()`: where in `path` the part below the root directory
/// starts, at its `/`. `None` when the path is not below the root.
// port: src/shared/install.c skip_root tested=install_differential
pub fn skip_root(root: Option<&[u8]>, path: &[u8]) -> (r: Option<usize>)
    ensures
        root is None ==> r == Some(0usize),
        root is Some ==> (r matches Some(i) ==> i < path.len() && path[i as int] == b'/'),
{
    match root {
        None => Some(0),
        Some(root) => match startswith_at(path, root) {
            None => None,
            Some(e) => {
                if e < path.len() && path[e] == b'/' {
                    Some(e)
                } else if e == 0 || path[e - 1] != b'/' {
                    None
                } else {
                    Some(e - 1)
                }
            },
        },
    }
}

pub open spec fn ends_with_spec(s: Seq<u8>, suffix: Seq<u8>) -> bool {
    s.len() >= suffix.len() && s.subrange(s.len() - suffix.len(), s.len() as int) == suffix
}

pub open spec fn wants() -> Seq<u8> {
    seq![b'.', b'w', b'a', b'n', b't', b's']
}

pub open spec fn requires_() -> Seq<u8> {
    seq![b'.', b'r', b'e', b'q', b'u', b'i', b'r', b'e', b's']
}

pub open spec fn upholds() -> Seq<u8> {
    seq![b'.', b'u', b'p', b'h', b'o', b'l', b'd', b's']
}

fn ends_with(s: &[u8], suffix: &[u8]) -> (r: bool)
    ensures
        r == ends_with_spec(s@, suffix@),
{
    if s.len() < suffix.len() {
        return false;
    }
    bytes_eq(slice_subrange(s, s.len() - suffix.len(), s.len()), suffix)
}

/// `dependency_dir_suffix()`: where the suffix of a dependency directory
/// starts in its name.
// port: src/shared/install.c dependency_dir_suffix tested=install_differential
pub fn dependency_dir_suffix(dir: &[u8]) -> (r: Option<usize>)
    ensures
        r is Some <==> ends_with_spec(dir@, wants()) || ends_with_spec(dir@, requires_()) || ends_with_spec(
            dir@,
            upholds(),
        ),
        r matches Some(i) ==> i <= dir.len() && (dir.len() - i == 6 || dir.len() - i == 9 || dir.len() - i == 8),
{
    let w: [u8; 6] = [b'.', b'w', b'a', b'n', b't', b's'];
    let q: [u8; 9] = [b'.', b'r', b'e', b'q', b'u', b'i', b'r', b'e', b's'];
    let u: [u8; 8] = [b'.', b'u', b'p', b'h', b'o', b'l', b'd', b's'];
    assert(w@ == wants());
    assert(q@ == requires_());
    assert(u@ == upholds());
    if ends_with(dir, &w) {
        Some(dir.len() - 6)
    } else if ends_with(dir, &q) {
        Some(dir.len() - 9)
    } else if ends_with(dir, &u) {
        Some(dir.len() - 8)
    } else {
        None
    }
}

} // verus!

impl UnitFileState {
    /// `unit_file_state_to_string()`
    // port: src/shared/install.c unit_file_state_to_string tested=install_differential
    pub fn as_str(self) -> &'static str {
        match self {
            UnitFileState::Enabled => "enabled",
            UnitFileState::EnabledRuntime => "enabled-runtime",
            UnitFileState::Linked => "linked",
            UnitFileState::LinkedRuntime => "linked-runtime",
            UnitFileState::Alias => "alias",
            UnitFileState::Masked => "masked",
            UnitFileState::MaskedRuntime => "masked-runtime",
            UnitFileState::Static => "static",
            UnitFileState::Disabled => "disabled",
            UnitFileState::Indirect => "indirect",
            UnitFileState::Generated => "generated",
            UnitFileState::Transient => "transient",
            UnitFileState::Bad => "bad",
        }
    }
}

impl Default for ScopeFindings {
    fn default() -> Self {
        ScopeFindings::new()
    }
}
