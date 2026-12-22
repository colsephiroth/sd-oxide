// SPDX-License-Identifier: LGPL-2.1-or-later
//! Path predicates of systemd v263's `src/basic/path-util.c`, which the build
//! takes from here with `-Dsd-oxide=true`.
//!
//! Each entry point is a thin `shim!`: it reads its arguments, calls the
//! verified port in [`sd_unit_file::path`] (or [`sd_unit_file::command`]), and
//! returns the `bool`. No pointer logic lives here.
//!
//! What stays C is listed in `docs/swapping.md`: the functions that return or
//! write an interior pointer into their input (`path_startswith_full()`,
//! `path_find_first_component()`, and the `static` `skip_slash_or_dot*()`),
//! the in-place strv `path_strv_make_absolute_cwd()`, `path_compare_filename()`
//! (its port gives only equality, not the full ordering), the `static inline`
//! wrappers of `path-util.h`, and the functions not ported yet.

use crate::cmem::{OptStr, Str};
use crate::shim;
use sd_unit_file::{command, path};

shim! {
    /// `bool filename_is_valid(const char *p)` — NULL or empty is `false`
    /// (upstream does not assert `p`).
    fn filename_is_valid<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(command::filename_is_valid)
    }
}

shim! {
    /// `bool hidden_or_backup_file(const char *filename)` — `filename` is
    /// asserted.
    fn hidden_or_backup_file<'a>(filename: Str<'a>) -> bool {
        path::hidden_or_backup_file(filename)
    }
}

shim! {
    /// `bool is_device_path(const char *path)` — `path` is asserted.
    fn is_device_path<'a>(path: Str<'a>) -> bool {
        path::is_device_path(path)
    }
}

shim! {
    /// `bool path_implies_directory(const char *path)` — NULL is `false`
    /// (upstream returns `false` for NULL before looking).
    fn path_implies_directory<'a>(path: OptStr<'a>) -> bool {
        path.is_some_and(command::implies_directory)
    }
}

shim! {
    /// `bool path_is_normalized(const char *p)` — NULL or empty is `false`.
    fn path_is_normalized<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(path::is_normalized)
    }
}

shim! {
    /// `bool path_is_valid_full(const char *p, bool accept_dot_dot)` — NULL or
    /// empty is `false`.
    fn path_is_valid_full<'a>(p: OptStr<'a>, accept_dot_dot: bool) -> bool {
        p.is_some_and(|p| path::is_valid_full(p, accept_dot_dot))
    }
}
