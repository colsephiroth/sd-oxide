// SPDX-License-Identifier: LGPL-2.1-or-later
//! The string functions of systemd v263's `src/basic/cgroup-util.c`, which the
//! build takes from here with `-Dsd-oxide=true`.
//!
//! Each entry point is a thin `shim!`: it reads its arguments, calls the
//! verified port in [`sd_unit_file::cgroup`], and returns the code and the
//! out-parameters through `cmem`. No pointer logic lives here.
//!
//! What stays C is listed in `docs/swapping.md`: `cg_unescape()` (returns an
//! interior pointer into its input), the macro-generated `*_to_string()` /
//! `*_from_string()` lookups, the `static` helpers (`skip_*`,
//! `valid_slice_name`), the functions whose port lives in the `libsystemd`
//! crate (the `cg_pid_*` / `cg_pidref_*` family, `cg_get_root_path()`,
//! `cg_*_get_machine_name()`), and the `partial` / not-started functions.

use crate::cmem::{out_put_null, ret_opt_str, ret_str, ret_two_opt_str, ret_val, OptOut, OptStr, Out, OutV, Str};
use crate::shim;
use core::ffi::{c_int, c_uint};
use sd_unit_file::cgroup;

/// `RuntimeScope` of `src/basic/runtime-scope.h`: SYSTEM is 0, USER is 1.
const RUNTIME_SCOPE_SYSTEM: c_int = 0;
const RUNTIME_SCOPE_USER: c_int = 1;

shim! {
    /// `int cg_escape(const char *p, char **ret)` — `ret` asserted.
    fn cg_escape<'a>(p: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, cgroup::escape(p), &mut ret)
    }
}

shim! {
    /// `int cg_get_path(const char *path, const char *suffix, char **ret)` —
    /// `ret` asserted; `path` and `suffix` may be NULL (empty).
    fn cg_get_path<'a>(path: OptStr<'a>, suffix: OptStr<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, Ok(cgroup::get_path(path.unwrap_or_default(), suffix.unwrap_or_default())), &mut ret)
    }
}

shim! {
    /// `int cg_mask_from_string(const char *s, CGroupMask *ret)` — both
    /// asserted; `CGroupMask` is an `unsigned` bitmask.
    fn cg_mask_from_string<'a>(s: Str<'a>, ret: OutV<'a, c_uint>) -> c_int {
        let mut ret = ret;
        ret_val(0, cgroup::mask_from_string(s), &mut ret)
    }
}

shim! {
    /// `int cg_mask_to_string(CGroupMask mask, char **ret)` — `ret` asserted;
    /// an empty mask writes NULL.
    fn cg_mask_to_string<'a>(mask: c_uint, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        match cgroup::mask_to_string(mask) {
            Some(v) => ret_str(0, Ok(v), &mut ret),
            None => {
                out_put_null(&mut ret);
                0
            }
        }
    }
}

shim! {
    /// `bool cg_needs_escape(const char *p)` — NULL or empty needs escaping.
    fn cg_needs_escape<'a>(p: OptStr<'a>) -> bool {
        cgroup::needs_escape(p.unwrap_or_default())
    }
}

shim! {
    /// `int cg_path_decode_unit(const char *cgroup, char **ret_unit)` —
    /// `cgroup` asserted, `ret_unit` may be NULL.
    fn cg_path_decode_unit<'a>(cg: Str<'a>, ret_unit: OptOut<'a>) -> c_int {
        ret_opt_str(0, cgroup::path_decode_unit(cg), ret_unit)
    }
}

shim! {
    /// `int cg_path_get_owner_uid(const char *path, uid_t *ret_uid)` — `path`
    /// asserted; `ret_uid` is written through unconditionally.
    fn cg_path_get_owner_uid<'a>(path: Str<'a>, ret_uid: OutV<'a, c_uint>) -> c_int {
        let mut ret_uid = ret_uid;
        ret_val(0, cgroup::path_get_owner_uid(path), &mut ret_uid)
    }
}

shim! {
    /// `int cg_path_get_session(const char *path, char **ret_session)` —
    /// `path` asserted, `ret_session` may be NULL.
    fn cg_path_get_session<'a>(path: Str<'a>, ret_session: OptOut<'a>) -> c_int {
        ret_opt_str(0, cgroup::path_get_session(path), ret_session)
    }
}

shim! {
    /// `int cg_path_get_slice(const char *p, char **ret_slice)` — `p`
    /// asserted, `ret_slice` may be NULL.
    fn cg_path_get_slice<'a>(p: Str<'a>, ret_slice: OptOut<'a>) -> c_int {
        ret_opt_str(0, cgroup::path_get_slice(p), ret_slice)
    }
}

shim! {
    /// `int cg_path_get_unit_full(const char *path, char **ret_unit, char **ret_subgroup)`
    /// — `path` asserted; both out-parameters may be NULL.
    fn cg_path_get_unit_full<'a>(path: Str<'a>, ret_unit: OptOut<'a>, ret_subgroup: OptOut<'a>) -> c_int {
        ret_two_opt_str(0, cgroup::path_get_unit_full(path).map(|u| (Some(u.unit), u.subgroup)), ret_unit, ret_subgroup)
    }
}

shim! {
    /// `int cg_path_get_unit_path(const char *path, char **ret_path)` — both
    /// asserted.
    fn cg_path_get_unit_path<'a>(path: Str<'a>, ret_path: Out<'a>) -> c_int {
        let mut ret_path = ret_path;
        ret_str(0, cgroup::path_get_unit_path(path), &mut ret_path)
    }
}

shim! {
    /// `int cg_path_get_user_slice(const char *p, char **ret_slice)` — `p`
    /// asserted, `ret_slice` may be NULL.
    fn cg_path_get_user_slice<'a>(p: Str<'a>, ret_slice: OptOut<'a>) -> c_int {
        ret_opt_str(0, cgroup::path_get_user_slice(p), ret_slice)
    }
}

shim! {
    /// `int cg_path_get_user_unit_full(const char *path, char **ret_unit, char **ret_subgroup)`
    /// — `path` asserted; both out-parameters may be NULL.
    fn cg_path_get_user_unit_full<'a>(path: Str<'a>, ret_unit: OptOut<'a>, ret_subgroup: OptOut<'a>) -> c_int {
        ret_two_opt_str(0, cgroup::path_get_user_unit_full(path).map(|u| (Some(u.unit), u.subgroup)), ret_unit, ret_subgroup)
    }
}

shim! {
    /// `int cg_path_get_user_unit_path(const char *path, char **ret_path)` —
    /// both asserted.
    fn cg_path_get_user_unit_path<'a>(path: Str<'a>, ret_path: Out<'a>) -> c_int {
        let mut ret_path = ret_path;
        ret_str(0, cgroup::path_get_user_unit_path(path), &mut ret_path)
    }
}

shim! {
    /// `RuntimeScope cg_path_runtime_scope(const char *path)` — `path`
    /// asserted; USER for a user scope, otherwise SYSTEM.
    fn cg_path_runtime_scope<'a>(path: Str<'a>) -> c_int {
        if cgroup::path_is_user_scope(path) {
            RUNTIME_SCOPE_USER
        } else {
            RUNTIME_SCOPE_SYSTEM
        }
    }
}

shim! {
    /// `int cg_slice_to_path(const char *unit, char **ret)` — both asserted.
    fn cg_slice_to_path<'a>(unit: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, cgroup::slice_to_path(unit), &mut ret)
    }
}

shim! {
    /// `int cg_split_spec(const char *spec, char **ret_controller, char **ret_path)`
    /// — `spec` asserted; both out-parameters may be NULL.
    fn cg_split_spec<'a>(spec: Str<'a>, ret_controller: OptOut<'a>, ret_path: OptOut<'a>) -> c_int {
        ret_two_opt_str(0, cgroup::split_spec(spec).map(|s| (s.controller, s.path)), ret_controller, ret_path)
    }
}
