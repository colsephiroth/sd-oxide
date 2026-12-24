// SPDX-License-Identifier: LGPL-2.1-or-later
//! Number and mode parsing of systemd v263's `src/basic/parse-util.c`, which
//! the build takes from here with `-Dsd-oxide=true`.
//!
//! Each entry point is a thin `shim!`: it reads its arguments, calls the
//! verified port in [`sd_unit_file::parse`] (or [`sd_unit_file::cpu_set`] for
//! `parse_range()`), and returns the code and the out-parameter through
//! `cmem`. No pointer logic lives here.
//!
//! What stays C is listed in `docs/swapping.md`: the `static` helper
//! `mangle_base()`, the functions not ported yet, and `parse_pid()` /
//! `parse_ifindex()` (ported only in the `libsystemd` crate, which this one
//! does not depend on).

use crate::cmem::{neg, ret_opt_val, ret_val, val_put, OptOutV, OptStr, OutV, Str, EINVAL};
use crate::shim;
use core::ffi::{c_int, c_uint};
use sd_unit_file::cpu_set;
use sd_unit_file::parse::{self, AtoFlags};

/// The flag bits upstream packs into `safe_atou_full()`'s `base` argument
/// (`SAFE_ATO_REFUSE_*` in `parse-util.h`); `base & ~ALL_FLAGS` is the real
/// base.
const REFUSE_PLUS_MINUS: c_uint = 1 << 30;
const REFUSE_LEADING_ZERO: c_uint = 1 << 29;
const REFUSE_LEADING_WHITESPACE: c_uint = 1 << 28;
const ALL_FLAGS: c_uint = REFUSE_PLUS_MINUS | REFUSE_LEADING_ZERO | REFUSE_LEADING_WHITESPACE;

/// The flags upstream reads from the packed `base`.
fn ato_flags(base: c_uint) -> AtoFlags {
    AtoFlags {
        refuse_plus_minus: base & REFUSE_PLUS_MINUS != 0,
        refuse_leading_zero: base & REFUSE_LEADING_ZERO != 0,
        refuse_leading_whitespace: base & REFUSE_LEADING_WHITESPACE != 0,
    }
}

shim! {
    /// `int parse_boolean(const char *v)` — NULL or unrecognized is `-EINVAL`
    /// (upstream does not assert `v`).
    fn parse_boolean<'a>(v: OptStr<'a>) -> c_int {
        match v.and_then(parse::parse_boolean) {
            Some(true) => 1,
            Some(false) => 0,
            None => neg(EINVAL),
        }
    }
}

shim! {
    /// `int parse_size(const char *t, uint64_t base, uint64_t *size)` — base
    /// is 1000 (SI) or 1024 (IEC), asserted upstream.
    fn parse_size<'a>(t: Str<'a>, base: u64, size: OutV<'a, u64>) -> c_int {
        let mut size = size;
        ret_val(0, parse::parse_size(t, base == 1024), &mut size)
    }
}

shim! {
    /// `int safe_atou_full(const char *s, unsigned base, unsigned *ret_u)`
    fn safe_atou_full<'a>(s: Str<'a>, base: c_uint, ret_u: OptOutV<'a, c_uint>) -> c_int {
        let flags = ato_flags(base);
        let b = u64::from(base & !ALL_FLAGS);
        ret_opt_val(0, parse::safe_atou(s, b, &flags, u64::from(u32::MAX)).map(|v| v as c_uint), ret_u)
    }
}

shim! {
    /// `int safe_atollu_full(const char *s, unsigned base, unsigned long long *ret_llu)`
    fn safe_atollu_full<'a>(s: Str<'a>, base: c_uint, ret_llu: OptOutV<'a, u64>) -> c_int {
        let flags = ato_flags(base);
        let b = u64::from(base & !ALL_FLAGS);
        ret_opt_val(0, parse::safe_atou(s, b, &flags, u64::MAX), ret_llu)
    }
}

shim! {
    /// `int safe_atoi(const char *s, int *ret_i)`
    fn safe_atoi<'a>(s: Str<'a>, ret_i: OptOutV<'a, c_int>) -> c_int {
        ret_opt_val(0, parse::safe_atoi(s, i64::from(i32::MIN), i64::from(i32::MAX)).map(|v| v as c_int), ret_i)
    }
}

shim! {
    /// `int parse_mode(const char *s, mode_t *ret)` — `mode_t` is `unsigned`.
    fn parse_mode<'a>(s: Str<'a>, ret: OptOutV<'a, c_uint>) -> c_int {
        ret_opt_val(0, parse::parse_mode(s), ret)
    }
}

shim! {
    /// `int parse_range(const char *t, unsigned *lower, unsigned *upper)` —
    /// `lower` and `upper` are asserted; `t` may be NULL (then there is no
    /// word and the result is `-EINVAL`, as for the empty string).
    fn parse_range<'a>(t: OptStr<'a>, lower: OutV<'a, c_uint>, upper: OutV<'a, c_uint>) -> c_int {
        let mut lower = lower;
        let mut upper = upper;
        match cpu_set::parse_range(t.unwrap_or_default()) {
            Ok((lo, hi)) => {
                val_put(&mut lower, lo);
                val_put(&mut upper, hi);
                0
            }
            Err(e) => neg(e),
        }
    }
}
