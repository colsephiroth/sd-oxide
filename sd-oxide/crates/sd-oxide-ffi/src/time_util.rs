// SPDX-License-Identifier: LGPL-2.1-or-later
//! Time-span and time-zone parsing of systemd v263's `src/basic/time-util.c`,
//! which the build takes from here with `-Dsd-oxide=true`.
//!
//! Each entry point is a thin `shim!` over the verified port in
//! [`sd_unit_file::parse`] or [`sd_unit_file::timestamp`].
//!
//! What stays C is listed in `docs/swapping.md`: the `static` helpers
//! (`parse_timestamp_impl()`, `extract_multiplier()`), the functions that log
//! (`verify_timezone()`, `save_timezone()`), the macro-generated
//! `weekday_to_string()`, and the functions whose ports take a clock/timezone
//! environment that the boundary does not yet provide (`format_timespan()`,
//! `format_timestamp_style()`, `parse_timestamp()`, `mktime_or_timegm_usec()`,
//! `localtime_or_gmtime_usec()`, `get_tzname()`).

use crate::cmem::{neg, ret_opt_val, ret_val, val_put, OptOutV, OutV, Str, EINVAL};
use crate::shim;
use core::ffi::{c_int, c_long};
use sd_unit_file::{parse, timestamp};

shim! {
    /// `int parse_time(const char *t, usec_t *ret, usec_t default_unit)` —
    /// `ret` may be NULL (`if (ret) *ret = ...` upstream).
    fn parse_time<'a>(t: Str<'a>, ret: OptOutV<'a, u64>, default_unit: u64) -> c_int {
        ret_opt_val(0, parse::parse_time(t, default_unit), ret)
    }
}

shim! {
    /// `int parse_sec(const char *t, usec_t *ret)`
    fn parse_sec<'a>(t: Str<'a>, ret: OptOutV<'a, u64>) -> c_int {
        ret_opt_val(0, parse::parse_sec(t), ret)
    }
}

shim! {
    /// `int parse_sec_def_infinity(const char *t, usec_t *ret)` — `ret` is
    /// asserted.
    fn parse_sec_def_infinity<'a>(t: Str<'a>, ret: OutV<'a, u64>) -> c_int {
        let mut ret = ret;
        ret_val(0, parse::parse_sec_def_infinity(t), &mut ret)
    }
}

shim! {
    /// `int parse_sec_fix_0(const char *t, usec_t *ret)` — `ret` is asserted.
    fn parse_sec_fix_0<'a>(t: Str<'a>, ret: OutV<'a, u64>) -> c_int {
        let mut ret = ret;
        ret_val(0, parse::parse_sec_fix_0(t), &mut ret)
    }
}

shim! {
    /// `int parse_gmtoff(const char *t, long *ret)` — `ret` may be NULL.
    fn parse_gmtoff<'a>(t: Str<'a>, ret: OptOutV<'a, c_long>) -> c_int {
        match timestamp::parse_gmtoff(t, 0) {
            Some(v) => {
                if let Some(mut o) = ret {
                    val_put(&mut o, v as c_long);
                }
                0
            }
            None => neg(EINVAL),
        }
    }
}
