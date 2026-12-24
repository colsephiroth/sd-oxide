// SPDX-License-Identifier: LGPL-2.1-or-later
//! The permyriad parsing of systemd v263's `src/basic/percent-util.c`, which
//! the build takes from here with `-Dsd-oxide=true`. The value is the return
//! code itself (0 to 10000, or a negative errno).
//!
//! The `static` helpers (`parse_parts_*`) have no external symbol and stay C,
//! as do `parse_percent*` / `parse_permille*` (not ported yet); see
//! `docs/swapping.md`.

use crate::cmem::{neg, Str};
use crate::shim;
use core::ffi::c_int;
use sd_unit_file::percent;

shim! {
    /// `int parse_permyriad_unbounded(const char *p)`
    fn parse_permyriad_unbounded<'a>(p: Str<'a>) -> c_int {
        match percent::parse_permyriad_unbounded(p) {
            Ok(v) => v as c_int,
            Err(e) => neg(e),
        }
    }
}

shim! {
    /// `int parse_permyriad(const char *p)`
    fn parse_permyriad<'a>(p: Str<'a>) -> c_int {
        match percent::parse_permyriad(p) {
            Ok(v) => v as c_int,
            Err(e) => neg(e),
        }
    }
}
