// SPDX-License-Identifier: LGPL-2.1-or-later
//! Comparing version strings, ported from systemd v263's
//! `strverscmp_improved()` in `src/fundamental/string-util.c`, with the
//! `version_is_valid()` check and the `comparison_operator()` sign that
//! `systemd-analyze compare-versions` prints around it.
//!
//! A string is cut into segments of digits or of letters, each of which may
//! follow one of `~` (a pre-release: older than anything), `-` (a release),
//! `^` (a patched release) and `.` (a point release); every other character
//! only separates. The header of the C function has the whole order.
//!
//! Verus proves that nothing here panics and that the comparison ends, for
//! any two strings, and that the result is -1, 0 or 1. The order itself is
//! not specified in Verus; it is tested with the table of upstream's
//! `src/test/test-string-util.c` and against v263 through
//! `ConditionVersion=` (`tests/condition_differential.rs` in
//! `sd-unit-file`).
//!
//! A string ends at its first NUL byte, as a C string does.
//!
//! To check: `tools/verus.sh`.
// Verus proves the indexing in bounds and wants its own shapes of loops.
#![allow(clippy::indexing_slicing, clippy::assign_op_pattern, clippy::manual_range_contains, clippy::len_zero)]

use vstd::prelude::*;

verus! {

/// `s[i]` of a C string: NUL at the end and after it.
fn at(s: &[u8], i: usize) -> (c: u8)
    ensures
        c == (if i < s.len() { s[i as int] } else { 0u8 }),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

fn is_digit(c: u8) -> (r: bool)
    ensures
        r ==> c != 0,
{
    c >= 48 && c <= 57
}

fn is_alpha(c: u8) -> (r: bool)
    ensures
        r ==> c != 0,
{
    (c >= 65 && c <= 90) || (c >= 97 && c <= 122)
}

/// `is_valid_version_char()`
fn is_valid_version_char(c: u8) -> bool {
    is_digit(c) || is_alpha(c) || c == 126 || c == 45 || c == 94 || c == 46
}

/// `CMP()` of two booleans.
fn cmp_bool(a: bool, b: bool) -> (r: i32)
    ensures
        -1 <= r <= 1,
        r == 0 <==> a == b,
{
    if a == b {
        0
    } else if b {
        -1
    } else {
        1
    }
}

/// Whether `char` is signed in C on this machine. It is not on Arm,
/// PowerPC, RISC-V and s390x.
pub const CHAR_IS_SIGNED: bool = cfg!(not(any(
    target_arch = "arm",
    target_arch = "aarch64",
    target_arch = "powerpc",
    target_arch = "powerpc64",
    target_arch = "riscv32",
    target_arch = "riscv64",
    target_arch = "s390x"
)));

/// `CMP()` of two `char`s. Where `char` is signed, a byte above 0x7f is
/// less than the NUL at the end of a string: `~\xc3` is older than `~`
/// there and newer elsewhere (`docs/upstream-issues.md`, entry 43).
fn cmp_char(a: u8, b: u8) -> (r: i32)
    ensures
        -1 <= r <= 1,
        r == 0 <==> a == b,
{
    let (na, nb) = (CHAR_IS_SIGNED && a >= 0x80, CHAR_IS_SIGNED && b >= 0x80);
    if na != nb {
        if na {
            -1
        } else {
            1
        }
    } else {
        cmp_len(a as usize, b as usize)
    }
}

/// `CMP()` of two lengths.
fn cmp_len(a: usize, b: usize) -> (r: i32)
    ensures
        -1 <= r <= 1,
        r == 0 <==> a == b,
{
    if a < b {
        -1
    } else if a > b {
        1
    } else {
        0
    }
}

/// `CMP(strncmp(a + i, b + j, len), 0)` where neither string ends within
/// `len` bytes.
fn cmp_range(a: &[u8], i: usize, b: &[u8], j: usize, len: usize) -> (r: i32)
    requires
        i + len <= a.len(),
        j + len <= b.len(),
    ensures
        -1 <= r <= 1,
{
    let mut k: usize = 0;
    while k < len
        invariant
            k <= len,
            i + len <= a.len(),
            j + len <= b.len(),
        decreases len - k,
    {
        if a[i + k] < b[j + k] {
            return -1;
        }
        if a[i + k] > b[j + k] {
            return 1;
        }
        k = k + 1;
    }
    0
}

/// `strverscmp_improved()`: -1 if `a` is the older version, 1 if it is the
/// newer one, 0 if the two are the same version.
// port: src/fundamental/string-util.c strverscmp_improved tested=condition_differential
pub fn strverscmp_improved(a: &[u8], b: &[u8]) -> (r: i32)
    ensures
        -1 <= r <= 1,
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    loop
        invariant
            i <= a.len(),
            j <= b.len(),
        decreases a.len() - i,
    {
        let i0 = i;
        // Drop leading invalid characters.
        while at(a, i) != 0 && !is_valid_version_char(at(a, i))
            invariant
                i0 <= i <= a.len(),
            decreases a.len() - i,
        {
            i = i + 1;
        }
        while at(b, j) != 0 && !is_valid_version_char(at(b, j))
            invariant
                j <= b.len(),
            decreases b.len() - j,
        {
            j = j + 1;
        }
        // '~': a pre-release, older than the string without it.
        if at(a, i) == 126 || at(b, j) == 126 {
            let r = cmp_bool(at(a, i) != 126, at(b, j) != 126);
            if r != 0 {
                return r;
            }
            i = i + 1;
            j = j + 1;
        }
        // If a string ends here, the longer one is newer.
        if at(a, i) == 0 || at(b, j) == 0 {
            return cmp_char(at(a, i), at(b, j));
        }
        // '-' separates version and release.
        if at(a, i) == 45 || at(b, j) == 45 {
            let r = cmp_bool(at(a, i) != 45, at(b, j) != 45);
            if r != 0 {
                return r;
            }
            i = i + 1;
            j = j + 1;
        }
        // '^': a patched release.
        if at(a, i) == 94 || at(b, j) == 94 {
            let r = cmp_bool(at(a, i) != 94, at(b, j) != 94);
            if r != 0 {
                return r;
            }
            i = i + 1;
            j = j + 1;
        }
        // '.': a point release.
        if at(a, i) == 46 || at(b, j) == 46 {
            let r = cmp_bool(at(a, i) != 46, at(b, j) != 46);
            if r != 0 {
                return r;
            }
            i = i + 1;
            j = j + 1;
        }
        let mut ii = i;
        let mut jj = j;
        if is_digit(at(a, i)) || is_digit(at(b, j)) {
            // The leading numeric segments; one may be empty.
            while is_digit(at(a, ii))
                invariant
                    i <= ii <= a.len(),
                decreases a.len() - ii,
            {
                ii = ii + 1;
            }
            while is_digit(at(b, jj))
                invariant
                    j <= jj <= b.len(),
                decreases b.len() - jj,
            {
                jj = jj + 1;
            }
            let r = cmp_bool(i != ii, j != jj);
            if r != 0 {
                return r;
            }
            // Skip leading zeros, then the longer number is the larger.
            while i < ii && a[i] == 48
                invariant
                    i <= ii <= a.len(),
                decreases ii - i,
            {
                i = i + 1;
            }
            while j < jj && b[j] == 48
                invariant
                    j <= jj <= b.len(),
                decreases jj - j,
            {
                j = j + 1;
            }
            let r = cmp_len(ii - i, jj - j);
            if r != 0 {
                return r;
            }
            let r = cmp_range(a, i, b, j, ii - i);
            if r != 0 {
                return r;
            }
        } else {
            // The leading segments of letters.
            while is_alpha(at(a, ii))
                invariant
                    i <= ii <= a.len(),
                decreases a.len() - ii,
            {
                ii = ii + 1;
            }
            while is_alpha(at(b, jj))
                invariant
                    j <= jj <= b.len(),
                decreases b.len() - jj,
            {
                jj = jj + 1;
            }
            let la = ii - i;
            let lb = jj - j;
            let r = cmp_range(a, i, b, j, if la < lb { la } else { lb });
            if r != 0 {
                return r;
            }
            // The longer one is newer.
            let r = cmp_len(la, lb);
            if r != 0 {
                return r;
            }
        }
        // The segments are the same: on to the next ones. Every round
        // takes a prefix character or a segment off `a`; the test below
        // is never true and is what lets Verus see the loop end.
        if ii <= i0 {
            return 0;
        }
        i = ii;
        j = jj;
    }
}

/// `NAME_MAX`: the longest a filename part may be, without the trailing NUL.
pub const NAME_MAX: usize = 255;

/// Whether `c` may appear in a version string. The UAPI version charset,
/// `0-9 a-z A-Z . - ~ ^`, plus `_` and `+` as separators where allowed.
fn version_char_ok(c: u8, allow_underscore: bool, allow_plus: bool) -> bool {
    is_digit(c) || is_alpha(c) || c == 46 || c == 45 || c == 126 || c == 94
        || (allow_underscore && c == 95) || (allow_plus && c == 43)
}

/// `filename_part_is_valid()`: a C string with no `/` before its NUL and at
/// most `NAME_MAX` bytes up to it. `.`, `..` and the empty string pass.
// port: src/basic/path-util.c filename_part_is_valid tested=compare_versions_differential
fn filename_part_is_valid(p: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < p.len() && p[i] != 0
        invariant
            i <= p.len(),
        decreases p.len() - i,
    {
        if p[i] == 47 {
            // '/'
            return false;
        }
        i = i + 1;
    }
    i <= NAME_MAX
}

/// `version_is_valid()`: whether `s`, up to its first NUL, is superficially
/// a valid version string. `allow_empty` lets the empty string pass;
/// `allow_underscore` and `allow_plus` add `_` and `+` to the character set.
/// A null pointer is not representable here, so `allow_empty` only bears on
/// the empty string.
// port: src/basic/string-util.c version_is_valid tested=compare_versions_differential
pub fn version_is_valid(s: &[u8], allow_empty: bool, allow_underscore: bool, allow_plus: bool) -> bool {
    if !allow_empty && (s.len() == 0 || s[0] == 0) {
        return false;
    }
    if !filename_part_is_valid(s) {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len() && s[i] != 0
        invariant
            i <= s.len(),
        decreases s.len() - i,
    {
        if !version_char_ok(s[i], allow_underscore, allow_plus) {
            return false;
        }
        i = i + 1;
    }
    true
}

/// `comparison_operator()`: the sign of `result` printed as `<`, `>` or `==`.
// port: src/fundamental/string-util.h comparison_operator tested=compare_versions_differential
pub fn comparison_operator(result: i32) -> &'static [u8] {
    if result < 0 {
        b"<"
    } else if result > 0 {
        b">"
    } else {
        b"=="
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::strverscmp_improved;

    fn newer(older: &str, newer: &str) {
        assert_eq!(strverscmp_improved(older.as_bytes(), older.as_bytes()), 0, "{older:?}");
        assert_eq!(strverscmp_improved(older.as_bytes(), newer.as_bytes()), -1, "{older:?} {newer:?}");
        assert_eq!(strverscmp_improved(newer.as_bytes(), older.as_bytes()), 1, "{newer:?} {older:?}");
        assert_eq!(strverscmp_improved(newer.as_bytes(), newer.as_bytes()), 0, "{newer:?}");
    }

    /// `TEST(strverscmp_improved)` in upstream's
    /// `src/test/test-string-util.c`.
    #[test]
    fn upstream_table() {
        let versions: &[&str] = &[
            "~1", "", "ab", "abb", "abc", "0001", "002", "12", "122", "122.9", "123~rc1", "123", "123-a",
            "123-a.1", "123-a1", "123-a1.1", "123-3", "123-3.1", "123^patch1", "123^1", "123.a-1", "123.1-1",
            "123a-1", "124",
        ];
        for (i, a) in versions.iter().enumerate() {
            for b in versions.iter().skip(i + 1) {
                newer(a, b);
            }
        }
        for (a, b) in [
            ("123.45-67.88", "123.45-67.89"),
            ("123.45-67.89", "123.45-67.89a"),
            ("123.45-67.ab", "123.45-67.89"),
            ("123.45-67.9", "123.45-67.89"),
            ("123.45-67", "123.45-67.89"),
            ("123.45-66.89", "123.45-67.89"),
            ("123.45-9.99", "123.45-67.89"),
            ("123.42-99.99", "123.45-67.89"),
            ("123-99.99", "123.45-67.89"),
            ("123~rc1-99.99", "123.45-67.89"),
            ("123~rc1-99.99", "123-45.67.89"),
            ("123~rc1-99.99", "123~rc2-67.89"),
            ("123~rc1-99.99", "123^aa2-67.89"),
            ("123~rc1-99.99", "123aa2-67.89"),
            ("123-99.99", "123^aa2-67.89"),
            ("123-99.99", "123aa2-67.89"),
            ("123^45-67.89", "123.45-67.89"),
            ("123^aa1-99.99", "123^aa2-67.89"),
            ("123^aa2-67.89", "123aa2-67.89"),
            ("123.aa2-67.89", "123aa2-67.89"),
            ("123.aa2-67.89", "123.ab2-67.89"),
        ] {
            newer(a, b);
        }
        assert_eq!(strverscmp_improved(b"123_aa2-67.89", b"123aa+2-67.89"), 0);
    }

    /// `systemd-analyze compare-versions` of v263 on x86-64 says `~\xc3\xa9 < ~`.
    #[test]
    fn a_byte_above_0x7f_after_a_tilde() {
        let r = if super::CHAR_IS_SIGNED { -1 } else { 1 };
        assert_eq!(strverscmp_improved("~\u{e9}".as_bytes(), b"~"), r);
        assert_eq!(strverscmp_improved(b"~", "~\u{e9}".as_bytes()), -r);
        assert_eq!(strverscmp_improved("1\u{e9}".as_bytes(), b"1"), 0);
    }
}
