// SPDX-License-Identifier: LGPL-2.1-or-later
//! The names of D-Bus: `object_path_is_valid()`,
//! `interface_name_is_valid()`, `service_name_is_valid()` and
//! `member_name_is_valid()` of systemd v263's
//! `src/libsystemd/sd-bus/bus-internal.c`. An error name is checked as
//! an interface name (`error_name_is_valid` in `bus-internal.h`).
//!
//! A name is a slice of bytes without its NUL, as a C string gives it. A
//! NUL byte inside the slice is not a character of any name.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - each function returns exactly its specification, and the
//!   specifications are the rules of the D-Bus specification ("Valid
//!   Object Paths", "Valid Names") stated character by character, not the
//!   scan of upstream's code:
//!   - [`object_path_is_valid`]: starts with `/`, only `[A-Za-z0-9_/]`,
//!     no `//`, no `/` at the end unless the path is `/`;
//!   - [`interface_name_is_valid`]: only `[A-Za-z0-9_.]`, elements between
//!     the `.` not empty and not starting with a digit, at least one `.`,
//!     at most 255 bytes;
//!   - [`service_name_is_valid`]: the same with `-` allowed, and after a
//!     leading `:` (a unique name) elements may start with a digit; at
//!     most 255 bytes, the `:` included;
//!   - [`member_name_is_valid`]: 1 to 255 bytes of `[A-Za-z0-9_]`.
//!
//! Where v263 and the specification differ, the code and its
//! specification follow v263:
//!
//! - a member name may begin with a digit (`lemma_member_digit`); the
//!   specification says it "may not begin with a digit";
//! - an object path has at most 65536 bytes (`BUS_PATH_SIZE_MAX`,
//!   `lemma_path_length`); the specification says "The path may be of
//!   any length".
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::manual_is_ascii_check,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool
)]

use vstd::prelude::*;

verus! {

/// `SD_BUS_MAXIMUM_NAME_LENGTH`.
pub const MAX_NAME: usize = 255;

/// `BUS_PATH_SIZE_MAX`.
pub const MAX_PATH: usize = 64 * 1024;

pub open spec fn alpha_spec(c: u8) -> bool {
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
}

pub open spec fn digit_spec(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

/// `[A-Za-z0-9_]`.
pub open spec fn word_spec(c: u8) -> bool {
    alpha_spec(c) || digit_spec(c) || c == b'_'
}

fn is_alpha(c: u8) -> (r: bool)
    ensures
        r == alpha_spec(c),
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
}

fn is_digit(c: u8) -> (r: bool)
    ensures
        r == digit_spec(c),
{
    b'0' <= c && c <= b'9'
}

/// A valid object path.
pub open spec fn object_path_spec(s: Seq<u8>) -> bool {
    &&& s.len() >= 1
    &&& s[0] == b'/'
    &&& forall|j: int| 0 <= j < s.len() ==> word_spec(#[trigger] s[j]) || s[j] == b'/'
    &&& forall|j: int| 1 <= j < s.len() ==> !(#[trigger] s[j] == b'/' && s[j - 1] == b'/')
    &&& (s.len() == 1 || s[s.len() - 1] != b'/')
    &&& s.len() <= MAX_PATH
}

/// `object_path_is_valid()`.
// port: src/libsystemd/sd-bus/bus-internal.c object_path_is_valid
pub fn object_path_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r == object_path_spec(s@),
{
    if s.len() == 0 || s[0] != b'/' {
        return false;
    }
    if s.len() == 1 {
        return true;
    }
    let mut slash = true;
    let mut q: usize = 1;
    while q < s.len()
        invariant
            1 <= q <= s.len(),
            s[0] == b'/',
            forall|j: int| 0 <= j < q ==> word_spec(#[trigger] s[j]) || s[j] == b'/',
            forall|j: int| 1 <= j < q ==> !(#[trigger] s[j] == b'/' && s[j - 1] == b'/'),
            slash == (s[q - 1] == b'/'),
        decreases s.len() - q,
    {
        let c = s[q];
        if c == b'/' {
            if slash {
                return false;
            }
            slash = true;
        } else {
            if !(is_alpha(c) || is_digit(c) || c == b'_') {
                return false;
            }
            slash = false;
        }
        q += 1;
    }
    if slash {
        return false;
    }
    s.len() <= MAX_PATH
}

/// The elements of a name from index `b` on: characters of the class
/// (`minus`: `-` too), separated by single `.`, none empty, at least two,
/// and none starting with a digit unless `digit_start`.
pub open spec fn elements_spec(s: Seq<u8>, b: int, minus: bool, digit_start: bool) -> bool {
    &&& b < s.len()
    &&& forall|j: int|
        b <= j < s.len() ==> {
            &&& word_spec(#[trigger] s[j]) || s[j] == b'.' || (minus && s[j] == b'-')
            &&& s[j] == b'.' ==> j > b && s[j - 1] != b'.'
            &&& digit_spec(s[j]) ==> digit_start || (j > b && s[j - 1] != b'.')
        }
    &&& s[s.len() - 1] != b'.'
    &&& exists|j: int| b <= j < s.len() && #[trigger] s[j] == b'.'
    &&& s.len() <= MAX_NAME
}

/// The scan the two functions below share.
fn elements_valid(s: &[u8], b: usize, minus: bool, digit_start: bool) -> (r: bool)
    requires
        b <= s.len(),
    ensures
        r == elements_spec(s@, b as int, minus, digit_start),
{
    let mut dot = true;
    let mut found_dot = false;
    let ghost mut where_dot: int = 0;
    let mut q = b;
    while q < s.len()
        invariant
            b <= q <= s.len(),
            forall|j: int|
                b <= j < q ==> {
                    &&& word_spec(#[trigger] s[j]) || s[j] == b'.' || (minus && s[j] == b'-')
                    &&& s[j] == b'.' ==> j > b && s[j - 1] != b'.'
                    &&& digit_spec(s[j]) ==> digit_start || (j > b && s[j - 1] != b'.')
                },
            dot == (q == b || s[q - 1] == b'.'),
            found_dot ==> b <= where_dot < q && s[where_dot] == b'.',
            !found_dot ==> forall|j: int| b <= j < q ==> #[trigger] s[j] != b'.',
        decreases s.len() - q,
    {
        let c = s[q];
        if c == b'.' {
            if dot {
                return false;
            }
            found_dot = true;
            dot = true;
            proof {
                where_dot = q as int;
            }
        } else {
            let good = is_alpha(c) || ((!dot || digit_start) && is_digit(c)) || c == b'_' || (minus && c == b'-');
            if !good {
                return false;
            }
            dot = false;
        }
        q += 1;
    }
    if s.len() > MAX_NAME {
        return false;
    }
    if dot {
        return false;
    }
    if !found_dot {
        return false;
    }
    true
}

/// A valid interface name (and error name).
pub open spec fn interface_name_spec(s: Seq<u8>) -> bool {
    elements_spec(s, 0, false, false)
}

/// `interface_name_is_valid()`.
// port: src/libsystemd/sd-bus/bus-internal.c interface_name_is_valid
pub fn interface_name_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r == interface_name_spec(s@),
{
    elements_valid(s, 0, false, false)
}

/// A valid bus name: a unique name (`:` and elements that may start with
/// a digit) or a well-known name.
pub open spec fn service_name_spec(s: Seq<u8>) -> bool {
    if s.len() > 0 && s[0] == b':' {
        elements_spec(s, 1, true, true)
    } else {
        elements_spec(s, 0, true, false)
    }
}

/// `service_name_is_valid()`.
// port: src/libsystemd/sd-bus/bus-internal.c service_name_is_valid
pub fn service_name_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r == service_name_spec(s@),
{
    if s.len() > 0 && s[0] == b':' {
        elements_valid(s, 1, true, true)
    } else {
        elements_valid(s, 0, true, false)
    }
}

/// A valid member name, as v263 has it.
pub open spec fn member_name_spec(s: Seq<u8>) -> bool {
    &&& 1 <= s.len() <= MAX_NAME
    &&& forall|j: int| 0 <= j < s.len() ==> word_spec(#[trigger] s[j])
}

/// `member_name_is_valid()`.
// port: src/libsystemd/sd-bus/bus-internal.c member_name_is_valid
pub fn member_name_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r == member_name_spec(s@),
{
    if s.len() == 0 {
        return false;
    }
    let mut q: usize = 0;
    while q < s.len()
        invariant
            q <= s.len(),
            forall|j: int| 0 <= j < q ==> word_spec(#[trigger] s[j]),
        decreases s.len() - q,
    {
        let c = s[q];
        if !(is_alpha(c) || is_digit(c) || c == b'_') {
            return false;
        }
        q += 1;
    }
    s.len() <= MAX_NAME
}

/// v263 takes a member name that begins with a digit, which the D-Bus
/// specification forbids.
pub proof fn lemma_member_digit()
    ensures
        member_name_spec(seq![b'1', b'a']),
{
    let s = seq![b'1', b'a'];
    assert forall|j: int| 0 <= j < s.len() implies word_spec(#[trigger] s[j]) by {
        if j == 0 {
        } else {
            assert(j == 1);
        }
    }
}

/// v263 limits an object path to 65536 bytes.
pub proof fn lemma_path_length(s: Seq<u8>)
    ensures
        object_path_spec(s) ==> s.len() <= 65536,
{
}

/// No valid name or path has a NUL byte in it, and all are ASCII.
pub proof fn lemma_names_ascii(s: Seq<u8>, j: int)
    requires
        0 <= j < s.len(),
        object_path_spec(s) || interface_name_spec(s) || service_name_spec(s) || member_name_spec(s),
    ensures
        0 < s[j] < 128,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    // Upstream's src/libsystemd/sd-bus/test-bus-signature.c: the object
    // paths.
    #[test]
    fn upstream_object_paths() {
        for (s, want) in [
            ("/foo/bar", true),
            ("/foo", true),
            ("/", true),
            ("/foo5", true),
            ("/foo_5", true),
            ("", false),
            ("/foo/", false),
            ("//", false),
            ("//foo", false),
            ("/foo//bar", false),
            ("/foo/aaaäöä", false),
        ] {
            assert_eq!(object_path_is_valid(s.as_bytes()), want, "{s}");
        }
        let mut long = b"/".to_vec();
        long.resize(65536, b'a');
        assert!(object_path_is_valid(&long));
        long.push(b'a');
        assert!(!object_path_is_valid(&long));
    }

    #[test]
    fn names() {
        for (s, want) in [
            ("a.b", true),
            ("a", false),
            ("", false),
            (".a.b", false),
            ("a.b.", false),
            ("a..b", false),
            ("a.1b", false),
            ("a1.b2", true),
            ("1a.b", false),
            ("a-b.c", false),
            ("org.freedesktop.DBus", true),
            ("a.b\0", false),
        ] {
            assert_eq!(interface_name_is_valid(s.as_bytes()), want, "{s}");
        }
        for (s, want) in [
            ("a.b", true),
            ("a-b.c", true),
            (":1.42", true),
            (":1", false),
            (":", false),
            (":.1", false),
            ("1.42", false),
            (":a.b:c", false),
            ("a", false),
            ("", false),
        ] {
            assert_eq!(service_name_is_valid(s.as_bytes()), want, "{s}");
        }
        for (s, want) in [("Foo", true), ("foo_1", true), ("1foo", true), ("", false), ("a.b", false), ("a-b", false)] {
            assert_eq!(member_name_is_valid(s.as_bytes()), want, "{s}");
        }
        let long = [b"a.".as_slice(), &[b'b'; 253]].concat();
        assert!(interface_name_is_valid(&long) && service_name_is_valid(&long));
        let longer = [b"a.".as_slice(), &[b'b'; 254]].concat();
        assert!(!interface_name_is_valid(&longer) && !service_name_is_valid(&longer));
        assert!(member_name_is_valid(&[b'a'; 255]) && !member_name_is_valid(&[b'a'; 256]));
    }
}
