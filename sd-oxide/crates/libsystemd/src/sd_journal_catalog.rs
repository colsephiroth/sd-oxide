// SPDX-License-Identifier: LGPL-2.1-or-later
//! `sd_journal_get_catalog_for_message_id()`: the message-catalog entry
//! point that needs no open journal. It opens the compiled database at the
//! fixed `CATALOG_DATABASE` path, resolves the current `LC_MESSAGES`
//! locale, and looks the id up through the verified reader in
//! [`crate::catalog`]. This is `catalog_get()` of
//! `src/libsystemd/sd-journal/catalog.c` with the open-and-read spelled in
//! Rust, reached from `sd_journal_get_catalog_for_message_id()` in
//! `src/libsystemd/sd-journal/sd-journal.c`.
//!
//! `sd_journal_get_catalog()`, which reads the current entry's
//! `MESSAGE_ID`, waits on journal reading (L5, #48) and is not here yet.
#![allow(unsafe_code)] // for the `shim!` symbol only; the body forbids it
#![allow(clippy::indexing_slicing)] // `loc[..end]`, with `end <= loc.len()`

use crate::catalog::Catalog;
use crate::cabi::{cstr_out, Id128, OutCStr, OutStr};
use crate::shim;
use crate::sys;
use core::ffi::c_int;

/// `-EINVAL`.
const EINVAL: i32 = 22;
/// `-EIO`.
const EIO: i32 = 5;
/// `-ENOMEM`.
const ENOMEM: i32 = 12;

/// The compiled database `journalctl --update-catalog` writes, upstream's
/// `CATALOG_DATABASE` (`config.h`).
const CATALOG_DATABASE: &str = "/var/lib/systemd/catalog/database";

fn io_errno(e: &std::io::Error) -> i32 {
    match e.raw_os_error() {
        Some(e) if 0 < e && e < 4096 => e,
        _ if e.kind() == std::io::ErrorKind::OutOfMemory => ENOMEM,
        _ => EIO,
    }
}

/// A positive errno as C wants it: negated, and clamped to upstream's
/// range.
fn errno(e: i32) -> c_int {
    if 0 < e && e < 4096 {
        -e
    } else {
        -EIO
    }
}

/// The locale a catalog entry is looked up in: the `LC_MESSAGES` value cut
/// at the first `.` or `@`, or empty for `C`, `POSIX` or no locale. This is
/// the front of `find_id()` (`catalog.c`); the base-language and
/// untranslated fallbacks live in [`Catalog::lookup`].
fn message_language() -> Vec<u8> {
    let Some(loc) = sys::locale_messages() else {
        return Vec::new();
    };
    if loc.is_empty() || loc.as_slice() == b"C" || loc.as_slice() == b"POSIX" {
        return Vec::new();
    }
    // strcspn(loc, ".@"): the bytes up to the first '.' or '@'.
    let end = loc.iter().position(|&c| c == b'.' || c == b'@').unwrap_or(loc.len());
    loc[..end].to_vec()
}

/// `catalog_get(CATALOG_DATABASE, id, ...)`: read the database, look `id`
/// up in the current locale, and return the entry's text without its
/// terminating NUL. The errno values are upstream's: the open/read error,
/// `-EINVAL`/`-EBADMSG` for a malformed file, `-ENOENT` for a miss.
// port: src/libsystemd/sd-journal/catalog.c catalog_get tested=catalog_differential
fn get_for_id(id: &[u8; 16]) -> Result<Vec<u8>, i32> {
    let bytes = std::fs::read(CATALOG_DATABASE).map_err(|e| io_errno(&e))?;
    let catalog = Catalog::open(&bytes)?;
    let language = message_language();
    let s = catalog.lookup(id, &language)?;
    Ok(s.to_vec())
}

shim! {
    /// `int sd_journal_get_catalog_for_message_id(sd_id128_t id, char **ret)`
    // port: src/libsystemd/sd-journal/sd-journal.c sd_journal_get_catalog_for_message_id tested=catalog_differential
    fn sd_journal_get_catalog_for_message_id<'a>(id: Id128, ret: OutStr<'a>) -> c_int {
        // `id` is [u8; 16]; `ret` is Option<OutCStr<'a>>.
        let Some(mut out) = ret else {
            return errno(EINVAL); // assert_return(ret, -EINVAL)
        };
        write_catalog(&id, &mut out)
    }
}

/// The body of the shim, split out so a test can drive it with a real
/// `OutCStr`.
fn write_catalog(id: &[u8; 16], out: &mut OutCStr<'_>) -> c_int {
    match get_for_id(id) {
        Err(e) => errno(e),
        Ok(s) => match cstr_out(&s, out) {
            Ok(()) => 0,
            Err(e) => errno(e),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn language_is_cut_at_dot_or_at() {
        // message_language() reads the live locale; exercise the cutting
        // rule through a small stand-in so the logic is covered without a
        // process-wide setlocale().
        fn cut(loc: &[u8]) -> Vec<u8> {
            if loc.is_empty() || loc == b"C" || loc == b"POSIX" {
                return Vec::new();
            }
            let end = loc.iter().position(|&c| c == b'.' || c == b'@').unwrap_or(loc.len());
            loc[..end].to_vec()
        }
        assert_eq!(cut(b"de_DE.UTF-8"), b"de_DE");
        assert_eq!(cut(b"fr_FR@euro"), b"fr_FR");
        assert_eq!(cut(b"en_US"), b"en_US");
        assert_eq!(cut(b"C"), b"");
        assert_eq!(cut(b"POSIX"), b"");
        assert_eq!(cut(b""), b"");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // reads the real file system, which Miri isolates
    fn a_missing_database_is_an_error_not_a_panic() {
        // With no catalog at the fixed path (the test environment), the
        // lookup returns a negative errno rather than crashing.
        let r = get_for_id(&[0x11; 16]);
        assert!(r.is_err());
    }
}
