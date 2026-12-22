// SPDX-License-Identifier: LGPL-2.1-or-later
//! The reader of the message-catalog database, the file that
//! `journalctl --update-catalog` compiles, read by
//! `sd_journal_get_catalog_for_message_id()`
//! (`src/libsystemd/sd-journal/catalog.c`, `catalog_file_open()`,
//! `catalog_file_lookup()`/`find_id()` and `catalog_get()`).
//!
//! The database is a header, then `n_items` fixed-size items sorted by
//! `(id, language)`, then a block of NUL-terminated strings. A lookup
//! binary-searches the items for the wanted id in the caller's language,
//! then its base language, then the untranslated entry, and returns the
//! string the item points into. Every offset in the file is treated as
//! hostile: each read is bounded against the mapping before a byte of it
//! is touched, exactly as upstream does since the `f->offset` fix.
//!
//! This module parses bytes only; opening the file and resolving the
//! locale are in `sd_journal_send`'s sibling IO code. Pure, no `unsafe`.
#![allow(clippy::indexing_slicing)]

/// `-EINVAL`.
pub const EINVAL: i32 = 22;
/// `-EBADMSG`.
pub const EBADMSG: i32 = 74;
/// `-ENOENT`.
pub const ENOENT: i32 = 2;

/// `CATALOG_SIGNATURE`, the first eight bytes of the database.
pub const SIGNATURE: [u8; 8] = *b"RHHHKSLP";

/// The size of `CatalogHeader`: signature[8], compatible_flags (le32),
/// incompatible_flags (le32), header_size, n_items, catalog_item_size
/// (le64 each).
pub const HEADER_SIZE: usize = 8 + 4 + 4 + 8 + 8 + 8;

/// The size of `CatalogItem`: id[16], language[32], offset (le64).
pub const ITEM_SIZE: usize = 16 + 32 + 8;

/// The width of an item's language field, one byte of which is the
/// terminator.
pub const LANGUAGE_MAX: usize = 32;

fn le32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn le64(b: &[u8], at: usize) -> u64 {
    let mut v = [0u8; 8];
    v.copy_from_slice(&b[at..at + 8]);
    u64::from_le_bytes(v)
}

/// The header fields a lookup needs, checked against the file's length.
/// Mirrors `catalog_file_open()`'s validation.
pub struct Catalog<'a> {
    bytes: &'a [u8],
    header_size: usize,
    n_items: usize,
    item_size: usize,
    strings_offset: usize,
}

impl<'a> Catalog<'a> {
    /// Validate the header of `bytes` and bound the item array and the
    /// string store against the file's length. `-EINVAL` if it is shorter
    /// than a header, `-EBADMSG` if a field is out of range, as upstream.
    // port: src/libsystemd/sd-journal/catalog.c catalog_file_open partial
    pub fn open(bytes: &'a [u8]) -> Result<Catalog<'a>, i32> {
        if bytes.len() < HEADER_SIZE {
            return Err(EINVAL);
        }
        if bytes[0..8] != SIGNATURE {
            return Err(EBADMSG);
        }
        let incompatible_flags = le32(bytes, 12);
        let header_size = le64(bytes, 16);
        let n_items = le64(bytes, 24);
        let item_size = le64(bytes, 32);

        // header_size >= sizeof(CatalogHeader), item_size >= sizeof(CatalogItem),
        // incompatible_flags == 0, n_items > 0, and the items fit in the file.
        if header_size < HEADER_SIZE as u64
            || item_size < ITEM_SIZE as u64
            || incompatible_flags != 0
            || n_items == 0
        {
            return Err(EBADMSG);
        }
        // total = header_size + n_items * item_size, no overflow, <= len.
        let Some(items_bytes) = n_items.checked_mul(item_size) else {
            return Err(EBADMSG);
        };
        let Some(total) = header_size.checked_add(items_bytes) else {
            return Err(EBADMSG);
        };
        if total > bytes.len() as u64 {
            return Err(EBADMSG);
        }
        // Every field now fits in usize because total <= bytes.len().
        Ok(Catalog {
            bytes,
            header_size: header_size as usize,
            n_items: n_items as usize,
            item_size: item_size as usize,
            strings_offset: total as usize,
        })
    }

    /// The `i`-th item's id (16 bytes) and language bytes (up to the first
    /// NUL in its 32-byte field). `i` must be `< n_items`.
    fn item(&self, i: usize) -> (&'a [u8], &'a [u8], u64) {
        let at = self.header_size + i * self.item_size;
        let id = &self.bytes[at..at + 16];
        let lang_field = &self.bytes[at + 16..at + 16 + LANGUAGE_MAX];
        let lang_len = lang_field.iter().position(|&c| c == 0).unwrap_or(LANGUAGE_MAX);
        let lang = &lang_field[..lang_len];
        let offset = le64(self.bytes, at + 16 + LANGUAGE_MAX);
        (id, lang, offset)
    }

    /// Compare item `i` against the key `(id, language)`: the sixteen id
    /// bytes unsigned, then the language as C `strcmp` would (a NUL sorts
    /// before any byte). Matches `catalog_compare_func()`.
    // port: src/libsystemd/sd-journal/catalog.c catalog_compare_func tested=catalog_differential
    fn compare(&self, i: usize, id: &[u8; 16], language: &[u8]) -> core::cmp::Ordering {
        let (iid, ilang, _) = self.item(i);
        match iid.cmp(id.as_slice()) {
            core::cmp::Ordering::Equal => ilang.cmp(language),
            other => other,
        }
    }

    /// Binary-search the items for `(id, language)`; the offset of the
    /// matching item's string, or `None`. The array is sorted by this same
    /// order, so a binary search finds it.
    fn find(&self, id: &[u8; 16], language: &[u8]) -> Option<u64> {
        let mut lo = 0usize;
        let mut hi = self.n_items;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.compare(mid, id, language) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => {
                    let (_, _, offset) = self.item(mid);
                    return Some(offset);
                }
            }
        }
        None
    }

    /// The string an item points into: `strings_offset + offset`, bounded
    /// against the file, up to its terminating NUL. `None` if the offset is
    /// out of range or the string is not terminated inside the file — the
    /// hostile-offset guard of `find_id()`.
    fn string_at(&self, offset: u64) -> Option<&'a [u8]> {
        let off = (self.strings_offset as u64).checked_add(offset)?;
        if off >= self.bytes.len() as u64 {
            return None;
        }
        let off = off as usize;
        let rest = &self.bytes[off..];
        let end = rest.iter().position(|&c| c == 0)?;
        Some(&rest[..end])
    }

    /// Look `id` up in `language`, then its base language (the part before
    /// `_`), then untranslated (empty language), as `find_id()` does once
    /// the locale is resolved. `language` is the already-trimmed
    /// `LC_MESSAGES` value (empty for `C`/`POSIX`/unset), at most
    /// `LANGUAGE_MAX - 1` bytes; a longer one is ignored, as upstream logs
    /// and skips it.
    // port: src/libsystemd/sd-journal/catalog.c find_id tested=catalog_differential
    // port: src/libsystemd/sd-journal/catalog.c catalog_file_lookup tested=catalog_differential
    pub fn lookup(&self, id: &[u8; 16], language: &[u8]) -> Result<&'a [u8], i32> {
        let mut offset = None;
        if !language.is_empty() && language.len() < LANGUAGE_MAX {
            offset = self.find(id, language);
            if offset.is_none() {
                if let Some(bar) = language.iter().position(|&c| c == b'_') {
                    offset = self.find(id, &language[..bar]);
                }
            }
        }
        if offset.is_none() {
            offset = self.find(id, b"");
        }
        match offset.and_then(|o| self.string_at(o)) {
            Some(s) => Ok(s),
            None => Err(ENOENT),
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    /// Build a database from `(id, language, text)` entries, sorted as the
    /// compiler sorts them, so the reader can be exercised.
    fn build(entries: &[([u8; 16], &[u8], &[u8])]) -> Vec<u8> {
        let mut es: Vec<([u8; 16], Vec<u8>, Vec<u8>)> =
            entries.iter().map(|(i, l, t)| (*i, l.to_vec(), t.to_vec())).collect();
        es.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let n = es.len() as u64;
        let mut strings: Vec<u8> = Vec::new();
        let mut offsets: Vec<u64> = Vec::new();
        for (_, _, t) in &es {
            offsets.push(strings.len() as u64);
            strings.extend_from_slice(t);
            strings.push(0);
        }
        let mut out = Vec::new();
        out.extend_from_slice(&SIGNATURE);
        out.extend_from_slice(&0u32.to_le_bytes()); // compatible_flags
        out.extend_from_slice(&0u32.to_le_bytes()); // incompatible_flags
        out.extend_from_slice(&(HEADER_SIZE as u64).to_le_bytes());
        out.extend_from_slice(&n.to_le_bytes());
        out.extend_from_slice(&(ITEM_SIZE as u64).to_le_bytes());
        for (i, (id, lang, _)) in es.iter().enumerate() {
            out.extend_from_slice(id);
            let mut lf = [0u8; LANGUAGE_MAX];
            lf[..lang.len()].copy_from_slice(lang);
            out.extend_from_slice(&lf);
            out.extend_from_slice(&offsets[i].to_le_bytes());
        }
        out.extend_from_slice(&strings);
        out
    }

    #[test]
    fn finds_by_id_and_language() {
        let a = [0x11u8; 16];
        let b = [0x22u8; 16];
        let db = build(&[
            (a, b"", b"a untranslated"),
            (a, b"de", b"a german"),
            (b, b"", b"b untranslated"),
        ]);
        let c = Catalog::open(&db).unwrap();
        assert_eq!(c.lookup(&a, b"de").unwrap(), b"a german");
        assert_eq!(c.lookup(&a, b"fr").unwrap(), b"a untranslated"); // falls back
        assert_eq!(c.lookup(&a, b"").unwrap(), b"a untranslated");
        assert_eq!(c.lookup(&b, b"de").unwrap(), b"b untranslated");
    }

    #[test]
    fn base_language_fallback() {
        let a = [0x11u8; 16];
        let db = build(&[(a, b"", b"u"), (a, b"pt", b"portuguese")]);
        let c = Catalog::open(&db).unwrap();
        // pt_BR has no entry, but pt does.
        assert_eq!(c.lookup(&a, b"pt_BR").unwrap(), b"portuguese");
    }

    #[test]
    fn missing_id_is_enoent() {
        let a = [0x11u8; 16];
        let db = build(&[(a, b"", b"u")]);
        let c = Catalog::open(&db).unwrap();
        assert_eq!(c.lookup(&[0x99; 16], b""), Err(ENOENT));
    }

    #[test]
    fn a_short_file_is_einval_and_a_bad_header_is_ebadmsg() {
        assert_eq!(Catalog::open(&[0u8; 8]).err(), Some(EINVAL));
        let a = [0x11u8; 16];
        let mut db = build(&[(a, b"", b"u")]);
        db[0] = b'X'; // break the signature
        assert_eq!(Catalog::open(&db).err(), Some(EBADMSG));
    }

    #[test]
    fn a_string_offset_past_the_file_is_refused() {
        let a = [0x11u8; 16];
        let mut db = build(&[(a, b"", b"u")]);
        // The single item's offset field is the last 8 bytes of the item.
        let off_at = HEADER_SIZE + ITEM_SIZE - 8;
        db[off_at..off_at + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        let c = Catalog::open(&db).unwrap();
        assert_eq!(c.lookup(&a, b""), Err(ENOENT));
    }
}
