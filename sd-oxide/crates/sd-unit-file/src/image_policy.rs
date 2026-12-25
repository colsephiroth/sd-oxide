// SPDX-License-Identifier: LGPL-2.1-or-later
//! The image-policy DSL of `src/shared/image-policy.c`, as far as
//! `systemctl show` of `RootImagePolicy=`, `MountImagePolicy=` and
//! `ExtensionImagePolicy=` needs it: parse a policy string
//! (`image_policy_from_string`) and render it back
//! (`image_policy_to_string`, with `simplify = true`, the way
//! `property_get_image_policy()` does). Using an image is out of scope, so
//! only the string round-trip is ported.
//!
//! This is not in the Verus scope; it is plain Rust.

use crate::words::{extract_first_word, ExtractFlags, WHITESPACE};

/// `EINVAL`.
const EINVAL: i32 = 22;
/// `ENOTUNIQ`.
const ENOTUNIQ: i32 = 76;

// `PartitionDesignator`, in the order of the C enum (`src/shared/gpt.h`).
pub const PARTITION_ROOT: usize = 0;
pub const PARTITION_USR: usize = 1;
const PARTITION_HOME: usize = 2;
const PARTITION_SRV: usize = 3;
// 4 esp, 5 xbootldr, 6 swap: carry no named constant, as nothing here
// refers to them (the designator table is indexed positionally).
const PARTITION_ROOT_VERITY: usize = 7;
const PARTITION_USR_VERITY: usize = 8;
const PARTITION_ROOT_VERITY_SIG: usize = 9;
const PARTITION_USR_VERITY_SIG: usize = 10;
const PARTITION_TMP: usize = 11;
const PARTITION_VAR: usize = 12;
/// `_PARTITION_DESIGNATOR_MAX`.
pub const PARTITION_DESIGNATOR_MAX: usize = 13;

/// `partition_designator_table` (`src/shared/gpt.c`), in designator order.
const DESIGNATOR_NAMES: [&[u8]; PARTITION_DESIGNATOR_MAX] = [
    b"root",
    b"usr",
    b"home",
    b"srv",
    b"esp",
    b"xbootldr",
    b"swap",
    b"root-verity",
    b"usr-verity",
    b"root-verity-sig",
    b"usr-verity-sig",
    b"tmp",
    b"var",
];

/// `partition_designator_to_string()`.
// port: src/shared/gpt.c partition_designator_to_string tested=settings_differential
pub fn designator_to_string(d: usize) -> &'static [u8] {
    DESIGNATOR_NAMES.get(d).copied().unwrap_or(b"")
}

// `PartitionPolicyFlags` (`src/shared/image-policy.h`).
const VERITY: u32 = 1 << 0;
const SIGNED: u32 = 1 << 1;
const ENCRYPTED: u32 = 1 << 2;
const ENCRYPTEDWITHINTEGRITY: u32 = 1 << 3;
const UNPROTECTED: u32 = 1 << 4;
const UNUSED: u32 = 1 << 5;
const ABSENT: u32 = 1 << 6;
const OPEN: u32 = VERITY | SIGNED | ENCRYPTED | ENCRYPTEDWITHINTEGRITY | UNPROTECTED | UNUSED | ABSENT;
const IGNORE: u32 = UNUSED | ABSENT;
const USE_MASK: u32 = OPEN;

const READ_ONLY_OFF: u32 = 1 << 7;
const READ_ONLY_ON: u32 = 1 << 8;
const READ_ONLY_MASK: u32 = READ_ONLY_OFF | READ_ONLY_ON;
const GROWFS_OFF: u32 = 1 << 9;
const GROWFS_ON: u32 = 1 << 10;
const GROWFS_MASK: u32 = GROWFS_OFF | GROWFS_ON;
const PFLAGS_MASK: u32 = READ_ONLY_MASK | GROWFS_MASK;

const BTRFS: u32 = 1 << 11;
const EROFS: u32 = 1 << 12;
const EXT4: u32 = 1 << 13;
const F2FS: u32 = 1 << 14;
const SQUASHFS: u32 = 1 << 15;
const VFAT: u32 = 1 << 16;
const XFS: u32 = 1 << 17;

/// One parsed image policy: the default flags and the per-designator
/// policies, sorted by designator with no duplicate
/// (`ImagePolicy` in `src/shared/image-policy.h`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImagePolicy {
    pub default_flags: u32,
    /// `(designator, flags)`, sorted by designator.
    pub policies: Vec<(usize, u32)>,
}

/// `image_policy_default()`: a `None` (unset) policy means `OPEN`.
fn default_flags(policy: Option<&ImagePolicy>) -> u32 {
    policy.map_or(OPEN, |p| p.default_flags)
}

/// `partition_verity_hash_of()` returns a value `>= 0` only for root/usr.
fn has_verity_concept(d: usize) -> bool {
    matches!(d, PARTITION_ROOT | PARTITION_USR)
}

/// `partition_verity_hash_to_data()` is `>= 0` for the two verity-hash
/// designators.
fn is_verity_hash(d: usize) -> bool {
    matches!(d, PARTITION_ROOT_VERITY | PARTITION_USR_VERITY)
}

/// `partition_verity_sig_to_data()` is `>= 0` for the two verity-sig
/// designators.
fn is_verity_sig(d: usize) -> bool {
    matches!(d, PARTITION_ROOT_VERITY_SIG | PARTITION_USR_VERITY_SIG)
}

/// `partition_verity_hash_to_data()`/`partition_verity_sig_to_data()`:
/// the data designator of a verity hash or signature designator.
fn verity_to_data(d: usize) -> Option<usize> {
    match d {
        PARTITION_ROOT_VERITY | PARTITION_ROOT_VERITY_SIG => Some(PARTITION_ROOT),
        PARTITION_USR_VERITY | PARTITION_USR_VERITY_SIG => Some(PARTITION_USR),
        _ => None,
    }
}

/// `partition_policy_flags_extend()`.
// port: src/shared/image-policy.c partition_policy_flags_extend tested=settings_differential
fn flags_extend(mut flags: u32) -> u32 {
    if flags & USE_MASK == 0 {
        flags |= OPEN;
    }
    if flags & READ_ONLY_MASK == 0 {
        flags |= READ_ONLY_ON | READ_ONLY_OFF;
    }
    if flags & GROWFS_MASK == 0 {
        flags |= GROWFS_ON | GROWFS_OFF;
    }
    flags
}

/// `partition_policy_normalized_flags()`.
// port: src/shared/image-policy.c partition_policy_normalized_flags tested=settings_differential
fn normalized_flags(flags: u32, designator: usize) -> u32 {
    let mut flags = flags_extend(flags);
    if is_verity_hash(designator) || is_verity_sig(designator) {
        flags &= !(VERITY | SIGNED | ENCRYPTED | ENCRYPTEDWITHINTEGRITY);
    }
    if !has_verity_concept(designator) {
        flags &= !(VERITY | SIGNED);
    }
    if flags & USE_MASK == ABSENT {
        flags &= !(READ_ONLY_MASK | GROWFS_MASK);
    }
    flags
}

/// `partition_policy_flags_extended_equal()`.
// port: src/shared/image-policy.c partition_policy_flags_extended_equal tested=settings_differential
fn extended_equal(a: u32, b: u32) -> bool {
    flags_extend(a) == flags_extend(b)
}

/// `image_policy_get()`: the flags that apply to `designator`, or `None`
/// (the C `_PARTITION_POLICY_FLAGS_INVALID`). The verity/signature
/// synthesis mirrors the C exactly.
// port: src/shared/image-policy.c image_policy_get tested=settings_differential
fn policy_get(policy: Option<&ImagePolicy>, designator: usize) -> Option<u32> {
    let Some(policy) = policy else {
        return Some(normalized_flags(OPEN, designator));
    };

    if let Some((_, flags)) = policy.policies.iter().find(|(d, _)| *d == designator) {
        return Some(normalized_flags(*flags, designator));
    }

    // A verity-hash designator with no explicit policy: synthesize from the
    // data partition's protection setting.
    if is_verity_hash(designator) {
        let data = verity_to_data(designator)?;
        let data_flags = policy_get(Some(policy), data)?;
        if data_flags & (SIGNED | VERITY) == 0 {
            return None;
        }
        return Some(normalized_flags(
            UNPROTECTED | (data_flags & (UNUSED | ABSENT)) | (data_flags & PFLAGS_MASK),
            designator,
        ));
    }

    // A verity-sig designator, slightly stricter rules.
    if is_verity_sig(designator) {
        let data = verity_to_data(designator)?;
        let data_flags = policy_get(Some(policy), data)?;
        if data_flags & SIGNED == 0 {
            return None;
        }
        return Some(normalized_flags(
            UNPROTECTED
                | (data_flags & (UNUSED | ABSENT))
                | (if data_flags & VERITY != 0 { ABSENT } else { 0 })
                | (data_flags & PFLAGS_MASK),
            designator,
        ));
    }

    None
}

/// `image_policy_get_exhaustively()`.
// port: src/shared/image-policy.c image_policy_get_exhaustively tested=settings_differential
fn policy_get_exhaustively(policy: Option<&ImagePolicy>, designator: usize) -> u32 {
    policy_get(policy, designator).unwrap_or_else(|| normalized_flags(default_flags(policy), designator))
}

/// `image_policy_flags_all_match()`.
// port: src/shared/image-policy.c image_policy_flags_all_match tested=settings_differential
fn flags_all_match(policy: Option<&ImagePolicy>, expected: u32) -> bool {
    if !extended_equal(default_flags(policy), expected) {
        return false;
    }
    for d in 0..PARTITION_DESIGNATOR_MAX {
        let f = policy_get_exhaustively(policy, d);
        let w = normalized_flags(expected, d);
        if f != w {
            return false;
        }
    }
    true
}

/// `image_policy_equiv_ignore()`.
// port: src/shared/image-policy.c image_policy_equiv_ignore tested=settings_differential
fn equiv_ignore(policy: Option<&ImagePolicy>) -> bool {
    flags_all_match(policy, IGNORE)
}

/// `image_policy_equiv_allow()`.
// port: src/shared/image-policy.c image_policy_equiv_allow tested=settings_differential
fn equiv_allow(policy: Option<&ImagePolicy>) -> bool {
    flags_all_match(policy, OPEN)
}

/// `image_policy_equiv_deny()`.
// port: src/shared/image-policy.c image_policy_equiv_deny tested=settings_differential
fn equiv_deny(policy: Option<&ImagePolicy>) -> bool {
    flags_all_match(policy, ABSENT)
}

/// `policy_flag_from_fstype()`.
// port: src/shared/image-policy.c policy_flag_from_fstype tested=settings_differential
fn flag_from_fstype(s: &[u8]) -> Option<u32> {
    Some(match s {
        b"btrfs" => BTRFS,
        b"erofs" => EROFS,
        b"ext4" => EXT4,
        b"f2fs" => F2FS,
        b"squashfs" => SQUASHFS,
        b"vfat" => VFAT,
        b"xfs" => XFS,
        _ => return None,
    })
}

/// `policy_flag_from_string_one()`.
// port: src/shared/image-policy.c policy_flag_from_string_one tested=settings_differential
fn flag_from_string_one(s: &[u8]) -> Option<u32> {
    Some(match s {
        b"verity" => VERITY,
        b"signed" => SIGNED,
        b"encrypted" => ENCRYPTED,
        b"encryptedwithintegrity" => ENCRYPTEDWITHINTEGRITY,
        b"unprotected" => UNPROTECTED,
        b"unused" => UNUSED,
        b"absent" => ABSENT,
        b"open" => OPEN,
        b"ignore" => IGNORE,
        b"read-only-on" => READ_ONLY_ON,
        b"read-only-off" => READ_ONLY_OFF,
        b"growfs-on" => GROWFS_ON,
        b"growfs-off" => GROWFS_OFF,
        _ => return flag_from_fstype(s),
    })
}

/// `empty_or_dash()`.
fn empty_or_dash(s: &[u8]) -> bool {
    s.is_empty() || s == b"-"
}

/// `strstrip()`: whitespace trimmed from both ends.
fn strstrip(s: &[u8]) -> &[u8] {
    let start = s.iter().position(|c| !WHITESPACE.contains(c)).unwrap_or(s.len());
    let end = s.iter().rposition(|c| !WHITESPACE.contains(c)).map_or(start, |i| i + 1);
    s.get(start..end).unwrap_or_default()
}

/// `partition_policy_flags_from_string()`: `Ok(flags)`, or `Err(errno)`.
/// With `graceful`, an unknown flag is skipped; the only errors then come
/// from `extract_first_word`.
// port: src/shared/image-policy.c partition_policy_flags_from_string tested=settings_differential
fn flags_from_string(s: &[u8], graceful: bool) -> Result<u32, i32> {
    if empty_or_dash(s) {
        return Ok(0);
    }
    let mut flags = 0u32;
    let mut p = Some(s);
    loop {
        let word = match extract_first_word(&mut p, Some(b"+"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
            Ok(Some(w)) => w,
            Ok(None) => break,
            Err(_) => return Err(EINVAL),
        };
        match flag_from_string_one(strstrip(&word)) {
            Some(ff) => flags |= ff,
            None => {
                if graceful {
                    continue;
                }
                // -EBADRQC, a recognizable error; only reached with
                // graceful == false, which the config parser never uses.
                return Err(EINVAL);
            }
        }
    }
    Ok(flags)
}

/// `partition_name_expand()`: the canonical designator name a shorthand or
/// a `…2` secondary name expands to, or `None` when there is nothing to
/// expand.
// port: src/shared/gpt.c partition_name_expand tested=settings_differential
fn name_expand(s: &[u8]) -> Option<Vec<u8>> {
    const PARTITION_NAME_MAX: usize = 64;
    if s.len() >= PARTITION_NAME_MAX {
        return None;
    }
    let mut stem = s.to_vec();
    let secondary = stem.last() == Some(&b'2');
    if secondary {
        stem.pop();
    }
    let mut suffix: &[u8] = b"";
    let mut shorthand = false;
    for (short, full) in [(&b"-vty"[..], &b"-verity"[..]), (&b"-vsig"[..], &b"-verity-sig"[..])] {
        if stem.ends_with(short) {
            shorthand = true;
            stem.truncate(stem.len() - short.len());
            suffix = full;
            break;
        } else if stem.ends_with(full) {
            stem.truncate(stem.len() - full.len());
            suffix = full;
            break;
        }
    }
    if !secondary && !shorthand {
        return None;
    }
    if secondary && stem != b"root" && stem != b"usr" {
        return None;
    }
    let mut out = stem;
    if secondary {
        out.extend_from_slice(b"-secondary");
    }
    out.extend_from_slice(suffix);
    if out.len() >= PARTITION_NAME_MAX {
        return None;
    }
    Some(out)
}

/// `partition_designator_from_string()`.
// port: src/shared/gpt.c partition_designator_from_string tested=settings_differential
pub fn designator_from_string(s: &[u8]) -> Option<usize> {
    if let Some(i) = DESIGNATOR_NAMES.iter().position(|n| *n == s) {
        return Some(i);
    }
    let expanded = name_expand(s)?;
    DESIGNATOR_NAMES.iter().position(|n| *n == expanded.as_slice())
}

/// `image_policy_from_string()` with `graceful = true`, as the config
/// parser uses it. `Ok(policy)`, or `Err(errno)` for a recognizable error
/// (`ENOTUNIQ` for a duplicate rule, `EINVAL` for a malformed expression).
// port: src/shared/image-policy.c image_policy_from_string tested=settings_differential
pub fn from_string(s: &[u8]) -> Result<ImagePolicy, i32> {
    // Symbolic policies: "-"/""/"*"/"~".
    if empty_or_dash(s) {
        return Ok(ImagePolicy { default_flags: IGNORE, policies: Vec::new() });
    }
    if s == b"*" {
        return Ok(ImagePolicy { default_flags: OPEN, policies: Vec::new() });
    }
    if s == b"~" {
        return Ok(ImagePolicy { default_flags: ABSENT, policies: Vec::new() });
    }

    let mut default_flags = IGNORE;
    let mut policies: Vec<(usize, u32)> = Vec::new();
    let mut seen = [false; PARTITION_DESIGNATOR_MAX];
    let mut default_specified = false;

    let mut q = Some(s);
    loop {
        let entry = match extract_first_word(&mut q, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
            Ok(Some(e)) => e,
            Ok(None) => break,
            Err(_) => return Err(EINVAL),
        };
        // Split the entry at the first '='.
        let mut f = Some(entry.as_slice());
        let d = match extract_first_word(&mut f, Some(b"="), ExtractFlags::DONT_COALESCE_SEPARATORS) {
            Ok(Some(w)) => w,
            // r == 0: nothing before '='.
            Ok(None) => return Err(EINVAL),
            Err(_) => return Err(EINVAL),
        };
        // No separator at all: `f` stays None.
        let Some(fs_raw) = f else {
            return Err(EINVAL);
        };

        let ds = strstrip(&d);
        let designator = if ds.is_empty() {
            if default_specified {
                return Err(ENOTUNIQ);
            }
            default_specified = true;
            None
        } else {
            match designator_from_string(ds) {
                // graceful: an unknown designator is skipped.
                None => continue,
                Some(des) => {
                    if seen.get(des).copied().unwrap_or(false) {
                        return Err(ENOTUNIQ);
                    }
                    if let Some(slot) = seen.get_mut(des) {
                        *slot = true;
                    }
                    Some(des)
                }
            }
        };

        let fs = strstrip(fs_raw);
        let flags = flags_from_string(fs, true)?;

        match designator {
            None => default_flags = flags,
            Some(des) => policies.push((des, flags)),
        }
    }

    policies.sort_by_key(|(d, _)| *d);
    Ok(ImagePolicy { default_flags, policies })
}

/// `partition_policy_flags_to_string()` with the given `simplify`.
// port: src/shared/image-policy.c partition_policy_flags_to_string tested=settings_differential
fn flags_to_string(flags: u32, simplify: bool) -> Vec<u8> {
    let mut parts: Vec<&[u8]> = Vec::new();

    if simplify && flags & USE_MASK == OPEN {
        parts.push(b"open");
    } else if simplify && flags & USE_MASK == IGNORE {
        parts.push(b"ignore");
    } else {
        if flags & VERITY != 0 {
            parts.push(b"verity");
        }
        if flags & SIGNED != 0 {
            parts.push(b"signed");
        }
        if flags & ENCRYPTED != 0 {
            parts.push(b"encrypted");
        }
        if flags & ENCRYPTEDWITHINTEGRITY != 0 {
            parts.push(b"encryptedwithintegrity");
        }
        if flags & UNPROTECTED != 0 {
            parts.push(b"unprotected");
        }
        if flags & UNUSED != 0 {
            parts.push(b"unused");
        }
        if flags & ABSENT != 0 {
            parts.push(b"absent");
        }
    }

    if !simplify || ((flags & READ_ONLY_ON != 0) != (flags & READ_ONLY_OFF != 0)) {
        if flags & READ_ONLY_ON != 0 {
            parts.push(b"read-only-on");
        }
        if flags & READ_ONLY_OFF != 0 {
            parts.push(b"read-only-off");
        }
    }

    if !simplify || ((flags & GROWFS_ON != 0) != (flags & GROWFS_OFF != 0)) {
        if flags & GROWFS_OFF != 0 {
            parts.push(b"growfs-off");
        }
        if flags & GROWFS_ON != 0 {
            parts.push(b"growfs-on");
        }
    }

    if flags & BTRFS != 0 {
        parts.push(b"btrfs");
    }
    if flags & EROFS != 0 {
        parts.push(b"erofs");
    }
    if flags & EXT4 != 0 {
        parts.push(b"ext4");
    }
    if flags & F2FS != 0 {
        parts.push(b"f2fs");
    }
    if flags & SQUASHFS != 0 {
        parts.push(b"squashfs");
    }
    if flags & VFAT != 0 {
        parts.push(b"vfat");
    }
    if flags & XFS != 0 {
        parts.push(b"xfs");
    }

    if parts.is_empty() {
        return b"-".to_vec();
    }
    parts.join(&b'+')
}

/// `image_policy_to_string()` with `simplify = true`, the way
/// `property_get_image_policy()` renders a policy for `systemctl show`.
// port: src/shared/image-policy.c image_policy_to_string tested=settings_differential
pub fn to_string(policy: Option<&ImagePolicy>) -> Vec<u8> {
    // Symbolic shortcuts.
    if equiv_allow(policy) {
        return b"*".to_vec();
    }
    if equiv_ignore(policy) {
        return b"-".to_vec();
    }
    if equiv_deny(policy) {
        return b"~".to_vec();
    }

    let mut s: Vec<u8> = Vec::new();
    if let Some(policy) = policy {
        for (designator, flags) in &policy.policies {
            // Skip entries that match the (normalized) default anyway.
            let df = normalized_flags(default_flags(Some(policy)), *designator);
            if df == *flags {
                continue;
            }
            let f = flags_to_string(*flags, true);
            if !s.is_empty() {
                s.push(b':');
            }
            s.extend_from_slice(designator_to_string(*designator));
            s.push(b'=');
            s.extend_from_slice(&f);
        }
    }

    if !extended_equal(default_flags(policy), IGNORE) {
        let df = flags_to_string(default_flags(policy), true);
        if !s.is_empty() {
            s.push(b':');
        }
        s.push(b'=');
        s.extend_from_slice(&df);
    }

    if s.is_empty() {
        return b"-".to_vec();
    }
    s
}

/// The default `*ImagePolicy=` string for a service, i.e.
/// `image_policy_to_string(&image_policy_service, simplify = true)`. This
/// is what `systemctl show` prints when the setting is unset.
pub fn service_default_string() -> Vec<u8> {
    to_string(Some(&image_policy_service()))
}

/// `image_policy_service` (`src/shared/image-policy.c`).
fn image_policy_service() -> ImagePolicy {
    let data = ENCRYPTED | ENCRYPTEDWITHINTEGRITY | UNPROTECTED | ABSENT;
    let rootusr = VERITY | SIGNED | data;
    ImagePolicy {
        default_flags: IGNORE,
        policies: vec![
            (PARTITION_ROOT, rootusr),
            (PARTITION_USR, rootusr),
            (PARTITION_HOME, data),
            (PARTITION_SRV, data),
            (PARTITION_TMP, data),
            (PARTITION_VAR, data),
        ],
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    fn roundtrip(s: &str) -> String {
        let p = from_string(s.as_bytes()).unwrap();
        String::from_utf8(to_string(Some(&p))).unwrap()
    }

    #[test]
    fn symbolic() {
        assert_eq!(roundtrip("-"), "-");
        assert_eq!(roundtrip("*"), "*");
        assert_eq!(roundtrip("~"), "~");
    }

    #[test]
    fn simple_entries() {
        assert_eq!(roundtrip("root=verity+signed:usr=verity"), "root=verity+signed:usr=verity");
        assert_eq!(roundtrip("swap=encrypted"), "swap=encrypted");
        assert_eq!(roundtrip("root=open"), "root=open");
        assert_eq!(roundtrip("root=ignore"), "-");
        assert_eq!(roundtrip("rootx=verity"), "-");
        assert_eq!(roundtrip("root=bogusflag+verity"), "root=verity");
        assert_eq!(
            roundtrip("root=verity+signed+encrypted+encryptedwithintegrity+unprotected+unused+absent"),
            "root=open"
        );
        assert_eq!(roundtrip("=verity"), "=verity");
        assert_eq!(roundtrip("home=encrypted:=unused+absent"), "home=encrypted");
        assert_eq!(roundtrip("root=read-only-on+growfs-off+verity"), "root=verity+read-only-on+growfs-off");
        assert_eq!(roundtrip("usr-verity=verity"), "usr-verity=verity");
    }

    #[test]
    fn errors() {
        assert_eq!(from_string(b"root=verity:root=signed"), Err(ENOTUNIQ));
        assert_eq!(from_string(b"root"), Err(EINVAL));
    }

    #[test]
    fn service_default() {
        assert_eq!(
            String::from_utf8(service_default_string()).unwrap(),
            "root=verity+signed+encrypted+encryptedwithintegrity+unprotected+absent:\
             usr=verity+signed+encrypted+encryptedwithintegrity+unprotected+absent:\
             home=encrypted+encryptedwithintegrity+unprotected+absent:\
             srv=encrypted+encryptedwithintegrity+unprotected+absent:\
             tmp=encrypted+encryptedwithintegrity+unprotected+absent:\
             var=encrypted+encryptedwithintegrity+unprotected+absent"
        );
    }
}
