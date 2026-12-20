// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit names, ported from systemd v263's `src/basic/unit-name.c`: escaping,
//! validation, templates and instances, names built from paths, mangling of
//! command line arguments, and slice names.
//!
//! Inputs that may hold any bytes (strings to escape or mangle, paths) are
//! byte strings, because `systemd-escape` accepts any bytes. A valid unit
//! name is always ASCII, so names are `&str` and results are `String`.

use crate::path;
use crate::siphash::siphash24_string;
use crate::unit_type::UnitType;
use std::fmt;
use std::ops::BitOr;
use std::str::FromStr;

/// Why a name could not be escaped or unescaped. Upstream returns `-EINVAL`
/// for all of these.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameError {
    /// A backslash is not followed by `x` and two hex digits, or the escape
    /// is `\x00`.
    BadEscape,
    /// The path is not normalized: it has a `..` component, an over-long
    /// component, or is a relative `.`.
    PathNotNormalized,
    /// Input to path unescaping is empty.
    Empty,
    /// The unescaped path would start or end with a slash.
    SlashAtEdge,
    /// Not a valid unit name of the kind asked for. Covers everything
    /// `unit_name_is_valid()` refuses: an unknown type, a character outside
    /// `[A-Za-z0-9:_.\\@-]`, a leading `@`, 256 bytes or more.
    InvalidName,
    /// Not a valid prefix: empty, or a character outside
    /// `[A-Za-z0-9:_.\\-]`.
    InvalidPrefix,
    /// Not a valid instance: empty, or a character outside
    /// `[A-Za-z0-9:_.\\@-]`.
    InvalidInstance,
    /// Not a dot followed by a unit type.
    InvalidSuffix,
    /// The name built from a path is too long (`-ENAMETOOLONG`), or a
    /// hashed name cannot be turned back into a path.
    NameTooLong,
    /// The name is short enough not to need hashing (`-EMSGSIZE`).
    HashNotNeeded,
    /// Mangling in strict mode found a type other than the one asked for.
    TypeMismatch,
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            NameError::BadEscape => "invalid \\x escape sequence",
            NameError::PathNotNormalized => "path is not normalized",
            NameError::Empty => "empty string",
            NameError::SlashAtEdge => "unescaped path starts or ends with a slash",
            NameError::InvalidName => "invalid unit name",
            NameError::InvalidPrefix => "invalid unit name prefix",
            NameError::InvalidInstance => "invalid unit name instance",
            NameError::InvalidSuffix => "invalid unit name suffix",
            NameError::NameTooLong => "unit name too long",
            NameError::HashNotNeeded => "unit name is short enough not to be hashed",
            NameError::TypeMismatch => "unit name has a different type than expected",
        })
    }
}

impl std::error::Error for NameError {}

/// `VALID_CHARS` minus `-` and `\`, which `do_escape()` always escapes.
fn passes_through(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b':' | b'_' | b'.')
}

fn push_escaped(c: u8, out: &mut String) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push_str("\\x");
    for nibble in [c >> 4, c & 15] {
        if let Some(&h) = HEX.get(usize::from(nibble)) {
            out.push(char::from(h));
        }
    }
}

/// `unit_name_escape()`: `/` becomes `-`, a leading `.` and everything
/// outside `[A-Za-z0-9:_.]` becomes `\xNN`.
pub fn escape(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len());
    for (i, &c) in input.iter().enumerate() {
        if c == b'/' {
            out.push('-');
        } else if passes_through(c) && !(i == 0 && c == b'.') {
            out.push(char::from(c));
        } else {
            push_escaped(c, &mut out);
        }
    }
    out
}

fn unhexchar(c: Option<&u8>) -> Option<u8> {
    match *c? {
        c @ b'0'..=b'9' => Some(c - b'0'),
        c @ b'a'..=b'f' => Some(c - b'a' + 10),
        c @ b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// `unit_name_unescape()`: `-` becomes `/`, `\xNN` becomes that byte.
pub fn unescape(input: &[u8]) -> Result<Vec<u8>, NameError> {
    let mut out = Vec::with_capacity(input.len());
    let mut i = 0;
    while let Some(&c) = input.get(i) {
        match c {
            b'-' => out.push(b'/'),
            b'\\' => {
                if input.get(i + 1) != Some(&b'x') {
                    return Err(NameError::BadEscape);
                }
                let a = unhexchar(input.get(i + 2)).ok_or(NameError::BadEscape)?;
                let b = unhexchar(input.get(i + 3)).ok_or(NameError::BadEscape)?;
                let byte = (a << 4) | b;
                if byte == 0 {
                    return Err(NameError::BadEscape);
                }
                out.push(byte);
                i += 3;
            }
            _ => out.push(c),
        }
        i += 1;
    }
    Ok(out)
}

/// `unit_name_path_escape()`: simplify the path, then escape it without its
/// leading and trailing slashes. The root directory and the empty string
/// both become `-`.
pub fn path_escape(input: &[u8]) -> Result<String, NameError> {
    let p = path::simplify(input);
    if p.is_empty() || p == b"/" {
        return Ok("-".to_owned());
    }
    if !path::is_normalized(&p) {
        return Err(NameError::PathNotNormalized);
    }

    let mut s: &[u8] = &p;
    while let Some(rest) = s.strip_suffix(b"/") {
        s = rest;
    }
    while let Some(rest) = s.strip_prefix(b"/") {
        s = rest;
    }
    Ok(escape(s))
}

/// `unit_name_path_unescape()`. The result always starts with `/`.
pub fn path_unescape(input: &[u8]) -> Result<Vec<u8>, NameError> {
    if input.is_empty() {
        return Err(NameError::Empty);
    }
    if input == b"-" {
        return Ok(b"/".to_vec());
    }

    let w = unescape(input)?;
    if w.starts_with(b"/") || w.ends_with(b"/") {
        return Err(NameError::SlashAtEdge);
    }

    let mut s = Vec::with_capacity(w.len() + 1);
    s.push(b'/');
    s.extend_from_slice(&w);
    if !path::is_normalized(&s) {
        return Err(NameError::PathNotNormalized);
    }
    Ok(s)
}

/// `UNIT_NAME_MAX`: a valid unit name is shorter than this many bytes.
pub const UNIT_NAME_MAX: usize = 256;

/// `SPECIAL_ROOT_SLICE`.
pub const ROOT_SLICE: &str = "-.slice";

/// Length of the hash in a hashed unit name.
const HASH_LENGTH_CHARS: usize = 16;

/// `LONG_UNIT_NAME_HASH_KEY`.
const LONG_UNIT_NAME_HASH_KEY: [u8; 16] = [
    0xec, 0xf2, 0x37, 0xfb, 0x58, 0x32, 0x4a, 0x32, 0x84, 0x9f, 0x06, 0x9b, 0x0d, 0x21, 0xeb, 0x9a,
];

/// `VALID_CHARS`.
fn is_valid_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b':' | b'-' | b'_' | b'.' | b'\\')
}

/// `VALID_CHARS_WITH_AT`.
fn is_valid_char_with_at(c: u8) -> bool {
    c == b'@' || is_valid_char(c)
}

/// `VALID_CHARS_GLOB`.
fn is_valid_char_glob(c: u8) -> bool {
    is_valid_char_with_at(c) || matches!(c, b'[' | b']' | b'!' | b'*' | b'?')
}

/// `string_is_glob()`: holds one of `*?[`.
fn is_glob(s: &[u8]) -> bool {
    s.iter().any(|c| matches!(c, b'*' | b'?' | b'['))
}

/// Which kinds of name `is_valid()` accepts. Combine with `|`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NameFlags(u8);

impl NameFlags {
    /// `foo.service`
    pub const PLAIN: NameFlags = NameFlags(1);
    /// `foo@.service`
    pub const TEMPLATE: NameFlags = NameFlags(2);
    /// `foo@bar.service`
    pub const INSTANCE: NameFlags = NameFlags(4);
    pub const ANY: NameFlags = NameFlags(7);

    pub fn contains(self, other: NameFlags) -> bool {
        self.0 & other.0 == other.0
    }
}

impl BitOr for NameFlags {
    type Output = NameFlags;
    fn bitor(self, rhs: NameFlags) -> NameFlags {
        NameFlags(self.0 | rhs.0)
    }
}

/// The kind of a valid unit name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NameKind {
    /// No `@`: `foo.service`.
    Plain,
    /// An `@` directly before the type: `foo@.service`.
    Template,
    /// An `@` with something after it: `foo@bar.service`.
    Instance,
}

impl NameKind {
    fn flag(self) -> NameFlags {
        match self {
            NameKind::Plain => NameFlags::PLAIN,
            NameKind::Template => NameFlags::TEMPLATE,
            NameKind::Instance => NameFlags::INSTANCE,
        }
    }
}

/// Where the parts of a valid name are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Split {
    /// The first `@`.
    at: Option<usize>,
    /// The last `.`, where the type starts.
    dot: usize,
    unit_type: UnitType,
    kind: NameKind,
}

/// The checks of `unit_name_is_valid()` that don't depend on the flags.
fn split(n: &[u8]) -> Option<Split> {
    if n.is_empty() || n.len() >= UNIT_NAME_MAX {
        return None;
    }
    let dot = n.iter().rposition(|&c| c == b'.')?;
    if dot == 0 {
        return None;
    }
    let unit_type = UnitType::from_bytes(n.get(dot + 1..)?)?;

    let head = n.get(..dot)?;
    if !head.iter().all(|&c| is_valid_char_with_at(c)) {
        return None;
    }
    let at = head.iter().position(|&c| c == b'@');
    let kind = match at {
        None => NameKind::Plain,
        Some(0) => return None,
        Some(a) if dot > a + 1 => NameKind::Instance,
        Some(_) => NameKind::Template,
    };
    Some(Split { at, dot, unit_type, kind })
}

/// `unit_name_is_valid()`.
pub fn is_valid(n: &str, flags: NameFlags) -> bool {
    split(n.as_bytes()).is_some_and(|s| flags.contains(s.kind.flag()))
}

/// `unit_prefix_is_valid()`: non-empty, and no `@`.
pub fn prefix_is_valid(p: &str) -> bool {
    !p.is_empty() && p.bytes().all(is_valid_char)
}

/// `unit_instance_is_valid()`: non-empty; may hold `@`. The length is not
/// checked, since it depends on the rest of the name.
pub fn instance_is_valid(i: &str) -> bool {
    !i.is_empty() && i.bytes().all(is_valid_char_with_at)
}

/// `unit_suffix_is_valid()`: a dot and a unit type, for example `.service`.
pub fn suffix_is_valid(s: &str) -> bool {
    s.strip_prefix('.').is_some_and(|t| UnitType::from_name(t).is_some())
}

/// A valid unit name, with its parts located.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnitName {
    name: String,
    split: Split,
}

impl UnitName {
    /// Parse a name of any kind.
    pub fn parse(n: &str) -> Result<UnitName, NameError> {
        let split = split(n.as_bytes()).ok_or(NameError::InvalidName)?;
        Ok(UnitName { name: n.to_owned(), split })
    }

    pub fn as_str(&self) -> &str {
        &self.name
    }

    pub fn kind(&self) -> NameKind {
        self.split.kind
    }

    pub fn unit_type(&self) -> UnitType {
        self.split.unit_type
    }

    /// `unit_name_to_prefix()`: everything before the first `@`, or before
    /// the type when there is none.
    pub fn prefix(&self) -> &str {
        let end = self.split.at.unwrap_or(self.split.dot);
        self.name.get(..end).unwrap_or_default()
    }

    /// `unit_name_to_instance()`: everything after the first `@` and before
    /// the type. `None` for a plain name, `Some("")` for a template.
    pub fn instance(&self) -> Option<&str> {
        let at = self.split.at?;
        self.name.get(at + 1..self.split.dot)
    }

    /// `unit_name_to_prefix_and_instance()`: the name without its type.
    pub fn prefix_and_instance(&self) -> &str {
        self.name.get(..self.split.dot).unwrap_or_default()
    }

    /// `unit_name_template()`: the template of an instance or template
    /// name, `None` for a plain name.
    pub fn template(&self) -> Option<UnitName> {
        let at = self.split.at?;
        let mut name = String::with_capacity(self.name.len());
        name.push_str(self.name.get(..=at)?);
        name.push_str(self.name.get(self.split.dot..)?);
        UnitName::parse(&name).ok()
    }
}

impl FromStr for UnitName {
    type Err = NameError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        UnitName::parse(s)
    }
}

impl fmt::Display for UnitName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name)
    }
}

impl AsRef<str> for UnitName {
    fn as_ref(&self) -> &str {
        &self.name
    }
}

/// `unit_name_to_prefix()`.
pub fn to_prefix(n: &str) -> Result<&str, NameError> {
    let s = split(n.as_bytes()).ok_or(NameError::InvalidName)?;
    n.get(..s.at.unwrap_or(s.dot)).ok_or(NameError::InvalidName)
}

/// `unit_name_to_instance()`, which upstream also uses as
/// `unit_name_classify()`. The instance is `None` for a plain name and
/// `Some("")` for a template.
pub fn to_instance(n: &str) -> Result<(NameKind, Option<&str>), NameError> {
    let s = split(n.as_bytes()).ok_or(NameError::InvalidName)?;
    let instance = match s.at {
        None => None,
        Some(at) => Some(n.get(at + 1..s.dot).ok_or(NameError::InvalidName)?),
    };
    Ok((s.kind, instance))
}

/// `unit_name_to_prefix_and_instance()`: the name without its type.
pub fn to_prefix_and_instance(n: &str) -> Result<&str, NameError> {
    let s = split(n.as_bytes()).ok_or(NameError::InvalidName)?;
    n.get(..s.dot).ok_or(NameError::InvalidName)
}

/// `unit_name_to_type()`.
pub fn to_type(n: &str) -> Option<UnitType> {
    split(n.as_bytes()).map(|s| s.unit_type)
}

fn checked(s: String, flags: NameFlags) -> Result<String, NameError> {
    if is_valid(&s, flags) {
        Ok(s)
    } else {
        Err(NameError::InvalidName)
    }
}

/// `unit_name_change_suffix()`: replace the type. Fails if the result
/// would be too long.
pub fn change_suffix(n: &str, suffix: &str) -> Result<String, NameError> {
    let head = to_prefix_and_instance(n)?;
    if !suffix_is_valid(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    checked(format!("{head}{suffix}"), NameFlags::ANY)
}

/// `unit_name_build()`: `prefix[@instance]suffix`, where `suffix` starts with
/// a dot.
pub fn build(prefix: &str, instance: Option<&str>, suffix: &str) -> Result<String, NameError> {
    let t = suffix
        .strip_prefix('.')
        .and_then(UnitType::from_name)
        .ok_or(NameError::InvalidSuffix)?;
    build_from_type(prefix, instance, t)
}

/// `unit_name_build_from_type()`.
pub fn build_from_type(prefix: &str, instance: Option<&str>, t: UnitType) -> Result<String, NameError> {
    if !prefix_is_valid(prefix) {
        return Err(NameError::InvalidPrefix);
    }
    match instance {
        Some(i) => {
            if !instance_is_valid(i) {
                return Err(NameError::InvalidInstance);
            }
            checked(format!("{prefix}@{i}{}", t.suffix()), NameFlags::INSTANCE)
        }
        None => checked(format!("{prefix}{}", t.suffix()), NameFlags::PLAIN),
    }
}

/// `unit_name_replace_instance()`.
pub fn replace_instance(original: &str, instance: &str) -> Result<String, NameError> {
    replace_instance_full(original, instance, false)
}

/// `unit_name_replace_instance_full()`: put `instance` into a template or
/// instance name. With `accept_glob`, the instance may be a glob, and the
/// result is not checked.
pub fn replace_instance_full(original: &str, instance: &str, accept_glob: bool) -> Result<String, NameError> {
    let s = split(original.as_bytes())
        .filter(|s| s.kind != NameKind::Plain)
        .ok_or(NameError::InvalidName)?;
    if !instance_is_valid(instance) && !(accept_glob && instance.bytes().all(is_valid_char_glob)) {
        return Err(NameError::InvalidInstance);
    }
    let at = s.at.ok_or(NameError::InvalidName)?;
    let head = original.get(..=at).ok_or(NameError::InvalidName)?;
    let tail = original.get(s.dot..).ok_or(NameError::InvalidName)?;
    let out = format!("{head}{instance}{tail}");
    if accept_glob {
        Ok(out)
    } else {
        checked(out, NameFlags::INSTANCE)
    }
}

/// `unit_name_template()`.
pub fn template(n: &str) -> Result<String, NameError> {
    let s = split(n.as_bytes())
        .filter(|s| s.kind != NameKind::Plain)
        .ok_or(NameError::InvalidName)?;
    let at = s.at.ok_or(NameError::InvalidName)?;
    let head = n.get(..=at).ok_or(NameError::InvalidName)?;
    let tail = n.get(s.dot..).ok_or(NameError::InvalidName)?;
    Ok(format!("{head}{tail}"))
}

/// `unit_name_is_hashed()`: a plain name ending in `_` and sixteen lowercase
/// hex digits before the type.
pub fn is_hashed(n: &str) -> bool {
    let Some(s) = split(n.as_bytes()).filter(|s| s.kind == NameKind::Plain) else {
        return false;
    };
    if s.dot < HASH_LENGTH_CHARS + 1 {
        return false;
    }
    let start = s.dot - HASH_LENGTH_CHARS;
    let b = n.as_bytes();
    b.get(start - 1) == Some(&b'_')
        && b.get(start..s.dot)
            .is_some_and(|h| h.iter().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')))
}

/// `unit_name_hash_long()`: shorten a name of `UNIT_NAME_MAX` bytes or more
/// to the longest name that fits, by cutting it and appending `_`, a hash
/// of the whole name, and the type.
pub fn hash_long(n: &str) -> Result<String, NameError> {
    if n.len() < UNIT_NAME_MAX {
        return Err(NameError::HashNotNeeded);
    }
    let dot = n.rfind('.').ok_or(NameError::InvalidName)?;
    let suffix = n.get(dot..).ok_or(NameError::InvalidName)?;
    let t = suffix
        .get(1..)
        .and_then(UnitType::from_name)
        .ok_or(NameError::InvalidName)?;

    let h = siphash24_string(n.as_bytes(), &LONG_UNIT_NAME_HASH_KEY);
    let mut hash = String::with_capacity(HASH_LENGTH_CHARS);
    for byte in h.to_le_bytes() {
        hash.push_str(&format!("{byte:02x}"));
    }

    let len = UNIT_NAME_MAX - 1 - t.as_str().len() - HASH_LENGTH_CHARS - 2;
    // Upstream cuts bytes; a valid name is ASCII, anything else is refused
    // by the check below.
    let head = n.as_bytes().get(..len).ok_or(NameError::InvalidName)?;
    let head = std::str::from_utf8(head).map_err(|_| NameError::InvalidName)?;
    // Upstream asserts that the result is valid; refuse instead.
    checked(format!("{head}_{hash}{suffix}"), NameFlags::PLAIN)
}

/// `unit_name_from_path()`: escape a path and append `suffix`, hashing the
/// name if it gets too long. `/dev/sda` and `.device` give
/// `dev-sda.device`.
pub fn from_path(path: &[u8], suffix: &str) -> Result<String, NameError> {
    if !suffix_is_valid(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    let mut s = path_escape(path)?;
    s.push_str(suffix);
    if s.len() >= UNIT_NAME_MAX {
        s = hash_long(&s)?;
    }
    checked(s, NameFlags::PLAIN)
}

/// `unit_name_from_path_instance()`: `prefix@escaped-path.suffix`. No
/// hashing here: a name that gets too long is refused.
pub fn from_path_instance(prefix: &str, path: &[u8], suffix: &str) -> Result<String, NameError> {
    if !prefix_is_valid(prefix) {
        return Err(NameError::InvalidPrefix);
    }
    if !suffix_is_valid(suffix) {
        return Err(NameError::InvalidSuffix);
    }
    let p = path_escape(path)?;
    let s = format!("{prefix}@{p}{suffix}");
    if s.len() >= UNIT_NAME_MAX {
        return Err(NameError::NameTooLong);
    }
    checked(s, NameFlags::INSTANCE)
}

/// `unit_name_to_path()`: the path a name stands for. Hashed names cannot
/// be turned back.
pub fn to_path(n: &str) -> Result<Vec<u8>, NameError> {
    let prefix = to_prefix(n)?;
    if is_hashed(n) {
        return Err(NameError::NameTooLong);
    }
    path_unescape(prefix.as_bytes())
}

/// Options for `mangle_with_suffix()`. `UNIT_NAME_MANGLE_WARN` only affects
/// logging upstream and has no counterpart.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MangleFlags {
    /// `UNIT_NAME_MANGLE_GLOB`: keep glob characters.
    pub glob: bool,
    /// `UNIT_NAME_MANGLE_STRICT`: refuse a name or path whose type is not
    /// the one of the requested suffix.
    pub strict: bool,
}

/// The result of mangling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mangled {
    pub name: String,
    /// The input was changed (upstream returns 1), as opposed to being a
    /// valid name or an allowed glob already (upstream returns 0).
    pub changed: bool,
}

/// `do_escape_mangle()`: escape only what can't be in a name (or glob).
/// Unlike `escape()`, `-`, `\`, `@` and a leading `.` are kept.
fn escape_mangle(f: &[u8], allow_globs: bool) -> String {
    let mut out = String::with_capacity(f.len());
    for &c in f {
        let valid = if allow_globs { is_valid_char_glob(c) } else { is_valid_char_with_at(c) };
        if c == b'/' {
            out.push('-');
        } else if valid {
            out.push(char::from(c));
        } else {
            push_escaped(c, &mut out);
        }
    }
    out
}

/// `unit_name_mangle()`: `unit_name_mangle_with_suffix()` with `.service`.
pub fn mangle(name: &[u8], flags: MangleFlags) -> Result<Mangled, NameError> {
    mangle_with_suffix(name, flags, ".service")
}

/// `unit_name_mangle_with_suffix()`: turn a command line argument into a
/// unit name. A valid name is kept. An absolute path becomes a `.device`
/// name if it is below `/dev/` or `/sys/`, a `.mount` name otherwise.
/// Anything else gets its invalid characters escaped and `suffix`
/// appended if it has no valid type.
pub fn mangle_with_suffix(name: &[u8], flags: MangleFlags, suffix: &str) -> Result<Mangled, NameError> {
    if name.is_empty() {
        return Err(NameError::InvalidName);
    }
    if !suffix_is_valid(suffix) {
        return Err(NameError::InvalidSuffix);
    }

    if let Ok(n) = std::str::from_utf8(name) {
        if is_valid(n, NameFlags::ANY) {
            if flags.strict && !n.ends_with(suffix) {
                return Err(NameError::TypeMismatch);
            }
            return Ok(Mangled { name: n.to_owned(), changed: false });
        }
    }

    if flags.glob && is_glob(name) && name.iter().all(|&c| is_valid_char_glob(c)) {
        // All glob characters are ASCII, so this holds.
        let n = std::str::from_utf8(name).map_err(|_| NameError::InvalidName)?;
        return Ok(Mangled { name: n.to_owned(), changed: false });
    }

    if name.first() == Some(&b'/') {
        let n = path::simplify(name);
        let mut candidates: Vec<&str> = Vec::with_capacity(2);
        if path::is_device_path(&n) {
            candidates.push(".device");
        }
        candidates.push(".mount");
        // Upstream falls through to the next candidate on -EINVAL, which is
        // the only error path escaping can return besides -ENOMEM.
        for want in candidates {
            if let Ok(u) = from_path(&n, want) {
                if flags.strict && suffix != want {
                    return Err(NameError::TypeMismatch);
                }
                return Ok(Mangled { name: u, changed: true });
            }
        }
    }

    // Note that this escapes the input as given, not the simplified path.
    let mut s = escape_mangle(name, flags.glob);
    if (!flags.glob || !is_glob(s.as_bytes())) && to_type(&s).is_none() {
        s.push_str(suffix);
    }
    if !flags.glob && !is_valid(&s, NameFlags::ANY) {
        return Err(NameError::InvalidName);
    }
    Ok(Mangled { name: s, changed: true })
}

/// `slice_name_is_valid()`: a plain `.slice` name whose prefix has no
/// leading, trailing or doubled `-`, or the root slice `-.slice`.
pub fn slice_name_is_valid(n: &str) -> bool {
    if !is_valid(n, NameFlags::PLAIN) {
        return false;
    }
    if n == ROOT_SLICE {
        return true;
    }
    let Some(prefix) = n.strip_suffix(".slice") else {
        return false;
    };
    !prefix.starts_with('-') && !prefix.ends_with('-') && !prefix.contains("--")
}

/// `slice_build_parent_slice()`: `None` for the root slice.
pub fn slice_build_parent(slice: &str) -> Result<Option<String>, NameError> {
    if !slice_name_is_valid(slice) {
        return Err(NameError::InvalidName);
    }
    if slice == ROOT_SLICE {
        return Ok(None);
    }
    Ok(Some(match slice.rfind('-') {
        Some(dash) => format!("{}.slice", slice.get(..dash).unwrap_or_default()),
        None => ROOT_SLICE.to_owned(),
    }))
}

/// `slice_build_subslice()`. Like upstream, the result's length is not
/// checked.
pub fn slice_build_subslice(slice: &str, name: &str) -> Result<String, NameError> {
    if !slice_name_is_valid(slice) {
        return Err(NameError::InvalidName);
    }
    if !prefix_is_valid(name) {
        return Err(NameError::InvalidPrefix);
    }
    if slice == ROOT_SLICE {
        return Ok(format!("{name}.slice"));
    }
    let base = slice.strip_suffix(".slice").ok_or(NameError::InvalidName)?;
    Ok(format!("{base}-{name}.slice"))
}

/// `unit_name_prefix_equal()`: both are valid and have the same prefix.
pub fn prefix_equal(a: &str, b: &str) -> bool {
    match (to_prefix(a), to_prefix(b)) {
        (Ok(p), Ok(q)) => p == q,
        _ => false,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn escape_examples() {
        assert_eq!(escape(b"Hallo Welt"), "Hallo\\x20Welt");
        assert_eq!(escape(b"/dev/sda-1"), "-dev-sda\\x2d1");
        assert_eq!(escape(b".hidden.x"), "\\x2ehidden.x");
        assert_eq!(escape(b"\xc3\xa4@"), "\\xc3\\xa4\\x40");
        assert_eq!(escape(b""), "");
    }

    #[test]
    fn unescape_examples() {
        assert_eq!(unescape(b"a-b\\x2dc\\X").err(), Some(NameError::BadEscape));
        assert_eq!(unescape(b"a-b\\x2Dc"), Ok(b"a/b-c".to_vec()));
        assert_eq!(unescape(b"\\x00").err(), Some(NameError::BadEscape));
        assert_eq!(unescape(b"\\x4").err(), Some(NameError::BadEscape));
    }

    #[test]
    fn path_examples() {
        assert_eq!(path_escape(b"/"), Ok("-".into()));
        assert_eq!(path_escape(b""), Ok("-".into()));
        assert_eq!(path_escape(b"//foo/./bar/"), Ok("foo-bar".into()));
        assert_eq!(path_escape(b"/.dot/x"), Ok("\\x2edot-x".into()));
        assert_eq!(path_escape(b"/a/../b").err(), Some(NameError::PathNotNormalized));
        assert_eq!(path_unescape(b"foo-bar"), Ok(b"/foo/bar".to_vec()));
        assert_eq!(path_unescape(b"-"), Ok(b"/".to_vec()));
        assert_eq!(path_unescape(b"-foo").err(), Some(NameError::SlashAtEdge));
        assert_eq!(path_unescape(b"").err(), Some(NameError::Empty));
    }

    // The cases below are upstream's, from src/test/test-unit-name.c at v263.

    fn valid(n: &str, flags: NameFlags, expected: bool) {
        assert_eq!(is_valid(n, flags), expected, "{n} {flags:?}");
    }

    #[test]
    fn is_valid_upstream() {
        use NameFlags as F;
        let it = F::INSTANCE | F::TEMPLATE;
        for (n, any, plain, inst, tmpl, both) in [
            ("foo.service", true, true, false, false, false),
            ("foo@bar.service", true, false, true, false, true),
            ("foo@bar@bar.service", true, false, true, false, true),
            ("foo@.service", true, false, false, true, true),
        ] {
            valid(n, F::ANY, any);
            valid(n, F::PLAIN, plain);
            valid(n, F::INSTANCE, inst);
            valid(n, F::TEMPLATE, tmpl);
            valid(n, it, both);
        }
        valid(".test.service", F::PLAIN, true);
        valid(".test@.service", F::TEMPLATE, true);
        valid("_strange::::.service", F::ANY, true);
        for n in [".service", "", "foo.waldo", "@.service", "@piep.service", "foo@%i.service"] {
            valid(n, F::ANY, false);
        }
        valid("user@1000.slice", F::ANY, true);
        valid("user@1000.slice", F::INSTANCE, true);
        valid("user@1000.slice", F::TEMPLATE, false);
        for n in ["foo@%i.service", "foo@%%i.service", "foo@%%i%f.service", "foo@%F.service"] {
            valid(n, F::INSTANCE, false);
        }
        for n in [
            "foo.target.wants/plain.service",
            "foo.target.conf/foo.conf",
            "foo.target.requires/plain.socket",
        ] {
            valid(n, F::ANY, false);
        }
        // FALLBACK_DEFAULT_TARGET in meson_options.txt.
        valid("graphical.target", F::PLAIN, true);
    }

    #[test]
    fn length_limit() {
        let base = "a".repeat(UNIT_NAME_MAX - 1 - ".service".len());
        valid(&format!("{base}.service"), NameFlags::ANY, true);
        valid(&format!("{base}a.service"), NameFlags::ANY, false);
    }

    #[test]
    fn replace_instance_upstream() {
        assert_eq!(replace_instance("foo@.service", "waldo").as_deref(), Ok("foo@waldo.service"));
        assert_eq!(replace_instance("foo@xyz.service", "waldo").as_deref(), Ok("foo@waldo.service"));
        for n in ["xyz", "", "foo.service", ".service", "foo@", "@bar"] {
            assert!(replace_instance(n, "waldo").is_err(), "{n}");
        }
        assert!(replace_instance("foo@.service", "a*b").is_err());
        assert_eq!(replace_instance_full("foo@.service", "a*b", true).as_deref(), Ok("foo@a*b.service"));
    }

    /// The long path from upstream's test, and the hashed name it gives.
    fn long_path() -> String {
        format!("/waldo{}", "a".repeat(246))
    }
    fn long_hashed() -> String {
        format!("waldo{}_7736d9ed33c2ec55.mount", "a".repeat(227))
    }

    #[test]
    fn hashing_upstream() {
        let hashed = long_hashed();
        assert!(is_hashed(&hashed));
        assert!(!is_hashed(""));
        assert!(!is_hashed("foo@bar.service"));
        assert!(!is_hashed("foo@.service"));
        assert!(!is_hashed(&hashed.replace("7736d9ed33c2ec55", "7736D9ED33C2EC55")));
        assert!(!is_hashed(&hashed.replace("_7736", "!7736")));
        assert!(!is_hashed(&hashed.replace("7736d9ed", "7736d9gd")));
        assert!(!is_hashed(&hashed.replace("_7736d9ed33c2ec55", "_")));
        assert_eq!(hash_long("foo.service").err(), Some(NameError::HashNotNeeded));
    }

    #[test]
    fn from_path_upstream() {
        for (path, name) in [
            ("/waldo", "waldo.mount"),
            ("/waldo/quuix", "waldo-quuix.mount"),
            ("/waldo/quuix/", "waldo-quuix.mount"),
            ("", "-.mount"),
            ("/", "-.mount"),
            ("///", "-.mount"),
            ("/foo/./bar", "foo-bar.mount"),
        ] {
            assert_eq!(from_path(path.as_bytes(), ".mount").as_deref(), Ok(name), "{path}");
            let back = to_path(name).unwrap();
            assert_eq!(path::simplify(&back), path::simplify(if path.is_empty() { b"/" } else { path.as_bytes() }));
        }
        assert!(from_path(b"/foo/../bar", ".mount").is_err());
        let hashed = from_path(long_path().as_bytes(), ".mount").unwrap();
        assert_eq!(hashed, long_hashed());
        assert_eq!(to_path(&hashed).err(), Some(NameError::NameTooLong));
    }

    #[test]
    fn from_path_instance_upstream() {
        for (path, name) in [
            ("/waldo", "waldo@waldo.mount"),
            ("/waldo////quuix////", "waldo@waldo-quuix.mount"),
            ("/", "waldo@-.mount"),
            ("", "waldo@-.mount"),
            ("///", "waldo@-.mount"),
        ] {
            assert_eq!(from_path_instance("waldo", path.as_bytes(), ".mount").as_deref(), Ok(name));
        }
        assert!(from_path_instance("waldo", b"..", ".mount").is_err());
        assert!(from_path_instance("waldo", b"/foo", ".waldi").is_err());
        assert_eq!(
            from_path_instance("wa--ldo", b"/--", ".mount").as_deref(),
            Ok("wa--ldo@\\x2d\\x2d.mount")
        );
    }

    #[test]
    fn to_path_upstream() {
        assert_eq!(to_path("home.mount"), Ok(b"/home".to_vec()));
        assert_eq!(to_path("home-lennart.mount"), Ok(b"/home/lennart".to_vec()));
        for n in ["home-lennart-.mount", "-home-lennart.mount", "-home--lennart.mount", "home-..-lennart.mount", "", "home/foo"] {
            assert!(to_path(n).is_err(), "{n}");
        }
    }

    fn mangled(name: &str, glob: bool) -> Result<(String, bool), NameError> {
        mangle(name.as_bytes(), MangleFlags { glob, strict: false }).map(|m| (m.name, m.changed))
    }

    #[test]
    fn mangle_upstream() {
        for (glob, input, out, changed) in [
            (false, "foo.service", "foo.service", false),
            (false, "/home", "home.mount", true),
            (false, "/dev/sda", "dev-sda.device", true),
            (false, "üxknürz.service", "\\xc3\\xbcxkn\\xc3\\xbcrz.service", true),
            (false, "foobar-meh...waldi.service", "foobar-meh...waldi.service", false),
            (false, "_____####----.....service", "_____\\x23\\x23\\x23\\x23----.....service", true),
            (
                false,
                "_____##@;;;,,,##----.....service",
                "_____\\x23\\x23@\\x3b\\x3b\\x3b\\x2c\\x2c\\x2c\\x23\\x23----.....service",
                true,
            ),
            (false, "xxx@@@@/////\\\\\\\\\\yyy.service", "xxx@@@@-----\\\\\\\\\\yyy.service", true),
            (true, "foo.service", "foo.service", false),
            (true, "foo", "foo.service", true),
            (true, "foo*", "foo*", false),
            (true, "ü*", "\\xc3\\xbc*", true),
        ] {
            assert_eq!(mangled(input, glob), Ok((out.to_owned(), changed)), "{input}");
            // Mangling is idempotent.
            assert_eq!(mangled(out, glob), Ok((out.to_owned(), false)), "{out}");
        }
        assert!(mangled("", false).is_err());

        for (input, out) in [
            ("/dev", "dev.mount"),
            ("/../dev", "dev.mount"),
            ("/../dev/.", "dev.mount"),
            ("/.././dev/..", "-..-.-dev-...service"),
            ("/.././dev", "dev.mount"),
            ("/./.././../dev/", "dev.mount"),
            ("/dev/sda", "dev-sda.device"),
            ("/dev/sda5", "dev-sda5.device"),
            ("/sys", "sys.mount"),
            ("/.././sys/..", "-..-.-sys-...service"),
            ("/./.././../sys/", "sys.mount"),
            ("/proc", "proc.mount"),
            ("/.././proc/..", "-..-.-proc-...service"),
        ] {
            assert_eq!(mangled(input, false).map(|m| m.0).as_deref(), Ok(out), "{input}");
        }
    }

    #[test]
    fn mangle_strict_upstream() {
        let strict = MangleFlags { glob: false, strict: true };
        let m = |n: &str, suffix: &str| mangle_with_suffix(n.as_bytes(), strict, suffix).map(|m| m.name);
        for (n, suffix, out) in [
            ("foo.service", ".service", "foo.service"),
            ("foo.mount", ".mount", "foo.mount"),
            ("/home", ".mount", "home.mount"),
            ("/dev/sda", ".device", "dev-sda.device"),
            ("foo@bar.service", ".service", "foo@bar.service"),
            ("a.timer.service", ".service", "a.timer.service"),
            ("foo", ".service", "foo.service"),
        ] {
            assert_eq!(m(n, suffix).as_deref(), Ok(out), "{n}");
        }
        for (n, suffix) in [
            ("foo.mount", ".service"),
            ("foo.service", ".scope"),
            ("/home", ".service"),
            ("/dev/sda", ".service"),
            ("foo.automount", ".mount"),
            ("foo.mount", ".automount"),
            ("foo@bar.timer", ".service"),
        ] {
            assert_eq!(m(n, suffix).err(), Some(NameError::TypeMismatch), "{n}");
        }
    }

    #[test]
    fn prefix_and_instance_validity_upstream() {
        for p in ["fooBar", "foo-bar", "foo.stUff", "fOo123.stuff", "foo123.Stuff"] {
            assert!(prefix_is_valid(p), "{p}");
        }
        for p in ["$¢£", "", "foo bar", "foo/bar", "@foo-bar"] {
            assert!(!prefix_is_valid(p), "{p}");
        }
        for i in ["fooBar", "foo-bar", "foo.stUff", "fOo123.stuff", "@f_oo123.Stuff"] {
            assert!(instance_is_valid(i), "{i}");
        }
        for i in ["$¢£", "", "foo bar", "foo/bar"] {
            assert!(!instance_is_valid(i), "{i}");
        }
    }

    #[test]
    fn build_and_change_suffix_upstream() {
        assert_eq!(change_suffix("foo.mount", ".service").as_deref(), Ok("foo.service"));
        assert_eq!(change_suffix("foo@stuff.service", ".socket").as_deref(), Ok("foo@stuff.socket"));
        assert_eq!(build("foo", Some("bar"), ".service").as_deref(), Ok("foo@bar.service"));
        assert_eq!(build("fo0-stUff_b", Some("bar"), ".mount").as_deref(), Ok("fo0-stUff_b@bar.mount"));
        assert_eq!(build("foo", None, ".service").as_deref(), Ok("foo.service"));
        // The longer type no longer fits.
        let n = format!("{}.swap", "a".repeat(UNIT_NAME_MAX - 1 - ".swap".len()));
        assert_eq!(change_suffix(&n, ".automount").err(), Some(NameError::InvalidName));
    }

    #[test]
    fn slices_upstream() {
        for n in [ROOT_SLICE, "foo.slice", "foo-bar.slice", "foo-bar-baz.slice"] {
            assert!(slice_name_is_valid(n), "{n}");
        }
        for n in [
            "-foo-bar-baz.slice", "foo-bar-baz-.slice", "-foo-bar-baz-.slice", "foo-bar--baz.slice",
            "foo--bar--baz.slice", ".slice", "", "foo.service", "foo@.slice", "foo@bar.slice",
            "foo-bar@baz.slice", "foo@bar@baz.slice", "foo@bar-baz.slice", "-foo-bar-baz@.slice",
            "foo-bar-baz@-.slice", "foo-bar-baz@a--b.slice", "-foo-bar-baz@-.slice",
            "foo-bar--baz@.slice", "foo--bar--baz@.slice", "@.slice", "foo@bar.service",
        ] {
            assert!(!slice_name_is_valid(n), "{n}");
        }

        let mut s = slice_build_subslice(ROOT_SLICE, "foo").unwrap();
        for part in ["bar", "barfoo", "foobar"] {
            s = slice_build_subslice(&s, part).unwrap();
        }
        assert_eq!(s, "foo-bar-barfoo-foobar.slice");
        assert!(slice_build_subslice("foo.service", "bar").is_err());
        assert!(slice_build_subslice("foo", "bar").is_err());

        assert_eq!(slice_build_parent(ROOT_SLICE), Ok(None));
        assert_eq!(slice_build_parent("foo.slice"), Ok(Some(ROOT_SLICE.to_owned())));
        assert_eq!(slice_build_parent("foo-bar.slice"), Ok(Some("foo.slice".to_owned())));
        assert_eq!(slice_build_parent("foo-bar-baz.slice"), Ok(Some("foo-bar.slice".to_owned())));
        for n in [
            "foo-bar--baz.slice", "-foo-bar.slice", "foo-bar-.slice", "foo-bar.service", ".slice",
            "foo@bar.slice", "foo-bar@baz.slice", "foo-bar--@baz.slice", "-foo-bar@bar.slice",
            "foo-bar@-.slice", "foo@bar.service", "@.slice",
        ] {
            assert!(slice_build_parent(n).is_err(), "{n}");
        }
    }

    #[test]
    fn instances_and_templates_upstream() {
        assert_eq!(to_instance("foo@bar.service"), Ok((NameKind::Instance, Some("bar"))));
        assert_eq!(to_instance("foo@.service"), Ok((NameKind::Template, Some(""))));
        assert_eq!(to_instance("fo0-stUff_b@b.service"), Ok((NameKind::Instance, Some("b"))));
        assert_eq!(to_instance("foo.service"), Ok((NameKind::Plain, None)));
        assert!(to_instance("fooj@unk").is_err());
        assert!(to_instance("foo@").is_err());

        assert_eq!(template("foo@bar.service").as_deref(), Ok("foo@.service"));
        assert!(template("foo.mount").is_err());

        assert_eq!(to_prefix("foobar.service"), Ok("foobar"));
        assert_eq!(to_prefix("quux.mount"), Ok("quux"));
        assert_eq!(to_prefix("quux-quux.mount"), Ok("quux-quux"));
        assert_eq!(to_prefix("quux@bar.mount"), Ok("quux"));
        assert_eq!(to_prefix("quux-@.mount"), Ok("quux-"));
        for n in ["", "foobar", ".service", "quux.quux", "@.mount"] {
            assert!(to_prefix(n).is_err(), "{n}");
        }

        assert_eq!(escape(b"ab+-c.a/bc@foo.service"), "ab\\x2b\\x2dc.a-bc\\x40foo.service");
    }

    #[test]
    fn prefix_equal_upstream() {
        assert!(prefix_equal("a.service", "a.service"));
        assert!(prefix_equal("a.service", "a.mount"));
        assert!(prefix_equal("a@b.service", "a.service"));
        assert!(prefix_equal("a@b.service", "a@c.service"));
        assert!(!prefix_equal("a.service", "b.service"));
        assert!(!prefix_equal("a.service", "b.mount"));
        assert!(!prefix_equal("a@a.service", "b.service"));
        assert!(!prefix_equal("a@a.service", "b@a.service"));
        assert!(!prefix_equal("a", "b"));
        assert!(!prefix_equal("a", "a"));
    }

    #[test]
    fn unit_name_type() {
        let n: UnitName = "getty@tty1.service".parse().unwrap();
        assert_eq!(n.kind(), NameKind::Instance);
        assert_eq!(n.unit_type(), UnitType::Service);
        assert_eq!(n.prefix(), "getty");
        assert_eq!(n.instance(), Some("tty1"));
        assert_eq!(n.prefix_and_instance(), "getty@tty1");
        assert_eq!(n.template().unwrap().as_str(), "getty@.service");
        let t: UnitName = "a.b@c@d.socket".parse().unwrap();
        assert_eq!((t.prefix(), t.instance()), ("a.b", Some("c@d")));
        let p: UnitName = "foo.service".parse().unwrap();
        assert_eq!((p.instance(), p.template()), (None, None));
        assert!("foo".parse::<UnitName>().is_err());
    }
}
