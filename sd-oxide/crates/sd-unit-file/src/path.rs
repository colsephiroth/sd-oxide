// SPDX-License-Identifier: LGPL-2.1-or-later
//! The parts of systemd v263's `src/basic/path-util.c` that unit name path
//! escaping depends on. Paths are byte strings without NUL.
//!
//! The functions inside `verus!` are checked by Verus not to panic: every
//! index is in bounds, no arithmetic overflows and every loop ends. That
//! proof is why indexing is allowed here.
#![allow(clippy::indexing_slicing, clippy::byte_char_slices, clippy::len_zero)]

use sd_verified::bytes::{bytes_eq, push_range, range_eq, tail_eq};
use vstd::prelude::*;
use vstd::slice::slice_subrange;


verus! {

pub(crate) const NAME_MAX: usize = 255;

const PATH_MAX: usize = 4096;

/// `skip_slash_or_dot()`: index of the first byte at or after `from` that is
/// not part of a run of `/` and `./`.
// port: src/basic/path-util.c skip_slash_or_dot tested=escape_differential
fn skip_slash_or_dot(p: &[u8], from: usize) -> (i: usize)
    ensures
        from <= i,
        from <= p.len() ==> i <= p.len(),
        i < p.len() ==> p[i as int] != b'/',
{
    let mut i = from;
    while i < p.len() && (p[i] == b'/' || (p[i] == b'.' && p.len() - i > 1 && p[i + 1] == b'/'))
        invariant
            from <= i,
            from <= p.len() ==> i <= p.len(),
        decreases p.len() - i,
    {
        i += 1;
    }
    i
}

pub(crate) enum Component {
    /// No more components. `next` is where upstream leaves the cursor.
    End { next: usize },
    Found { start: usize, len: usize, next: usize },
    Invalid,
}

/// `path_find_first_component()`.
// port: src/basic/path-util.c path_find_first_component tested=escape_differential
pub(crate) fn find_first_component(p: &[u8], from: usize, accept_dot_dot: bool) -> (r: Component)
    ensures
        match r {
            Component::End { next } => from <= next && (from <= p.len() ==> next == p.len()),
            Component::Found { start, len, next } => {
                &&& from <= start
                &&& 1 <= len <= NAME_MAX
                &&& start + len <= next <= p.len()
            },
            Component::Invalid => true,
        },
{
    let n = p.len();
    let first = skip_slash_or_dot(p, from);
    if first >= n {
        return Component::End { next: first };
    }
    if n - first == 1 && p[first] == b'.' {
        return Component::End { next: n };
    }

    let mut end = first;
    while end < n && p[end] != b'/'
        invariant
            first <= end <= n,
            n == p.len(),
        decreases n - end,
    {
        end += 1;
    }
    let len = end - first;
    if len > NAME_MAX {
        return Component::Invalid;
    }
    if !accept_dot_dot && len == 2 && p[first] == b'.' && p[first + 1] == b'.' {
        return Component::Invalid;
    }

    let mut next = skip_slash_or_dot(p, end);
    if n - next == 1 && p[next] == b'.' {
        next = n;
    }
    Component::Found { start: first, len, next }
}

/// `path_simplify()`: drop redundant slashes and `.` components. An absolute
/// path also loses leading `..` components.
// port: src/basic/path-util.h path_simplify tested=escape_differential
// port: src/basic/path-util.c path_simplify_full partial
pub(crate) fn simplify(path: &[u8]) -> (out: Vec<u8>)
{
    let mut out = Vec::new();
    if path.is_empty() {
        return out;
    }

    let absolute = path[0] == b'/';
    if absolute {
        out.push(b'/');
    }
    let base = out.len();
    let mut beginning = true;
    let mut pos = base;

    loop
        invariant
            pos <= path.len(),
        decreases path.len() - pos,
    {
        match find_first_component(path, pos, true) {
            Component::End { .. } => break,
            Component::Found { start, len, next } => {
                pos = next;
                let dot_dot = len == 2 && path[start] == b'.' && path[start + 1] == b'.';
                if absolute && beginning && dot_dot {
                    continue;
                }
                beginning = false;
                if out.len() > base {
                    out.push(b'/');
                }
                push_range(&mut out, path, start, start + len);
            },
            Component::Invalid => {
                // Upstream refuses to simplify the rest and copies it as is.
                if out.len() > base {
                    out.push(b'/');
                }
                push_range(&mut out, path, pos, path.len());
                return out;
            },
        }
    }

    if out.is_empty() {
        out.push(b'.');
    }
    out
}

/// `path_is_valid_full()`.
// port: src/basic/path-util.c path_is_valid_full tested=escape_differential
fn is_valid_full(p: &[u8], accept_dot_dot: bool) -> bool
{
    if p.is_empty() {
        return false;
    }
    let mut pos = 0;
    loop
        invariant
            pos < p.len(),
        decreases p.len() - pos,
    {
        match find_first_component(p, pos, accept_dot_dot) {
            Component::Invalid => return false,
            Component::End { next } => pos = next,
            Component::Found { next, .. } => pos = next,
        }
        if pos >= PATH_MAX {
            return false;
        }
        if pos >= p.len() {
            return true;
        }
    }
}

/// Whether `a` directly followed by `b` occurs in `p`.
fn contains_pair(p: &[u8], a: u8, b: u8) -> bool
{
    let mut i = 1;
    while i < p.len()
        invariant
            1 <= i,
        decreases p.len() - i,
    {
        if p[i - 1] == a && p[i] == b {
            return true;
        }
        i += 1;
    }
    false
}

/// `path_is_valid()`.
// port: src/basic/path-util.h path_is_valid
pub(crate) fn is_valid(p: &[u8]) -> bool
{
    is_valid_full(p, true)
}

/// `path_is_safe()`: a valid path without a `..` component.
// port: src/basic/path-util.h path_is_safe tested=cgroup_differential
pub(crate) fn is_safe(p: &[u8]) -> bool
{
    is_valid_full(p, false)
}

/// `path_is_normalized()`.
// port: src/basic/path-util.c path_is_normalized tested=escape_differential
pub(crate) fn is_normalized(p: &[u8]) -> bool
{
    let n = p.len();
    if !is_valid_full(p, false) {
        return false;
    }
    // ".", a leading "./" and a trailing "/."
    if n == 1 && p[0] == b'.' {
        return false;
    }
    if n >= 2 && ((p[0] == b'.' && p[1] == b'/') || (p[n - 2] == b'/' && p[n - 1] == b'.')) {
        return false;
    }
    // "/./" and "//"
    let mut i = 2;
    while i < n
        invariant
            2 <= i,
            n == p.len(),
        decreases n - i,
    {
        if p[i - 2] == b'/' && p[i - 1] == b'.' && p[i] == b'/' {
            return false;
        }
        i += 1;
    }
    !contains_pair(p, b'/', b'/')
}

/// `path_startswith()`: where in `path` the rest after the components of
/// `prefix` starts, or `None` when `prefix` doesn't match component by
/// component. Both must be absolute or both relative. The rest is empty
/// when the two are equivalent.
// port: src/basic/path-util.h path_startswith tested=resolve_differential
pub(crate) fn startswith_at(path: &[u8], prefix: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= path.len(),
{
    startswith_full_at(path, prefix, false, false)
}

/// `path_startswith_full()`. `leading_slash` is
/// `PATH_STARTSWITH_RETURN_LEADING_SLASH`: the rest starts at the slash in
/// front of it, and there has to be one. `refuse_dot_dot` is
/// `PATH_STARTSWITH_REFUSE_DOT_DOT`.
// port: src/basic/path-util.c path_startswith_full tested=cgroup_differential
pub(crate) fn startswith_full_at(path: &[u8], prefix: &[u8], leading_slash: bool, refuse_dot_dot: bool) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= path.len(),
{
    let path_abs = !path.is_empty() && path[0] == b'/';
    let prefix_abs = !prefix.is_empty() && prefix[0] == b'/';
    if path_abs != prefix_abs {
        return None;
    }
    let mut pp = 0;
    let mut qp = 0;
    loop
        invariant
            pp <= path.len(),
            qp <= prefix.len(),
        decreases path.len() - pp,
    {
        let m = find_first_component(path, pp, !refuse_dot_dot);
        let n = find_first_component(prefix, qp, !refuse_dot_dot);
        match n {
            Component::Invalid => return None,
            Component::End { .. } => {
                let at = match m {
                    Component::Invalid => return None,
                    Component::Found { start, .. } => start,
                    Component::End { next } => next,
                };
                if !leading_slash {
                    return Some(at);
                }
                if at == 0 || at > path.len() || path[at - 1] != b'/' {
                    return None;
                }
                return Some(at - 1);
            },
            Component::Found { start: b, len: bl, next: bn } => match m {
                Component::Found { start: a, len: al, next: an } => {
                    if al != bl || !range_eq(path, a, prefix, b, al) {
                        return None;
                    }
                    pp = an;
                    qp = bn;
                },
                _ => return None,
            },
        }
    }
}

/// `hidden_or_backup_file()`: a file name that directory listings pass
/// over: hidden, a backup, or left behind by a package manager.
// port: src/basic/path-util.c hidden_or_backup_file tested=settings_differential
pub(crate) fn hidden_or_backup_file(name: &[u8]) -> bool
{
    let n = name.len();
    if n == 0 {
        return false;
    }
    if name[0] == b'.' || name[n - 1] == b'~' {
        return true;
    }
    let a: [u8; 10] = [b'l', b'o', b's', b't', b'+', b'f', b'o', b'u', b'n', b'd'];
    let b: [u8; 11] = [b'a', b'q', b'u', b'o', b't', b'a', b'.', b'u', b's', b'e', b'r'];
    let c: [u8; 12] = [b'a', b'q', b'u', b'o', b't', b'a', b'.', b'g', b'r', b'o', b'u', b'p'];
    if bytes_eq(name, &a) || bytes_eq(name, &b) || bytes_eq(name, &c) {
        return true;
    }
    let mut dot = n;
    while dot > 0 && name[dot - 1] != b'.'
        invariant
            dot <= n,
            n == name.len(),
        decreases dot,
    {
        dot -= 1;
    }
    if dot == 0 {
        return false;
    }
    // What follows the last dot.
    let e = dot;
    tail_eq(name, e, &[b'i', b'g', b'n', b'o', b'r', b'e'])
        || tail_eq(name, e, &[b'r', b'p', b'm', b'n', b'e', b'w'])
        || tail_eq(name, e, &[b'r', b'p', b'm', b's', b'a', b'v', b'e'])
        || tail_eq(name, e, &[b'r', b'p', b'm', b'o', b'r', b'i', b'g'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'o', b'l', b'd'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'n', b'e', b'w'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b't', b'm', b'p'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'd', b'i', b's', b't'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'b', b'a', b'k'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'b', b'a', b'c', b'k', b'u', b'p'])
        || tail_eq(name, e, &[b'd', b'p', b'k', b'g', b'-', b'r', b'e', b'm', b'o', b'v', b'e'])
        || tail_eq(name, e, &[b'u', b'c', b'f', b'-', b'n', b'e', b'w'])
        || tail_eq(name, e, &[b'u', b'c', b'f', b'-', b'o', b'l', b'd'])
        || tail_eq(name, e, &[b'u', b'c', b'f', b'-', b'd', b'i', b's', b't'])
        || tail_eq(name, e, &[b's', b'w', b'p'])
        || tail_eq(name, e, &[b'b', b'a', b'k'])
        || tail_eq(name, e, &[b'o', b'l', b'd'])
        || tail_eq(name, e, &[b'n', b'e', b'w'])
}

/// `skip_slash_or_dot_backward()`: from `q` back to the last byte of a
/// component, over slashes and `.` components. `None` when there is none.
// port: src/basic/path-util.c skip_slash_or_dot_backward tested=settings_differential
fn skip_slash_or_dot_backward(p: &[u8], q: usize) -> (r: Option<usize>)
    requires
        q < p.len(),
    ensures
        r matches Some(i) ==> i <= q,
{
    let mut i = q;
    loop
        invariant
            i <= q < p.len(),
        decreases i,
    {
        let skip = p[i] == b'/' || (i > 0 && p[i - 1] == b'/' && p[i] == b'.') || (i == 0 && p[i] == b'.');
        if !skip {
            return Some(i);
        }
        if i == 0 {
            return None;
        }
        i -= 1;
    }
}

/// `path_find_last_component()` from the end of the path: where the last
/// component starts and how long it is. `Ok(None)` for the root directory,
/// `.` and the empty path.
// port: src/basic/path-util.c path_find_last_component partial
pub(crate) fn find_last_component(p: &[u8], accept_dot_dot: bool) -> (r: Result<Option<(usize, usize)>, ()>)
    ensures
        r matches Ok(Some((start, len))) ==> 1 <= len <= NAME_MAX && start + len <= p.len(),
{
    if p.len() == 0 {
        return Ok(None);
    }
    let last = match skip_slash_or_dot_backward(p, p.len() - 1) {
        None => return Ok(None),
        Some(q) => q,
    };
    let end = last + 1;
    let mut begin = last;
    while begin > 0 && p[begin - 1] != b'/'
        invariant
            begin <= last < p.len(),
        decreases begin,
    {
        begin -= 1;
    }
    // The byte at `last` is no slash, but a lone "." after a slash was
    // skipped, so the component is not empty.
    let len = end - begin;
    if len > NAME_MAX {
        return Err(());
    }
    if !accept_dot_dot && len == 2 && p[begin] == b'.' && p[begin + 1] == b'.' {
        return Err(());
    }
    Ok(Some((begin, len)))
}

/// `path_extract_directory()`: the directory part of a path, simplified.
/// `EADDRNOTAVAIL` (99) for the root directory and `.`, `EINVAL` (22) for
/// a path that is not valid, `EDESTADDRREQ` (89) for a bare file name.
// port: src/basic/path-util.h path_extract_directory tested=install_differential
pub(crate) fn extract_directory(p: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == 22 || e == 99 || e == 89,
{
    let (start, _len) = match extract_filename(p) {
        Ok(range) => range,
        Err(e) => return Err(if e == 99 { 99 } else { 22 }),
    };
    let dir = simplify(slice_subrange(p, 0, start));
    if dir.len() == 0 || (dir.len() == 1 && dir[0] == b'.') {
        return Err(89);
    }
    Ok(dir)
}

/// `path_equal()`: the same components, both absolute or both relative.
/// Paths with a component that is too long are compared as they are
/// written, where upstream compares what follows that component.
// port: src/basic/path-util.c path_compare partial
pub(crate) fn equal(a: &[u8], b: &[u8]) -> bool {
    bytes_eq(simplify(a).as_slice(), simplify(b).as_slice())
}

/// `path_equal_filename()`: both have a file name, and it is the same.
/// Two paths without one are equal when both are the root directory or
/// `.`, or when both are invalid and written the same.
// port: src/basic/path-util.c path_compare_filename tested=install_differential
pub(crate) fn equal_filename(a: &[u8], b: &[u8]) -> bool {
    match (extract_filename(a), extract_filename(b)) {
        (Ok((sa, la)), Ok((sb, lb))) => bytes_eq(slice_subrange(a, sa, sa + la), slice_subrange(b, sb, sb + lb)),
        (Err(ea), Err(eb)) => if ea == 99 || eb == 99 {
            ea == eb
        } else {
            bytes_eq(a, b)
        },
        _ => false,
    }
}

/// `path_extract_filename()`: where the file name of a path starts and how
/// long it is. `EADDRNOTAVAIL` for the root directory and `.`, `EINVAL`
/// for a path that is not valid or ends in `..`.
// port: src/basic/path-util.h path_extract_filename tested=settings_differential
// port: src/basic/path-util.c path_split_prefix_filename partial
pub(crate) fn extract_filename(p: &[u8]) -> (r: Result<(usize, usize), i32>)
    ensures
        r matches Ok((start, len)) ==> 1 <= len <= NAME_MAX && start + len <= p.len(),
{
    if p.len() == 0 {
        return Err(22);
    }
    match find_last_component(p, false) {
        Err(_) => Err(22),
        Ok(None) => Err(99),
        Ok(Some(range)) => {
            if !is_valid(p) {
                Err(22)
            } else {
                Ok(range)
            }
        },
    }
}

/// `is_device_path()`: the path is below `/dev/` or `/sys/`, with something
/// after the prefix. Nothing is resolved.
// port: src/basic/path-util.c is_device_path tested=name_differential
pub(crate) fn is_device_path(path: &[u8]) -> bool {
    let dev: [u8; 5] = [b'/', b'd', b'e', b'v', b'/'];
    let sys: [u8; 5] = [b'/', b's', b'y', b's', b'/'];
    // A path is below at most one of the two, so the order does not matter.
    match startswith_at(path, &dev) {
        Some(i) => i < path.len(),
        None => match startswith_at(path, &sys) {
            Some(i) => i < path.len(),
            None => false,
        },
    }
}

} // verus!

/// `path_startswith()`, giving the rest of `path`.
pub(crate) fn startswith<'a>(path: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    startswith_at(path, prefix).and_then(|i| path.get(i..))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn device_paths() {
        // The examples from upstream's comment on is_device_path().
        for p in ["/dev/sda", "/dev/sda/foo", "/sys/class", "/dev/..", "/sys/..", "/./dev/foo"] {
            assert!(is_device_path(p.as_bytes()), "{p}");
        }
        for p in ["/../dev/sda", "/dev", "/sys", "/usr/path", "/usr/../dev/sda", "/dev/", "dev/sda"] {
            assert!(!is_device_path(p.as_bytes()), "{p}");
        }
    }

    #[test]
    fn startswith_examples() {
        assert_eq!(startswith(b"/foo/bar", b"/foo"), Some(&b"bar"[..]));
        assert_eq!(startswith(b"//foo//bar/", b"/foo/"), Some(&b"bar/"[..]));
        assert_eq!(startswith(b"/foo", b"/foo"), Some(&b""[..]));
        assert_eq!(startswith(b"/foobar", b"/foo"), None);
        assert_eq!(startswith(b"foo/bar", b"/foo"), None);
    }

    #[test]
    fn simplify_matches_upstream_examples() {
        assert_eq!(simplify(b"///foo//./bar/."), b"/foo/bar");
        assert_eq!(simplify(b".//./foo//./bar/."), b"foo/bar");
        assert_eq!(simplify(b"/../foo/bar"), b"/foo/bar");
        assert_eq!(simplify(b"/../foo/bar/.."), b"/foo/bar/..");
        assert_eq!(simplify(b"./"), b".");
        assert_eq!(simplify(b"/"), b"/");
        assert_eq!(simplify(b"/.."), b"/");
    }

    #[test]
    fn normalized() {
        assert!(is_normalized(b"/foo/bar"));
        assert!(is_normalized(b"/foo/bar/"));
        assert!(!is_normalized(b"/foo/../bar"));
        assert!(!is_normalized(b"/foo//bar"));
        assert!(!is_normalized(b"."));
    }
}
