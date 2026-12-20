// SPDX-License-Identifier: LGPL-2.1-or-later
//! The parts of systemd v263's `src/basic/path-util.c` that unit name path
//! escaping depends on. Paths are byte strings without NUL.

const NAME_MAX: usize = 255;
const PATH_MAX: usize = 4096;

/// `skip_slash_or_dot()`: index of the first byte at or after `i` that is not
/// part of a run of `/` and `./`.
fn skip_slash_or_dot(p: &[u8], mut i: usize) -> usize {
    while let Some(&c) = p.get(i) {
        if c == b'/' || (c == b'.' && p.get(i + 1) == Some(&b'/')) {
            i += 1;
        } else {
            break;
        }
    }
    i
}

enum Component {
    /// No more components. `next` is where upstream leaves the cursor.
    End { next: usize },
    Found { start: usize, len: usize, next: usize },
    Invalid,
}

/// `path_find_first_component()`.
fn find_first_component(p: &[u8], from: usize, accept_dot_dot: bool) -> Component {
    let first = skip_slash_or_dot(p, from);
    let rest = p.get(first..).unwrap_or_default();
    if rest.is_empty() {
        return Component::End { next: first };
    }
    if rest == b"." {
        return Component::End { next: first + 1 };
    }

    let len = rest.iter().position(|&c| c == b'/').unwrap_or(rest.len());
    if len > NAME_MAX {
        return Component::Invalid;
    }
    if !accept_dot_dot && rest.get(..len) == Some(b"..") {
        return Component::Invalid;
    }

    let mut next = skip_slash_or_dot(p, first + len);
    if p.get(next..) == Some(b".") {
        next += 1;
    }
    Component::Found { start: first, len, next }
}

/// `path_simplify()`: drop redundant slashes and `.` components. An absolute
/// path also loses leading `..` components.
pub(crate) fn simplify(path: &[u8]) -> Vec<u8> {
    if path.is_empty() {
        return Vec::new();
    }

    let absolute = path.first() == Some(&b'/');
    let mut out = Vec::with_capacity(path.len());
    if absolute {
        out.push(b'/');
    }
    let base = out.len();
    let mut beginning = true;
    let mut pos = base;

    loop {
        match find_first_component(path, pos, true) {
            Component::End { .. } => break,
            Component::Found { start, len, next } => {
                pos = next;
                let comp = path.get(start..start + len).unwrap_or_default();
                if absolute && beginning && comp == b".." {
                    continue;
                }
                beginning = false;
                if out.len() > base {
                    out.push(b'/');
                }
                out.extend_from_slice(comp);
            }
            Component::Invalid => {
                // Upstream refuses to simplify the rest and copies it as is.
                if out.len() > base {
                    out.push(b'/');
                }
                out.extend_from_slice(path.get(pos..).unwrap_or_default());
                return out;
            }
        }
    }

    if out.is_empty() {
        out.push(b'.');
    }
    out
}

/// `path_is_valid_full()`.
fn is_valid_full(p: &[u8], accept_dot_dot: bool) -> bool {
    if p.is_empty() {
        return false;
    }
    let mut pos = 0;
    loop {
        pos = match find_first_component(p, pos, accept_dot_dot) {
            Component::Invalid => return false,
            Component::End { next } | Component::Found { next, .. } => next,
        };
        if pos >= PATH_MAX {
            return false;
        }
        if pos >= p.len() {
            return true;
        }
    }
}

fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    haystack.windows(needle.len()).any(|w| w == needle)
}

/// `path_is_normalized()`.
pub(crate) fn is_normalized(p: &[u8]) -> bool {
    is_valid_full(p, false)
        && p != b"."
        && !p.starts_with(b"./")
        && !p.ends_with(b"/.")
        && !contains(p, b"/./")
        && !contains(p, b"//")
}

/// `path_startswith()`: the rest of `path` after the components of
/// `prefix`, or `None` when `prefix` doesn't match component by component.
/// Both must be absolute or both relative. The rest is empty when the two
/// are equivalent.
pub(crate) fn startswith<'a>(path: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    if (path.first() == Some(&b'/')) != (prefix.first() == Some(&b'/')) {
        return None;
    }
    let (mut pp, mut qp) = (0, 0);
    loop {
        let m = find_first_component(path, pp, true);
        let n = find_first_component(prefix, qp, true);
        match (m, n) {
            (Component::Invalid, _) | (_, Component::Invalid) => return None,
            (Component::Found { start, .. }, Component::End { .. }) => return path.get(start..),
            (Component::End { next }, Component::End { .. }) => return path.get(next..),
            (Component::End { .. }, Component::Found { .. }) => return None,
            (
                Component::Found { start: a, len: m, next: an },
                Component::Found { start: b, len: n, next: bn },
            ) => {
                if m != n || path.get(a..a + m) != prefix.get(b..b + n) {
                    return None;
                }
                (pp, qp) = (an, bn);
            }
        }
    }
}

/// `is_device_path()`: the path is below `/dev/` or `/sys/`, with something
/// after the prefix. Nothing is resolved.
pub(crate) fn is_device_path(path: &[u8]) -> bool {
    [b"/dev/", b"/sys/"]
        .into_iter()
        .find_map(|prefix| startswith(path, prefix))
        .is_some_and(|rest| !rest.is_empty())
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
