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

#[cfg(test)]
mod tests {
    use super::*;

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
