// SPDX-License-Identifier: LGPL-2.1-or-later
//! Levenshtein distance and the "did you mean" closest-match search, as
//! systemd's CLI tools use them when a verb or option is not recognized.

/// Optimal string alignment ("restricted Damerau-Levenshtein") distance
/// between two byte strings.
///
/// This is a faithful port of upstream's `strlevenshtein()`: the same DP
/// with substitution, adjacent transposition ("swap"), deletion and
/// insertion, inspired by the Linux kernel's implementation. Returns the
/// distance, or `None` for the one error upstream can return here, an input
/// longer than `isize::MAX` (which cannot happen for our in-memory argv, but
/// is modelled so the caller behaves as `strv_find_closest_by_levenshtein()`
/// does when `strlevenshtein()` fails).
// port: src/basic/string-util.c strlevenshtein tested=systemctl_parse_differential
pub fn strlevenshtein(x: &[u8], y: &[u8]) -> Option<usize> {
    if x == y {
        return Some(0);
    }
    let (xl, yl) = (x.len(), y.len());
    if xl > isize::MAX as usize || yl > isize::MAX as usize {
        return None;
    }
    if xl == 0 {
        return Some(yl);
    }
    if yl == 0 {
        return Some(xl);
    }

    // Three rolling rows of length yl + 1, as upstream (t0, t1, t2).
    let mut t0 = vec![0usize; yl + 1];
    let mut t1: Vec<usize> = (0..=yl).collect();
    let mut t2 = vec![0usize; yl + 1];

    for i in 0..xl {
        let xi = x.get(i).copied().unwrap_or(0);
        let xi_prev = if i > 0 { x.get(i - 1).copied().unwrap_or(0) } else { 0 };
        if let Some(c) = t2.get_mut(0) {
            *c = i + 1;
        }
        for j in 0..yl {
            let yj = y.get(j).copied().unwrap_or(0);
            let yj_prev = if j > 0 { y.get(j - 1).copied().unwrap_or(0) } else { 0 };

            // Substitution.
            let sub = t1.get(j).copied().unwrap_or(0) + usize::from(xi != yj);
            let mut best = sub;

            // Swap (adjacent transposition).
            if i > 0 && j > 0 && xi_prev == yj && xi == yj_prev {
                let swap = t0.get(j - 1).copied().unwrap_or(0) + 1;
                if best > swap {
                    best = swap;
                }
            }

            // Deletion.
            let del = t1.get(j + 1).copied().unwrap_or(0) + 1;
            if best > del {
                best = del;
            }

            // Insertion.
            let ins = t2.get(j).copied().unwrap_or(0) + 1;
            if best > ins {
                best = ins;
            }

            if let Some(c) = t2.get_mut(j + 1) {
                *c = best;
            }
        }

        // Rotate: t0 <- t1 <- t2 <- t0.
        std::mem::swap(&mut t0, &mut t1);
        std::mem::swap(&mut t1, &mut t2);
    }

    t1.get(yl).copied()
}

/// Among `candidates`, the one that best matches `name`: first the prefix
/// match with the shortest remaining tail, else, failing that, the nearest by
/// Levenshtein distance (at most 5). Ties keep the earlier candidate, exactly
/// as upstream's strict `<` comparisons do. Returns the index into
/// `candidates`, or `None` if nothing is close enough.
// port: src/basic/strv.c strv_find_closest tested=systemctl_parse_differential
pub fn strv_find_closest(candidates: &[&[u8]], name: &[u8]) -> Option<usize> {
    if let Some(i) = find_closest_prefix(candidates, name) {
        return Some(i);
    }
    find_closest_by_levenshtein(candidates, name)
}

// port: src/basic/strv.c strv_find_closest_prefix
fn find_closest_prefix(candidates: &[&[u8]], name: &[u8]) -> Option<usize> {
    let mut best_distance = usize::MAX;
    let mut best = None;
    for (i, s) in candidates.iter().enumerate() {
        let Some(tail) = s.strip_prefix(name) else {
            continue;
        };
        let n = tail.len();
        if n < best_distance {
            best_distance = n;
            best = Some(i);
        }
    }
    best
}

// port: src/basic/strv.c strv_find_closest_by_levenshtein
fn find_closest_by_levenshtein(candidates: &[&[u8]], name: &[u8]) -> Option<usize> {
    let mut best_distance = usize::MAX;
    let mut best = None;
    for (i, s) in candidates.iter().enumerate() {
        let Some(distance) = strlevenshtein(s, name) else {
            // Upstream logs and returns NULL (no suggestion) on failure.
            return None;
        };
        if distance > 5 {
            continue;
        }
        if distance < best_distance {
            best_distance = distance;
            best = Some(i);
        }
    }
    best
}
