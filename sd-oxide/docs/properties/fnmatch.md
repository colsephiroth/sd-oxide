# Properties of `fnmatch`

The columns and the statuses are explained in [README.md](README.md).

`fnmatch` (in `sd_verified`) is the port of glibc 2.39's `fnmatch()`
(`posix/fnmatch_loop.c`) for bytes in the "C" locale, without flags or
with `FNM_CASEFOLD`: what v263 calls for the patterns of conditions.
Verus proves that it does not panic and that it ends, for any pattern and
string; glibc's function is recursive with loops inside, so that it ends
is not obvious. The two rows below are proved in Verus directly about
`fnmatch`'s boolean result (they sit in its own `ensures` clause); what is
matched in general is compared with glibc through `systemd-analyze
condition` (`tests/condition_differential.rs` of `sd_unit_file`).

The first row is reworded from "a pattern without `*`, `?`, `[` and `\`
matches exactly itself": that is false under `FNM_CASEFOLD`, where the
pattern `A` also matches the string `a`, so it holds as "matches itself"
only with folding off. It is proved as the folding-aware iff below, over a
pattern that is also free of NUL (a NUL would end the pattern early) and a
string free of NUL (`fnmatch` matches only up to the string's first NUL).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A pattern of only ordinary bytes (no `*`, `?`, `[`, `\` or NUL), matched against a string without NUL, matches it exactly when the two are equal byte for byte after folding each (so, with folding off, exactly when the string is the pattern itself) | fnmatch(3) | `fnmatch::fnmatch` | `fnmatch::fnmatch` | proved | not recorded |
| `*` alone matches every string (of at most `MAX_LEN` bytes) | fnmatch(3) | `fnmatch::fnmatch` | `fnmatch::fnmatch` | proved | not recorded |
