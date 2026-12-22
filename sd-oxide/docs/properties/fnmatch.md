# Properties of `fnmatch`

The columns and the statuses are explained in [README.md](README.md).

`fnmatch` (in `sd_verified`) is the port of glibc 2.39's `fnmatch()`
(`posix/fnmatch_loop.c`) for bytes in the "C" locale, without flags or
with `FNM_CASEFOLD`: what v263 calls for the patterns of conditions.
Verus proves that it does not panic and that it ends, for any pattern and
string; glibc's function is recursive with loops inside, so that it ends
is not obvious. What is matched is compared with glibc through
`systemd-analyze condition` (`tests/condition_differential.rs` of
`sd_unit_file`).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A pattern without `*`, `?`, `[` and `\` matches exactly itself | fnmatch(3) | | `fnmatch::fnmatch` | wanted | - |
| `*` alone matches every string | fnmatch(3) | | `fnmatch::fnmatch` | wanted | - |
