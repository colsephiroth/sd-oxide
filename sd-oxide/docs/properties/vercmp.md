# Properties of `vercmp`

The columns and the statuses are explained in [README.md](README.md).

`vercmp` (in `sd_verified`) is the port of `strverscmp_improved()` in
`src/fundamental/string-util.c`. Verus proves that it does not panic and
that it ends for any two strings. The order is tested with the table of
upstream's `test-string-util.c` and against v263 through
`ConditionVersion=` and `ConditionOSRelease=`
(`tests/condition_differential.rs` of `sd_unit_file`).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The result is -1, 0 or 1 | code only | `vercmp::strverscmp_improved` | `vercmp::strverscmp_improved` | proved | 2026-12-23 20:12Z 1b8cb8cf7289 |
| A string compares equal to itself, and swapping the two strings swaps the sign | code only | | `vercmp::strverscmp_improved` | wanted | - |
