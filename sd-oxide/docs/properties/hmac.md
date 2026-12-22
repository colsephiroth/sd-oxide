# Properties of `hmac`

The columns and the statuses are explained in [README.md](README.md).

`hmac` (in `sd_verified`) is the port of `src/basic/hmac.c`. As for
`sha256`, Verus proves the absence of panics and nothing about the
value; the value is tested against RFC 4231 (cases 1 to 4, 6 and 7; case
5 is a truncated output) and upstream's `test-hmac.c`, and through
`sd_id128_get_app_specific()` against v263.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The result is HMAC-SHA256 of RFC 2104 and RFC 4231 | code only | | `hmac::hmac_sha256` | wanted | - |
