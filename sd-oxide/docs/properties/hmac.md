# Properties of `hmac`

The columns and the statuses are explained in [README.md](README.md).

`hmac` (in `sd_verified`) is the port of `src/basic/hmac.c`. Verus proves
the absence of panics and, building on the SHA-256 specification of
`sha256` (`fips_digest`), that the value is HMAC-SHA256 as RFC 2104 and
FIPS 198 define it. The value is also tested against RFC 4231 (cases 1 to
4, 6 and 7; case 5 is a truncated output) and upstream's `test-hmac.c`,
and through `sd_id128_get_app_specific()` against v263.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The result is HMAC-SHA256 of RFC 2104 and FIPS 198: `H((K0 ^ opad) ‖ H((K0 ^ ipad) ‖ m))`, block size 64, `K0` the key zero-padded to a block (or its SHA-256 so padded when longer), `ipad`=`0x36` and `opad`=`0x5c` | RFC 2104, FIPS 198 | `hmac::hmac_sha256` | `hmac::hmac_sha256` | proved | not recorded |
