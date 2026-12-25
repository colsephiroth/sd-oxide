# Properties of `siphash`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The hash is SipHash-2-4 as its reference defines it: `spec_siphash24` models the reference's rounds, 8-byte little-endian blocks and final length byte, and the code returns it | code only | `siphash::siphash24_parts`, `siphash::siphash24`, `siphash::siphash24_string` | `siphash::siphash24_parts`, `siphash::siphash24`, `siphash::siphash24_string` | proved | not recorded |
