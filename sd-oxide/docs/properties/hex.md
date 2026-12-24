# Properties of `hex`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A value below 16 is written as one of `0-9a-f` and reads back as itself | code only | `hex::lemma_hex_roundtrip` | `hex::hexchar`, `hex::unhexchar` | proved | 2026-12-23 18:00Z e1ec1df18a88 |
| Bytes in hexadecimal are two digits for each byte, the higher half first | code only | `hex::hexmem` | `hex::hexmem` | proved | 2026-12-23 18:00Z 3cdf55c5eccd |
