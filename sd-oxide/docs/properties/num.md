# Properties of `num`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| Where a number ends lies in the input at or after where reading began, and is that start when there are no digits; overflow is reported exactly when the digits spell more than 64 bits hold, and otherwise the value is what they spell | strtoull(3), Return value | `num::strtoull` | `num::strtoull` | proved | 2026-12-23 18:04Z d64bf8e4bb5b |
| The value of digits is never negative, and zeros in front do not change it | code only | `num::lemma_digits_value_nonneg`, `num::lemma_digits_value_leading_zero` | `num::strtoull` | proved | 2026-12-23 18:04Z 4f43c5115fab |
| What is read before the digits (white space, one sign, `0x`, `0`) is what glibc reads for systemd, which turns off the `0b` of C23 (`src/include/glibc/stdlib.h`) | strtoull(3), Description | | `num::strtoull` | wanted | - |
| A number that is written in a base from 2 to 36 reads back as itself: at least one digit, every one below the base, no zero in front other than for zero, and together they spell the number | code only | `num::lemma_digits_round_trip` | `num::push_number`, `num::number` | proved | 2026-12-23 18:04Z 4426db073a60 |
