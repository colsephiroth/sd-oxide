# Properties of `byte_order`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The order of byte strings is total: two are equal in it only if they are the same, "less" one way is "greater" the other way, and it carries over from one pair to the next | code only | `byte_order::lemma_order_equal`, `byte_order::lemma_order_total` | `byte_order::compare` | proved | not recorded |
| A list of strings is said to be without duplicates exactly when no two of them are the same | code only | `byte_order::all_distinct` | `byte_order::all_distinct` | proved | not recorded |
