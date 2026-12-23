# Properties of `bytes`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| Two byte strings compare equal exactly when they have the same bytes | code only | `bytes::bytes_eq`, `bytes::tail_eq` | `bytes::bytes_eq`, `bytes::tail_eq` | proved | not recorded |
| Appending leaves what was there and adds exactly the given bytes, in order; a copy has the bytes of the original | code only | `bytes::append`, `bytes::push_range`, `bytes::to_vec` | `bytes::append`, `bytes::push_range`, `bytes::to_vec` | proved | not recorded |
| The first occurrence found is one: the byte is there, no earlier position holds it, and "none" means it is nowhere in the part searched | code only | `bytes::lemma_index` | `bytes::find_first` | proved | not recorded |
| The last occurrence found is one: the byte is there, no later position holds it, and "none" means it is nowhere in the part searched | code only | `bytes::lemma_rindex` | `bytes::find_last` | proved | not recorded |
| Two ranges compare equal exactly when they hold the same bytes | code only | `bytes::range_eq` | `bytes::range_eq` | proved | not recorded |
| A lookup in a table of words finds the first entry that is the word, and says "none" only when no entry is | code only | `bytes::find_word` | `bytes::find_word` | proved | not recorded |
| A list from which duplicates were removed has no string twice | code only | `bytes::uniq`, `bytes::lemma_uniq` | `bytes::uniq` | proved | not recorded |
| Removing duplicates keeps exactly the strings of the input: none lost, none added | code only | `bytes::lemma_uniq` | `bytes::uniq` | proved | not recorded |
| Removing duplicates never makes a list longer, and leaves a list without duplicates as it is | code only | `bytes::lemma_uniq_len` | `bytes::uniq` | proved | not recorded |
