# Properties of `bytes`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| Two byte strings compare equal exactly when they have the same bytes | code only | `bytes::bytes_eq`, `bytes::tail_eq` | `bytes::bytes_eq`, `bytes::tail_eq` | proved | 2026-12-23 18:22Z 6fccd079f553 |
| Appending leaves what was there and adds exactly the given bytes, in order; a copy has the bytes of the original | code only | `bytes::append`, `bytes::push_range`, `bytes::to_vec` | `bytes::append`, `bytes::push_range`, `bytes::to_vec` | proved | 2026-12-23 18:22Z 3058351340c0 |
| The first occurrence found is one: the byte is there, no earlier position holds it, and "none" means it is nowhere in the part searched | code only | `bytes::lemma_index` | `bytes::find_first` | proved | 2026-12-23 18:22Z ff85231319eb |
| The last occurrence found is one: the byte is there, no later position holds it, and "none" means it is nowhere in the part searched | code only | `bytes::lemma_rindex` | `bytes::find_last` | proved | 2026-12-23 18:22Z fea0da256c34 |
| Two ranges compare equal exactly when they hold the same bytes (today: no panic) | code only | | `bytes::range_eq` | wanted | - |
| A lookup in a table of words finds the first entry that is the word, and says "none" only when no entry is | code only | `bytes::find_word` | `bytes::find_word` | proved | 2026-12-23 18:22Z e5736b46d881 |
| A list from which duplicates were removed has no string twice | code only | `bytes::uniq`, `bytes::lemma_uniq` | `bytes::uniq` | proved | 2026-12-23 18:22Z 39a06fa49c49 |
| Removing duplicates keeps exactly the strings of the input: none lost, none added | code only | `bytes::lemma_uniq` | `bytes::uniq` | proved | 2026-12-23 18:22Z b5d15947181f |
| Removing duplicates never makes a list longer, and leaves a list without duplicates as it is | code only | `bytes::lemma_uniq_len` | `bytes::uniq` | proved | 2026-12-23 18:22Z b8a9ca3ada6c |
