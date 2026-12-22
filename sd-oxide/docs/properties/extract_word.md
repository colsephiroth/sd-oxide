# Properties of `extract_word`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The C `extract_first_word()` returns what `words::extract_spec()` says for the string at `*p`: 0 and `*ret = NULL` after the last word or for `*p == NULL`, 1 and the whole word, `-EINVAL` for a syntax error; on any error `*ret` is left as it was | code only | `extract_word::ret_word` | `extract_word::ret_word` | proved | not recorded |
| The cursor `*p` ends where `extract_spec()` says: at the next word, at NULL after the last one, at the invalid character after a syntax error, and unmoved when the word cannot be returned | code only | | | wanted | - |
