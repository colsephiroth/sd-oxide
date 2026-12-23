# Properties of `words`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The cursor is left inside the input, each error can only come up under the flags that allow it, and with `RELAX` and `UNESCAPE_RELAX` nothing fails | code only | `words::lemma_extract` | `words::extract` | proved | not recorded |
| Outside quotes, bytes that are not NUL, separators, or quotes and backslashes with a meaning are copied to the word unchanged | code only | `words::lemma_plain_run`, `words::lemma_plain_word` | `words::extract` | proved | not recorded |
| A decoded escape sequence is at least one byte long and lies inside the input | code only | `words::lemma_cunescape_len` | `words::cunescape_one` | proved | not recorded |
| "The opening quote may appear only at the beginning or after whitespace that is not quoted, and the closing quote must be followed by whitespace or the end of line": `a"b c"d` is the one word `ab cd` | systemd.syntax(7), Quoting | | `words::extract` | contradicted | not recorded |
| "Quotes themselves are removed" and everything up to the matching quote is one item | systemd.syntax(7), Quoting | | `words::extract` | wanted | - |
| Only the escapes of the table are decoded, each to the value the table gives | systemd.syntax(7), Quoting | | `words::cunescape_one` | wanted | - |
| A word is never longer than the input it was cut from | code only | `words::lemma_word_len_input` | `words::extract` | proved | not recorded |
| Without quoting flags and `RETAIN_SEPARATORS`, no word of a split holds a separator | code only | | `words::split` | wanted | - |
| Splitting words joined by one separator gives the words back, for words without separators, quotes and backslashes | code only | | `words::split` | wanted | - |
| Taking the words one after the other comes to an end: a call that gives a word moves the cursor, unless `RETAIN_SEPARATORS` leaves it on a separator | code only | `words::lemma_extract_moves` | `words::extract` | proved | not recorded |
