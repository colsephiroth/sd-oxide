# Properties of `utf8`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "UTF-8 is accepted": decoding a character and checking its value accepts exactly the byte sequences of the Unicode standard's table, minus NUL and the noncharacters upstream refuses | systemd.syntax(7), Quoting | `utf8::lemma_two`, `utf8::lemma_three`, `utf8::lemma_four` | `utf8::char_len`, `utf8::utf8_valid` | proved | 2026-12-23 18:42Z 8201dd83caff |
| What is accepted as UTF-8 has no NUL in it | code only | `utf8::lemma_utf8_no_nul` | `utf8::utf8_valid` | proved | 2026-12-23 18:42Z 3c97944ae1b3 |
| A code point is written as one to four bytes, by its size, and nothing is written for a number of more than 21 bits | code only | `utf8::lemma_utf8_len` | `utf8::push_utf8` | proved | 2026-12-23 18:42Z 838bea750a61 |
| What is written for a valid code point is valid UTF-8 and decodes to it again | code only | | `utf8::push_utf8`, `utf8::utf8_valid` | wanted | - |
