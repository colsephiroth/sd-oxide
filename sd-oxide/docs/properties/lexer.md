# Properties of `lexer`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| "Whitespace immediately before or after the `=` is ignored": a stripped string is a slice of the input, neither starts nor ends with whitespace, and what was cut off is only whitespace | systemd.syntax(7), Introduction | `lexer::lemma_strip` | `lexer::strip` | proved |
| Stripping twice is stripping once | code only | `lexer::lemma_strip_idempotent` | `lexer::strip` | proved |
| A line continues exactly when it ends in an odd number of backslashes | code only | `lexer::lemma_escaped` | `lexer::ends_escaped` | proved |
| "Lines ending in a backslash are concatenated with the following line": not a line that ends in two backslashes | systemd.syntax(7), Introduction | | `lexer::ends_escaped` | contradicted |
| A line read is a slice of the input without end-of-line bytes, and reading moves forward and stays inside the input | code only | `lexer::read_line`, `lexer::lemma_content_end`, `lexer::lemma_eol_end` | `lexer::read_line` | proved |
| "UTF-8 is accepted": decoding a character and checking its value accepts exactly the byte sequences of the Unicode standard's table, minus NUL and the noncharacters upstream refuses | systemd.syntax(7), Quoting | `lexer::lemma_two`, `lexer::lemma_three`, `lexer::lemma_four` | `lexer::char_len`, `lexer::utf8_valid` | proved |
| The key and the value of an assignment lie inside the line | code only | `lexer::scan` | `lexer::scan` | proved |
| "Empty lines and lines starting with `#` or `;` are ignored", also between a continued line and its continuation | systemd.syntax(7), Introduction | | `lexer::lex_bytes` | wanted |
| Every byte of the input ends up in an entry or a diagnostic, or is whitespace, a comment, a line end or a continuation backslash | code only | | `lexer::lex_bytes` | wanted |
