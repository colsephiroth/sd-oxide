# Properties of `lexer`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A line continues exactly when it ends in an odd number of backslashes | code only | `lexer::lemma_escaped` | `lexer::ends_escaped` | proved | 2026-12-24 00:17Z 64342b48af46 |
| "Lines ending in a backslash are concatenated with the following line": not a line that ends in two backslashes | systemd.syntax(7), Introduction | | `lexer::ends_escaped` | contradicted | not recorded |
| A line read is a slice of the input without end-of-line bytes, and reading moves forward and stays inside the input | code only | `lexer::read_line`, `lexer::lemma_content_end`, `lexer::lemma_eol_end` | `lexer::read_line` | proved | 2026-12-24 00:17Z 556bde857ff4 |
| The key and the value of an assignment lie inside the line | code only | `lexer::scan` | `lexer::scan` | proved | 2026-12-24 00:17Z 01b1ed47cf8f |
| "Empty lines and lines starting with `#` or `;` are ignored", also between a continued line and its continuation | systemd.syntax(7), Introduction | | `lexer::lex_bytes` | wanted | - |
| Every byte of the input ends up in an entry or a diagnostic, or is whitespace, a comment, a line end or a continuation backslash | code only | | `lexer::lex_bytes` | wanted | - |
