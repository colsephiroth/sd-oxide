# Properties of `lexer`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A line continues exactly when it ends in an odd number of backslashes | code only | `lexer::lemma_escaped` | `lexer::ends_escaped` | proved | not recorded |
| "Lines ending in a backslash are concatenated with the following line": not a line that ends in two backslashes | systemd.syntax(7), Introduction | | `lexer::ends_escaped` | contradicted | not recorded |
| A line read is a slice of the input without end-of-line bytes, and reading moves forward and stays inside the input | code only | `lexer::read_line`, `lexer::lemma_content_end`, `lexer::lemma_eol_end` | `lexer::read_line` | proved | not recorded |
| The key and the value of an assignment lie inside the line | code only | `lexer::scan` | `lexer::scan` | proved | not recorded |
| Empty lines are ignored — a whitespace-only logical line produces no entry or diagnostic and leaves the section unchanged (`parse_line`) — and a line counts as a comment exactly when its first non-whitespace byte is `#` or `;` (`is_comment`) | systemd.syntax(7), Introduction | `lexer::parse_line`, `lexer::is_comment` | `lexer::parse_line`, `lexer::is_comment` | proved | not recorded |
| No input byte is lost: reading splits the input, with no gap or overlap, into physical lines — each the content bytes up to its first end-of-line byte, then its end-of-line marker — and strictly advances, so every input byte is a content byte of exactly one line or part of exactly one line end | code only | `lexer::lemma_line_partition` | `lexer::read_line` | proved | not recorded |

Two rows were narrowed from their original wording, which the code and the
man page do not bear out in full:

- The first dropped "also between a continued line and its continuation" for
  *empty* lines. The man page's Introduction says only that a *comment* block
  between a continued line and its continuation is ignored; an empty line
  instead **ends** a continuation (input `A=1 \`, then a blank line, then
  `B=2` emits `A=1`; see the `blank_line_ends_continuation` test). That a
  comment line is inert between a continued line and its continuation — it
  leaves the continuation, entries, diagnostics and section unchanged,
  because `config_parse` tests `is_comment` before any continuation handling
  — is checked by a proof inside `lex_bytes`, but `lex_bytes` carries no
  `ensures`, so it is not cited as a prover above.
- The second was narrowed to the byte-conservation backbone actually proved:
  that reading tiles the whole input into physical-line content bytes and
  line-end bytes with nothing skipped or read twice. The finer split of a
  content byte into whitespace, a comment, a continuation backslash, an entry
  or a diagnostic is handled by the already-proved `strip` (`strip_spec`),
  `is_comment` (`is_comment_spec`), `ends_escaped` (`escaped_spec`) and `scan`
  (`scan_spec`) rows, not re-tracked byte by byte here.
