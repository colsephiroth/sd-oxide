# Properties of `escape`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| Unescaping an escaped string gives the string back, for every string without NUL ("fully reversible") | systemd.unit(5), String Escaping for Inclusion in Unit Names | `escape::lemma_roundtrip` | `escape::escape`, `escape::unescape` | proved | 2026-12-23 22:38Z a0f74479588f |
| Escaped output holds only ASCII letters, digits, `:`, `_`, `.`, `-` and `\` | systemd.unit(5), String Escaping | `escape::lemma_escape_charset`, `escape::path_escape` | `escape::escape`, `escape::path_escape`, `escape::path_escape_simplified` | proved | 2026-12-23 22:38Z 95e6d5099c37 |
| Escaped output holds no `/` ("any `/` character is replaced by `-`") | systemd.unit(5), String Escaping | `escape::lemma_escape_no_slash` | `escape::escape` | proved | 2026-12-23 22:38Z 9569b39ff5fc |
| Escaped output never starts with `.`, and starts with `-` only for input that starts with `/` | systemd.unit(5), String Escaping | `escape::lemma_escape_first` | `escape::escape` | proved | 2026-12-23 22:38Z c1a7ec6f7019 |
| Escaped output is at least as long as the input and at most four times as long | code only | `escape::lemma_escape_len` | `escape::escape` | proved | 2026-12-23 22:38Z 0cd88530fc99 |
| The escape of a string that is not empty is a valid unit name prefix ("map strings ... into valid unit names and their restricted character set") | systemd.unit(5), String Escaping | `name::lemma_escape_is_prefix` | `escape::escape` | proved | 2026-12-23 22:38Z 94f29570a85e |
| The same for the empty string: it escapes to the empty string, which no unit name can start with | systemd.unit(5), String Escaping | | `escape::escape` | contradicted | not recorded |
| Unescaping a path-escaped simplified path gives it back with one leading slash in place of its outer slashes ("leading, trailing or duplicate `/` characters are removed") | systemd.unit(5), String Escaping | `escape::lemma_path_roundtrip` | `escape::path_escape_simplified`, `escape::path_unescape` | proved | 2026-12-23 22:38Z fcdd2354017b |
| Path escaping is "fully reversible": not for a relative path (`foo/bar` comes back as `/foo/bar`), nor for the empty string (escapes to `-`, the root directory) | systemd.unit(5), String Escaping | | `escape::path_escape`, `escape::path_unescape` | contradicted | not recorded |
| The path round trip for a path that is not simplified yet, which needs a specification of `path_simplify()` | systemd.unit(5), String Escaping | | `escape::path_escape` | wanted | - |
