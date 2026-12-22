# Properties of `json`

The columns and the statuses are explained in [README.md](README.md).
"RFC 8259" is The JavaScript Object Notation (JSON) Data Interchange
Format; sd-json's man pages leave the grammar to it.

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| "All Unicode characters may be placed within the quotation marks, except for the characters that MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000 through U+001F)": a string is written without any byte below 0x20, and what was written before it is left alone | RFC 8259, section 7 | `json::format_string` | `json::format_string` | proved |
| A string, a number or any other token that is accepted ends after where it began and within the text, so reading a text takes at most as many steps as it has bytes | code only | `json::parse_string`, `json::scan_number`, `json::tokenize` | `json::parse_string`, `json::scan_number`, `json::tokenize` | proved |
| Four hex digits after `\u` that are accepted lie within the text and are not `0000` | code only | `json::unhex_ucs2` | `json::unhex_ucs2` | proved |
| A string that is accepted is valid UTF-8 and has no NUL in it | code only | | `json::parse_string` | wanted |
| A string without a DEL that is written and read again is the same string | code only | | `json::format_string`, `json::parse_string` | wanted |
| What is written can be read: a string with a DEL (0x7f) in it is written with the DEL raw, and a raw DEL is refused when read | RFC 8259, section 7 | | `json::format_string`, `json::parse_string` | contradicted |
| "Any character may be escaped": `\u0000` is refused, since the string is handed on as a C string | RFC 8259, section 7 | | `json::parse_string` | contradicted |
