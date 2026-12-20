# Independent properties

What Verus proves about the code beyond "it does not panic" and beyond "it
returns what a specification written next to it, step for step, returns".
A property here says something a reader can judge without reading the
code: a round trip, a bound, "sorted and nothing lost". The best ones are
promises of upstream's documentation.

`tools/progress.py --check` reads the tables; names are paths in the
`sd_unit_file` crate.

- **Source**: the v263 man page and section the statement comes from, or
  `code only` when the documentation is silent.
- **Proved by**: a lemma (`proof fn`), or the function itself when the
  property is in its own `ensures` clause.
- **Covers**: the executable functions the property is about.
- **Status**: `proved`; `stated` (written in the code, proof incomplete);
  `wanted` (not written yet); `contradicted` (documented, but v263's code
  does something else, and we follow the code: see
  `docs/upstream-issues.md`).

A row counts as proved only if everything under "proved by" is checked by
Verus without `assume`, `admit` or an external body, and each function
under "covers" either is listed under "proved by" or has a postcondition
built on a spec fn the lemma talks about. That link ties a lemma about a
specification to the code: `escape()` returns `escape_spec()`, and the
lemma is about `escape_spec()`. The functions covered by a proved row make
up the "independent property" level of the verified number.

## escape

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| Unescaping an escaped string gives the string back, for every string without NUL ("fully reversible") | systemd.unit(5), String Escaping for Inclusion in Unit Names | `escape::lemma_roundtrip` | `escape::escape`, `escape::unescape` | proved |
| Escaped output holds only ASCII letters, digits, `:`, `_`, `.`, `-` and `\` | systemd.unit(5), String Escaping | `escape::lemma_escape_charset`, `escape::path_escape` | `escape::escape`, `escape::path_escape`, `escape::path_escape_simplified` | proved |
| Escaped output holds no `/` ("any `/` character is replaced by `-`") | systemd.unit(5), String Escaping | `escape::lemma_escape_no_slash` | `escape::escape` | proved |
| Escaped output never starts with `.`, and starts with `-` only for input that starts with `/` | systemd.unit(5), String Escaping | `escape::lemma_escape_first` | `escape::escape` | proved |
| Escaped output is at least as long as the input and at most four times as long | code only | `escape::lemma_escape_len` | `escape::escape` | proved |
| The escape of a string that is not empty is a valid unit name prefix ("map strings ... into valid unit names and their restricted character set") | systemd.unit(5), String Escaping | `name::lemma_escape_is_prefix` | `escape::escape` | proved |
| The same for the empty string: it escapes to the empty string, which no unit name can start with | systemd.unit(5), String Escaping | | `escape::escape` | contradicted |
| Unescaping a path-escaped simplified path gives it back with one leading slash in place of its outer slashes ("leading, trailing or duplicate `/` characters are removed") | systemd.unit(5), String Escaping | `escape::lemma_path_roundtrip` | `escape::path_escape_simplified`, `escape::path_unescape` | proved |
| Path escaping is "fully reversible": not for a relative path (`foo/bar` comes back as `/foo/bar`), nor for the empty string (escapes to `-`, the root directory) | systemd.unit(5), String Escaping | | `escape::path_escape`, `escape::path_unescape` | contradicted |
| The path round trip for a path that is not simplified yet, which needs a specification of `path_simplify()` | systemd.unit(5), String Escaping | | `escape::path_escape` | wanted |

## path

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A component that is found lies inside the path and is 1 to 255 bytes long | code only | `path::find_first_component` | `path::find_first_component` | proved |
| Simplifying twice is simplifying once; the result has no `//`, no `/./` and no trailing slash | code only | | `path::simplify` | wanted |
| A path that passes `path_is_normalized()` is unchanged by simplifying | code only | | `path::is_normalized`, `path::simplify` | wanted |
| A path starts with itself, and with each of its prefixes that ends at a component boundary | code only | | `path::startswith_at` | wanted |

## resolve

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| The search path has no directory twice | code only | `resolve::search_path`, `resolve::lemma_uniq` | `resolve::search_path`, `resolve::uniq` | proved |
| Removing duplicates keeps exactly the entries of the input: none lost, none added | code only | `resolve::lemma_uniq` | `resolve::uniq` | proved |
| Removing duplicates never makes a list longer, and leaves a list without duplicates as it is | code only | `resolve::lemma_uniq_len` | `resolve::uniq` | proved |
| Drop-ins "are applied in lexicographic order, regardless of which of the directories they reside in": strictly ascending by file name, each from the first directory that has its name, no listed name lost | systemd.unit(5), Description | `resolve::merge_dropins` | `resolve::merge_dropins` | proved |
| The order used for that is a strict order: nothing is before itself, and it is transitive | code only | `resolve::compare`, `resolve::lemma_lex_irreflexive`, `resolve::lemma_lex_transitive` | `resolve::compare` | proved |
| Looking a name up never ends on an alias entry | code only | `resolve::ids_get`, `resolve::fragment`, `resolve::find_fragment` | `resolve::ids_get`, `resolve::fragment`, `resolve::find_fragment` | proved |
| Every directory of the search path is absolute | code only | | `resolve::search_path` | wanted |
| For `foo-bar-baz.service` the drop-in directories are those of the name itself, `foo-bar-.service` and `foo-.service`, in that order, then those of the template for an instance | systemd.unit(5), Description | | `resolve::dropin_names` | wanted |
| An alias has the type of its target, and an instance can only alias an instance of the same template name or a template | systemd.unit(5), Description | | `resolve::validate_alias` | wanted |

## name

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A name is valid exactly when it is a prefix of one or more of the valid characters, then for templates and instances `@` and the instance, then a dot and one of the eleven types, and is at most 255 bytes long; its kind and parts are the grammar's | systemd.unit(5), Description | `name::lemma_grammar_plain`, `name::lemma_grammar_at`, `name::lemma_grammar_complete` | `resolve::parse`, `name::classify`, `name::is_valid_bytes` | proved |
| An instance name may hold further `@` characters: `a@b@c.service` is the instance `b@c` of `a@.service` | code only | `name::lemma_grammar_at` | `resolve::parse` | proved |
| Building a name from valid parts fails exactly when it would be 256 bytes or longer | systemd.unit(5), Description | `name::lemma_build` | `name::build_bytes` | proved |
| Taking a built name apart gives back the prefix, the instance and the suffix it was built from | code only | `name::lemma_build_parts` | `name::build_bytes`, `name::prefix_end`, `name::instance_range`, `name::type_of_name` | proved |
| Putting an instance name's own instance back into it changes nothing | code only | `name::lemma_replace_own_instance` | `name::replace_instance_bytes`, `name::instance_range` | proved |
| "The name of the full unit is formed by inserting the instance name between `@` and the unit type suffix": the template of an instance name is a template, and with the instance put in it is the name again | systemd.unit(5), Description | `name::lemma_template_instance` | `name::template_bytes`, `name::replace_instance_bytes`, `name::instance_range` | proved |
| Without globs, every name mangling returns is a valid unit name | code only | `name::mangle_bytes` | `name::mangle_bytes` | proved |
| A name made from a path, and a shortened long name, is a valid plain name (a valid instance for the instance variant) | code only | `name::hash_long_bytes`, `name::from_path_bytes`, `name::from_path_instance_bytes`, `name::mangle_path` | `name::hash_long_bytes`, `name::from_path_bytes`, `name::from_path_instance_bytes`, `name::mangle_path` | proved |
| Mangling a valid name gives it back unchanged | code only | | `name::mangle_bytes` | wanted |
| A shortened long name is recognised as hashed | code only | | `name::hash_long_with`, `name::is_hashed_bytes` | wanted |
| The parent of a slice's subslice is the slice | systemd.slice(5), Description | | `name::slice_build_subslice_bytes`, `name::slice_build_parent_bytes` | wanted |
| Turning a path into a name and back gives the simplified path | systemd.unit(5), String Escaping | | `name::from_path_bytes`, `name::to_path_bytes` | wanted |

## words

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| The cursor is left inside the input, each error can only come up under the flags that allow it, and with `RELAX` and `UNESCAPE_RELAX` nothing fails | code only | `words::lemma_extract` | `words::extract` | proved |
| Outside quotes, bytes that are not NUL, separators, or quotes and backslashes with a meaning are copied to the word unchanged | code only | `words::lemma_plain_run`, `words::lemma_plain_word` | `words::extract` | proved |
| A decoded escape sequence is at least one byte long and lies inside the input | code only | `words::lemma_cunescape_len` | `words::cunescape_one` | proved |
| "The opening quote may appear only at the beginning or after whitespace that is not quoted, and the closing quote must be followed by whitespace or the end of line": `a"b c"d` is the one word `ab cd` | systemd.syntax(7), Quoting | | `words::extract` | contradicted |
| "Quotes themselves are removed" and everything up to the matching quote is one item | systemd.syntax(7), Quoting | | `words::extract` | wanted |
| Only the escapes of the table are decoded, each to the value the table gives | systemd.syntax(7), Quoting | | `words::cunescape_one` | wanted |
| A word is never longer than the input it was cut from | code only | | `words::extract` | wanted |
| Without quoting flags and `RETAIN_SEPARATORS`, no word of a split holds a separator | code only | | `words::split` | wanted |
| Splitting words joined by one separator gives the words back, for words without separators, quotes and backslashes | code only | | `words::split` | wanted |

## lexer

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

## specifier

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| `%%` stands for a single percent sign: expanding a string with every `%` doubled gives the string back, whatever the table and the facts, if it fits the limit | systemd.unit(5), Specifiers | `specifier::lemma_escape_roundtrip` | `specifier::escape`, `specifier::printf` | proved |
| A successful expansion is never longer than the limit | code only | `specifier::lemma_printf_len` | `specifier::printf` | proved |
| A string without `%` expands to itself | systemd.unit(5), Specifiers | | `specifier::printf` | wanted |
| An expansion depends only on the facts its specifiers name | code only | | `specifier::printf`, `specifier::lookup` | wanted |
| Each specifier of the table in the man page is known to the unit table, and no other | systemd.unit(5), Specifiers | | `specifier::lookup` | wanted |

## siphash

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| The hash is SipHash-2-4 as its reference defines it (today: the reference vectors in a unit test) | code only | | `siphash::siphash24_parts` | wanted |

## env_file

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| No key is empty or holds `=`, whitespace or a line end | os-release(5), Description | | `env_file::parse` | wanted |
| A file of plain `KEY=value` lines gives exactly those pairs, in order | os-release(5), Description | | `env_file::parse` | wanted |

## parse

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A boolean that is taken is one to five bytes long: nothing around the word is skipped or trimmed | systemd.syntax(7), Introduction | `parse::lemma_boolean_length` | `parse::parse_boolean` | proved |
| A boolean that is taken starts with one of `1 0 y n t f o` in either case, and no word that means yes starts like one that means no (`on` and `off` share their `o`) | systemd.syntax(7), Introduction | `parse::lemma_boolean_first_byte` | `parse::parse_boolean` | proved |
| ASCII case never matters to a boolean | code only | `parse::lemma_boolean_case` | `parse::parse_boolean` | proved |
| "Boolean arguments ... can be written in various formats": the page names `1`, `yes`, `true`, `on` and `0`, `no`, `false`, `off`; the code also takes `y`, `t`, `n`, `f`, in any case (`RemainAfterExit=T`) | systemd.syntax(7), Introduction | | `parse::parse_boolean` | contradicted |
| "All specified time values are meant to be added up": each further term can only raise a time span, and the sum stays below infinity, so nothing wraps around | systemd.time(7), Parsing Time Spans | `parse::lemma_terms_bounds` | `parse::parse_time` | proved |
| A time span is at most 64 bits wide, and it is infinity only if it starts with the word `infinity` | code only | `parse::lemma_time_infinity` | `parse::parse_time` | proved |
| "A stand-alone number specifies a time in seconds": digits alone are that number times the unit, or `-ERANGE` if that is above `INT64_MAX` or does not fit | systemd.syntax(7), Introduction | `parse::lemma_time_plain_number` | `parse::parse_time` | proved |
| The syntax of "Parsing Time Spans" is all there is: the code also takes decimal fractions (`RestartSec=1.5h`) and `µs` with U+00B5, and refuses 2^63 microseconds and more | systemd.time(7), Parsing Time Spans | | `parse::parse_time` | contradicted |
| A time span of several terms, or with a fraction, is the sum of its terms' values, stated without `terms_spec()` | systemd.time(7), Parsing Time Spans | | `parse::parse_time` | wanted |
| A longer time span is not a shorter time: adding a term never lowers the result (follows from the bounds for one call, not stated for two inputs) | code only | | `parse::parse_time` | wanted |
| What `format_timespan()` prints, `parse_time()` reads back as the same number | systemd.time(7), Description | | `parse::parse_time` | wanted |
| "If the value is suffixed with K, M, G or T, the specified memory size is parsed as Kilobytes, Megabytes, Gigabytes, or Terabytes (with the base 1024)": digits with one suffix, or none, are the number times the suffix's factor, or `-ERANGE` exactly when that does not fit 64 bits | systemd.resource-control(5), MemoryMin= | `parse::lemma_size_plain` | `parse::parse_size` | proved |
| K, M, G and T are the suffixes of a memory size: the code also takes `P`, `E` and `B`, fractions (`MemoryLow=1.5G`) and sums whose suffixes fall (`1G 512M`, not `512M 1G`) | systemd.resource-control(5), MemoryMin= | | `parse::parse_size` | contradicted |
| A size with a fraction or a sign is the number it reads as (upstream's arithmetic wraps there, and the value of a fraction is floating point outside the proofs) | code only | | `parse::parse_size` | wanted |
| Of a command's first word only prefix characters are taken, at most six and one for each prefix set; `+`, `!` and `!!` exclude each other; what is left starts with no prefix that could still be taken | systemd.service(5), Special executable prefixes | `parse::lemma_exec_prefix` | `parse::exec_prefix` | proved |
| The prefixes of a state, written out and followed by a path, are read back as that state | code only | `parse::lemma_exec_prefix_round_trip` | `parse::exec_prefix` | proved |
| `@`, `\|`, `-`, `:` and one of `+`/`!` "may be used together and they can appear in any order", with the same result | systemd.service(5), Special executable prefixes | | `parse::exec_prefix` | wanted |
| The parameter of a condition starts inside the value, after at most a `\|` and then a `!` | systemd.unit(5), Conditions and Asserts | `parse::lemma_condition_prefix` | `parse::condition_prefix` | proved |
| A command separator is only found where the bytes `;` or `\;` are | systemd.service(5), Command lines | `parse::lemma_exec_separator` | `parse::exec_separator` | proved |
| `safe_atou()`, `safe_atoi()` and `parse_mode()` return the number their digits spell (today: no panic, and a result within the bounds given) | code only | | `parse::safe_atou`, `parse::safe_atoi`, `parse::parse_mode` | wanted |

## command

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| "The first item becomes the command to execute, and the subsequent items the arguments": every command of a line has an `argv[0]`; a command has at most three arguments more than the value has bytes and a line one command more; a line that ended badly was logged about | systemd.service(5), Command lines | `command::parse_exec` | `command::parse_exec` | proved |
| No argument holds a NUL byte | code only | | `command::parse_exec` | wanted |
| The path of a command is not empty | systemd.service(5), Command lines | | `command::parse_exec` | wanted |
| The loops end because each word takes at least a byte (today they are given a budget of one round per byte) | code only | | `command::parse_exec` | wanted |
