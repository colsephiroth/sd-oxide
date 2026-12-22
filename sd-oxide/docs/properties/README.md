# Independent properties

What Verus proves about the code beyond "it does not panic" and beyond "it
returns what a specification written next to it, step for step, returns".
A property here says something a reader can judge without reading the
code: a round trip, a bound, "sorted and nothing lost". The best ones are
promises of upstream's documentation.

There is one file per Rust module, named after it, each with one table:
the modules of `sd_unit_file`, those of `sd_verified`, the crate of
shared primitives (`ascii`, `bytes`, `hex`, `num`, `utf8`, and for the
library `sha256`, `hmac`, `id128`, `bus_signature`, `bus_names`,
`bus_wire`), those of `sd_oxide_ffi`, the C
interface (`cmem`, `extract_word`, `unit_name`), and those of
`libsystemd`, the public library (`daemon`, `bus_message`, `cabi`,
`sys`). No two crates
have a module of the same name. `tools/progress.py --check` reads the
tables; names in them are paths in the crate that has the module, or start
with a crate's name.

- **Property**: the statement, in plain words.
- **Source**: the v263 man page and section the statement comes from, or
  `code only` when the documentation is silent. For sd-bus the man pages
  leave the wire format and the grammar of names to the D-Bus
  Specification, so its section is the source ("D-Bus, Type System").
- **Proved by**: a lemma (`proof fn`), or the function itself when the
  property is in its own `ensures` clause.
- **Covers**: the executable functions the property is about.
- **Status**:
  - `proved`;
  - `stated`: written in the code, proof incomplete;
  - `wanted`: not written yet;
  - `contradicted`: documented, but v263's code does something else, and
    we follow the code (see `docs/upstream-issues.md`);
  - `trusted`: the contract of a function Verus does not look into
    (`external_body`): floating point, and the primitives of the C
    interfaces in `cmem`, `cabi` and `sys`, each around one `unsafe` operation. Nothing is proved; the row is there so that what the proofs
    lean on is listed.

A row counts as proved only if everything under "proved by" is checked by
Verus without `assume`, `admit` or an external body, and each function
under "covers" either is listed under "proved by" or has a postcondition
built on a spec fn the lemma talks about. That link ties a lemma about a
specification to the code: `escape()` returns `escape_spec()`, and the
lemma is about `escape_spec()`. The functions covered by a proved row make
up the "independent property" level of the verified number. A trusted row
covers nothing.

The index is written by `tools/progress.py --write`, and `--check` fails
when it no longer matches the tables.

<!-- index: written by tools/progress.py --write -->
| Module | proved | stated | wanted | contradicted | trusted |
|---|---|---|---|---|---|
| [ascii](ascii.md) | 4 | 0 | 1 | 0 | 0 |
| [bus_message](bus_message.md) | 10 | 0 | 3 | 6 | 0 |
| [bus_names](bus_names.md) | 5 | 0 | 0 | 2 | 0 |
| [bus_signature](bus_signature.md) | 6 | 0 | 0 | 2 | 0 |
| [bus_wire](bus_wire.md) | 5 | 0 | 0 | 1 | 0 |
| [byte_order](byte_order.md) | 2 | 0 | 0 | 0 | 0 |
| [bytes](bytes.md) | 8 | 0 | 1 | 0 | 0 |
| [cabi](cabi.md) | 5 | 0 | 1 | 0 | 7 |
| [calendar](calendar.md) | 4 | 0 | 4 | 1 | 0 |
| [cgroup](cgroup.md) | 6 | 0 | 5 | 0 | 0 |
| [civil](civil.md) | 4 | 0 | 3 | 0 | 0 |
| [cmem](cmem.md) | 3 | 0 | 1 | 0 | 7 |
| [command](command.md) | 1 | 0 | 3 | 0 | 0 |
| [condition](condition.md) | 4 | 0 | 1 | 0 | 0 |
| [context](context.md) | 16 | 0 | 4 | 1 | 0 |
| [cpu_set](cpu_set.md) | 6 | 0 | 2 | 0 | 0 |
| [daemon](daemon.md) | 7 | 0 | 2 | 1 | 0 |
| [device](device.md) | 15 | 0 | 4 | 0 | 0 |
| [dropin](dropin.md) | 5 | 0 | 2 | 0 | 0 |
| [env](env.md) | 8 | 0 | 0 | 0 | 0 |
| [env_file](env_file.md) | 0 | 0 | 2 | 0 | 0 |
| [escape](escape.md) | 7 | 0 | 1 | 2 | 0 |
| [extract_word](extract_word.md) | 1 | 0 | 1 | 0 | 0 |
| [fnmatch](fnmatch.md) | 0 | 0 | 2 | 0 | 0 |
| [hex](hex.md) | 2 | 0 | 0 | 0 | 0 |
| [hmac](hmac.md) | 0 | 0 | 1 | 0 | 0 |
| [id128](id128.md) | 6 | 0 | 1 | 1 | 0 |
| [install_rules](install_rules.md) | 6 | 0 | 1 | 0 | 0 |
| [json](json.md) | 10 | 0 | 1 | 3 | 0 |
| [lexer](lexer.md) | 3 | 0 | 2 | 1 | 0 |
| [login](login.md) | 14 | 0 | 2 | 0 | 0 |
| [name](name.md) | 8 | 0 | 4 | 0 | 0 |
| [num](num.md) | 3 | 0 | 1 | 0 | 0 |
| [parse](parse.md) | 13 | 0 | 7 | 3 | 1 |
| [path](path.md) | 7 | 0 | 3 | 0 | 0 |
| [percent](percent.md) | 3 | 0 | 1 | 1 | 0 |
| [resolve](resolve.md) | 4 | 0 | 3 | 0 | 0 |
| [sha256](sha256.md) | 0 | 0 | 2 | 0 | 0 |
| [siphash](siphash.md) | 0 | 0 | 1 | 0 | 0 |
| [specifier](specifier.md) | 2 | 0 | 3 | 0 | 0 |
| [sys](sys.md) | 1 | 0 | 1 | 0 | 2 |
| [timestamp](timestamp.md) | 1 | 0 | 3 | 0 | 0 |
| [tz](tz.md) | 0 | 0 | 4 | 0 | 0 |
| [unit_name](unit_name.md) | 2 | 0 | 1 | 0 | 0 |
| [utf8](utf8.md) | 3 | 0 | 1 | 0 | 0 |
| [vercmp](vercmp.md) | 1 | 0 | 1 | 0 | 0 |
| [words](words.md) | 4 | 0 | 5 | 1 | 0 |
| all | 225 | 0 | 92 | 26 | 17 |
<!-- end of index -->
