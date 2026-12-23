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
`libsystemd`, the public library (`daemon`, `bus_message`, `journal_send`,
`cabi`, `sys`). No two crates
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
- **Inspected**: when somebody last inspected the row, and the fingerprint
  of what they read; or `not recorded`; or `-` for a `wanted` row, which
  has nothing to inspect.

A row counts as proved only if everything under "proved by" is checked by
Verus without `assume`, `admit` or an external body, and each function
under "covers" either is listed under "proved by" or has a postcondition
built on a spec fn the lemma talks about. That link ties a lemma about a
specification to the code: `escape()` returns `escape_spec()`, and the
lemma is about `escape_spec()`. The functions covered by a proved row make
up the "independent property" level of the verified number. A trusted row
covers nothing.

## Inspections

A row is *inspected* when somebody has read the property and the
specification behind it against the C code they are about and the source
the row cites, and found that they say the same: that the words claim no
more than the `ensures` clauses do, that a spec fn means what upstream
does, that a trusted contract is true. That Verus passes, that the tests
do, or that the code around it was reviewed is not an inspection.

    tools/progress.py --inspections            # every row: who, when, still current?
    tools/progress.py --inspections hex 1      # and what there is to read for row 1
    tools/progress.py --inspected hex 1        # you read it all: record it

- Record only what you read yourself, and commit it yourself, best in a
  commit of its own. The table has the date; who it was is the commit that
  recorded it, by the model its `Co-Authored-By` line names or, for a
  person, by its author. An agent that had another one do the reading
  leaves the recording to that one.
- An agent's commit without that line does not say who inspected, so
  `--check` fails on one whose author is Claude. Record the inspection
  again, in a new commit that has the line; do not rewrite one that was
  pushed. The script cannot tell an agent that commits under a person's
  name: there the line is up to you.
- If the row turns out to be wrong, correct it or open an issue, and record
  nothing until it is right.
- The fingerprint covers the row's text, the functions it names, and the
  spec fns, constants and types of our crates that these use, with the spec
  fns and invariants of those types. When any of
  that changes, comments and layout aside, the inspection is out of date:
  `--inspections` says so and `--check` prints a note. That is not an error.
  The cell stays as it is until the row is inspected again. It does not see
  changes in upstream's C (which stays at v263), in the functions that a
  body calls, in macros such as `shim!`, or in the version of Verus. It
  follows names without resolving them as the compiler does, so an unrelated
  item with the same name can make it out of date too.
- `--write` adds the column to a table that lacks it. Never fill in an
  inspection from memory or on somebody's behalf.

No row had a recorded inspection when the column was added, on 2026-12-22:
the history before that shows who wrote the proofs, not that anybody
inspected them afterwards. The older ones, up to commit `05800c2151` of
that day, were written with Claude Fable 5.2, as Cole says and as the
commits' own lines do. `--inspections` shows for each row the commit that
last wrote its text.

## Index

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
| [device](device.md) | 18 | 0 | 2 | 0 | 0 |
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
| [journal_send](journal_send.md) | 5 | 0 | 0 | 0 | 0 |
| [json](json.md) | 10 | 0 | 1 | 3 | 0 |
| [lexer](lexer.md) | 3 | 0 | 2 | 1 | 0 |
| [login](login.md) | 14 | 0 | 2 | 0 | 0 |
| [name](name.md) | 10 | 0 | 2 | 0 | 0 |
| [num](num.md) | 3 | 0 | 1 | 0 | 0 |
| [parse](parse.md) | 13 | 0 | 7 | 3 | 1 |
| [path](path.md) | 7 | 0 | 3 | 0 | 0 |
| [paths](paths.md) | 7 | 0 | 2 | 0 | 0 |
| [percent](percent.md) | 3 | 0 | 1 | 1 | 0 |
| [resolve](resolve.md) | 5 | 0 | 3 | 0 | 0 |
| [sha256](sha256.md) | 0 | 0 | 2 | 0 | 0 |
| [siphash](siphash.md) | 0 | 0 | 1 | 0 | 0 |
| [specifier](specifier.md) | 2 | 0 | 3 | 0 | 0 |
| [sys](sys.md) | 1 | 0 | 1 | 0 | 3 |
| [timestamp](timestamp.md) | 1 | 0 | 3 | 0 | 0 |
| [tz](tz.md) | 0 | 0 | 4 | 0 | 0 |
| [unit_name](unit_name.md) | 2 | 0 | 1 | 0 | 0 |
| [utf8](utf8.md) | 3 | 0 | 1 | 0 | 0 |
| [vercmp](vercmp.md) | 1 | 0 | 1 | 0 | 0 |
| [words](words.md) | 4 | 0 | 5 | 1 | 0 |
| all | 243 | 0 | 90 | 26 | 18 |
<!-- end of index -->
