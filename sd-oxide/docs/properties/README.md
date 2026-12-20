# Independent properties

What Verus proves about the code beyond "it does not panic" and beyond "it
returns what a specification written next to it, step for step, returns".
A property here says something a reader can judge without reading the
code: a round trip, a bound, "sorted and nothing lost". The best ones are
promises of upstream's documentation.

There is one file per Rust module of the `sd_unit_file` crate, named after
it, each with one table. `tools/progress.py --check` reads the tables;
names in them are paths in the crate.

- **Property**: the statement, in plain words.
- **Source**: the v263 man page and section the statement comes from, or
  `code only` when the documentation is silent.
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
    (`external_body`): floating point, and later the primitives of the C
    interface. Nothing is proved; the row is there so that what the proofs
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
| [command](command.md) | 1 | 0 | 3 | 0 | 0 |
| [env_file](env_file.md) | 0 | 0 | 2 | 0 | 0 |
| [escape](escape.md) | 7 | 0 | 1 | 2 | 0 |
| [lexer](lexer.md) | 6 | 0 | 2 | 1 | 0 |
| [name](name.md) | 8 | 0 | 4 | 0 | 0 |
| [parse](parse.md) | 11 | 0 | 6 | 3 | 1 |
| [path](path.md) | 1 | 0 | 3 | 0 | 0 |
| [resolve](resolve.md) | 6 | 0 | 3 | 0 | 0 |
| [siphash](siphash.md) | 0 | 0 | 1 | 0 | 0 |
| [specifier](specifier.md) | 2 | 0 | 3 | 0 | 0 |
| [words](words.md) | 3 | 0 | 5 | 1 | 0 |
| all | 45 | 0 | 33 | 7 | 1 |
<!-- end of index -->
