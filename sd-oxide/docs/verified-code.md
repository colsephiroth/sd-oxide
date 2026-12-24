# Verified code

`escape.rs` and the path functions it needs in `path.rs` are written inside
`verus!` and checked by [Verus](https://github.com/verus-lang/verus): no
panics, `unescape(escape(x)) == x`, and the character set of escaped names.
The top of `escape.rs` lists exactly what is proved.

`resolve.rs` is written the same way: the search path without duplicates,
unit names, the name map with alias following and template fallback, drop-in
name expansion and the merge of drop-in directories each match a written
specification, and nothing panics. Its header lists what is proved and what
is only compared with upstream by the differential test. The file system
access in `lookup.rs`, which includes following symlinks below a root
directory, is not verified.

`specifier.rs` is written the same way: expansion matches a written
specification of `specifier_printf()` (what `%%`, a known, an unknown and a
trailing `%` do, and when the length limit strikes), each table has exactly
its specifiers, the system and the user manager differ where the
specification says, the name specifiers are the pieces of the unit name the
specification names, and expanding an escaped string gives it back. The
facts about the host, the user and the manager are inputs to all of that;
`facts.rs`, which reads them, is not verified. `env_file.rs` is only proved
not to panic.

`name.rs`, `words.rs` and `lexer.rs` have their logic in `verus!` on byte
slices, under thin `&str` wrappers that are not verified. Proved, besides no
panics: unit name validation is equivalent to a written grammar, and the
name operations match their specifications; word extraction matches a
specification that covers every flag, and splitting is repeated extraction;
reading, stripping and joining lines, and the UTF-8 and "safe string"
checks, match theirs. Each header lists what is proved and what is not: the
lexer's driver loop, names built from paths and `siphash.rs` are proved not
to panic and no more.

`parse.rs` holds the parsers for single values: `parse_boolean()`,
`strtoull()`, `parse_time()` and `parse_size()` match written
specifications (a size's fraction, which upstream computes in floating
point, is left open), and so do the prefixes of command lines and
conditions. `percent.rs`, `context.rs` and `cpu_set.rs` hold the parsers and
printers for percentages, for the values of the execution and control group
context and for sets of CPUs; they have no step by step specifications, only
the properties listed for them. `env.rs` has written specifications for the
names and assignments of environment variables and for the lists
`PassEnvironment=`, `UnsetEnvironment=` and `ExecSearchPath=` make.
`command.rs`, the loop that splits an `ExecStart=` line into
commands, is proved not to panic; what it returns is compared with 263.
`dropin.rs`, the path of a drop-in and the escapes of a setting written
into one, is proved not to panic, and that no name of a drop-in leads out
of the unit's drop-in directory; the escapes are compared with 263, and so
is what writing a drop-in leaves in the file system, which is plain Rust.
`settings.rs`, which applies them key by key, is plain Rust and only
compared.

`cgroup.rs` holds the cgroup path helpers. Proved: `cg_escape()` gives the
name or `_` and the name, always a valid file name, and `cg_unescape()`
gives the name back; the path up to a unit is a prefix of the path it was
read from. Which unit, slice or session a path gives is compared with 263
(`cgroup_differential`).

`install_rules.rs` holds the decisions behind the state of a unit file:
each turn of upstream's loop over the search path and its order of
precedence match written specifications, and so does the reading of a
symlink in a unit directory. `install.rs`, the file system access around
them, is plain Rust and compared with 263's `systemctl --root=DIR
is-enabled` on generated trees; for `mask`, `unmask`, `link`, `disable`,
`enable`, `reenable`, `add-wants`, `add-requires`, `set-default` and
`revert` the trees after each operation and the lines that report a
change are compared (not the warnings `systemctl` logs while it reads a
unit file). `rm_rf.rs`, which removes the directories for `revert`, is
plain Rust too, with unit tests and a comparison of its own for what is
mounted in them.

`calendar.rs` is in `verus!` except for the look at the time zone database.
Proved: no panics and no overflow anywhere, the search for the next elapse
included; a normalized chain is sorted and holds the values that were
given; the validity check is equivalent to a written specification, which
includes upstream's way of counting a list of days from the end of the
month (entry 37 of `docs/upstream-issues.md`). That the printed form
parses back to the same expression, and that the next elapse is the
earliest matching time, are compared with 263 and not proved;
`docs/properties/calendar.md` lists both kinds. `civil.rs` proves that
the day count and the civil date are inverses of each other and that
`timegm()` of a normal time is the count of its seconds. `tz.rs`, the
port of glibc's time zone code, is proved not to panic and to end, for
any bytes of a zone file and any `TZ` string; that it answers as glibc
does is compared (`tz_differential`), call sequence by call sequence,
since `mktime()` remembers the offset it found last. Where glibc itself
computes with an overflow or reads over its own arrays, the port stops
and says so (`Tz::unsupported`), and the test ends that sequence. `mktime()` looks at
`TZ` and at `/etc/localtime` again each time, which verified code cannot
do; `calendar.rs` and `timestamp.rs` therefore take the C library as the
trait `tz::CTime`, which promises nothing about its answers, and are
proved not to panic whatever they are. `localtime.rs`, outside `verus!`,
implements it.

`timestamp.rs` is in `verus!` and proved not to panic: no index out of
bounds, no overflow, every loop ends. What it returns is compared with 263
(`time_differential`), not proved; `docs/properties/timestamp.md` lists
what is wanted.

`json.rs` in `sd-verified` is the parser and the formatter of JSON text,
all of it in `verus!`: the parser's loop with its own stack, the uniqueness
of keys (`byte_order.rs`, which sorts them) and the arithmetic of a real.
An accepted value is proved to be well formed; what a real's value is, is
not, since Verus lets floating point be computed but knows nothing of the
result except how it compares.

`cargo build` does not need Verus: the `vstd` crate's macro drops
specifications and proofs.

To check the proofs, get the Verus release that matches the pinned `vstd`
version (0.2026.12.20.7c69201; it bundles Z3 and names the Rust toolchain
to install with rustup), then:

    VERUS=/path/to/verus tools/verus.sh

It takes under half a minute. A change to the code inside `verus!` must keep this
passing as well as `cargo test`.

The script checks the crates one after the other, in the order of their
dependencies. This release ships `cargo verus`, but the script uses Verus
directly, which needs no cargo registry for the Verus toolchain: a crate
that others build on is verified with `--export target/verus/NAME.vir
--compile --out-dir target/verus`, which writes its specifications and an
`.rlib`, and a crate that uses it is verified with `--import
NAME=target/verus/NAME.vir --extern NAME=target/verus/libNAME.rlib`. Verus
prints one result line per crate and the script a last line with the sum,
which is the number `tools/progress.py` records.
