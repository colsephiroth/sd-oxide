# The C interface

`crates/sd-oxide-ffi` exports finished ports to C, under the names and
prototypes of v263's headers, so that systemd's own code and tests can run
on them. It builds a static library.

The rule for `unsafe`: it is in the edge modules and nowhere else in the
workspace. Here that is one module, `cmem.rs`; `crates/libsystemd` has
two more, under the same rule ([`libsystemd.md`](libsystemd.md)).
`sd-verified`, `sd-unit-file`, `sd-unit` and every test file
carry `#![forbid(unsafe_code)]`; `sd-oxide-ffi` denies it and `cmem.rs`
alone allows it. In `cmem.rs` each unsafe operation is wrapped in a safe
function whose types and run-time checks make it impossible to call
wrongly, each `unsafe` block has a `// SAFETY:` comment naming the
invariant it relies on, and no function is `pub unsafe`. There are 11
unsafe blocks: `malloc()`, two calls of `free()`, one byte written into
and one read from a block, the read of a C string, two writes through a
`char **ret`, and the read, the pointer addition and the write of a
`const char **p`.

An exported function is written with the `shim!` macro. Its parameters
have types that only C and safe constructors can make (`Str`, `OptStr`,
`Out`, `OptOut`, `CursorArg`: a pointer with the lifetime of the call),
the macro converts each to its safe form (a byte slice, an `OutStr`), and
the body, in which `unsafe` is forbidden, calls the port and ends in one
of a few helpers: `ret_str()` (a code and a string through `*ret`, or a
negative errno value), `ret_code()`, `ret_ptr()` (a string or NULL),
`ret_word()` for `extract_first_word()`. No pointer logic is written per
function.

The helpers are proved once, with Verus, over a small trusted model of
C's memory (`docs/properties/cmem.md` lists both sides):

- proved: a returned string is NUL-terminated and holds exactly the bytes
  of the Rust result; a result that contains a NUL byte is `-EINVAL`, never
  a shorter string; an error is negative and is the errno value the port's
  error maps to; an out-parameter is written only on success; none of this
  code can panic;
- trusted, as contracts of `external_body` functions around one unsafe
  operation each: `malloc()` gives a block of the size asked or nothing, a
  write into a block appends, a full block ending in NUL is a C string, a
  C string argument has no NUL before its end, a write through an
  out-parameter sets it, a cursor is read once and moved only within its
  string. `vstd::raw_ptr` and its `PointsTo` permissions are not used:
  they model Rust's allocator, and these blocks have to come from
  `malloc()` because C frees them; the model here is an opaque owned
  `Block` instead;
- by construction, not by proof: every failing path frees what it
  allocated, because the block is owned by a value whose `Drop` calls
  `free()` and the only ways out are the two functions that hand a string
  to C;
- the one assumption: the pointers C passes are what the prototype says,
  strings valid and NUL-terminated for the duration of the call,
  out-parameters writable. Where upstream asserts an argument (a NULL
  string), the shim stops the process as the assertion would.

The bodies of the shims (a few lines each, outside `verus!`) are not
proved; they are tested. No panic crosses into C: the helpers are proved
panic-free, the bodies fall under the workspace's lints against
`unwrap`, `expect`, `panic!` and unchecked indexing, and as the backstop
for what a lint cannot see (an allocation failure, a bug in a port outside
`verus!`) the workspace is built with `panic = "abort"`.

Tests, in `crates/sd-oxide-ffi/tests/`: upstream's
`src/test/test-unit-name.c` and `src/test/test-extract-word.c`, converted
mechanically (`tools/convert-unit-name-test.py`,
`tools/convert-extract-word-test.py`) and run through the exported
functions, plus hand-written cases for the edges of the C interface (NULL
where it is allowed, `*ret` left alone on failure). `tools/miri.sh` runs
all of them under Miri, which executes the unsafe code and checks for
leaks.
