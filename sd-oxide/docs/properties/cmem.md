# Properties of `cmem`

The columns and the statuses are explained in [README.md](README.md).

`cmem` is the C interface of `sd_oxide_ffi`, the one module of the
workspace with `unsafe`. The proved rows are about the helpers every
exported function ends in. The trusted rows are the primitives those
proofs lean on: each is a few lines around one `unsafe` operation
(`malloc()`, a write into a block, a read of a C string, a write through an
out-parameter), with a contract Verus does not look behind. The types
`Block`, `MallocStr`, `OutStr`, `OutVal`, `Cursor` and `CursorArg` are
opaque to Verus as well. One assumption is under all of it and is not provable from
this side: the pointers C passes are what the C prototype says (strings
valid and NUL-terminated for the call, out-parameters writable).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A returned string holds exactly the bytes of the Rust result, and the NUL after them is the only one: a result with a NUL byte is `EINVAL`, never a shorter string | code only | `cmem::dup`, `cmem::ret_ptr` | `cmem::dup`, `cmem::ret_ptr` | proved | not recorded |
| A function that returns a string through `ret` returns its success code and writes the whole result, or returns a negative errno value (the port's error, `-EINVAL` for a NUL in the result, `-ENOMEM`) and leaves `*ret` as it was | code only | `cmem::ret_str` | `cmem::ret_str` | proved | not recorded |
| A function that returns a plain value through `ret` returns its success code and writes the value, or returns a negative errno value and leaves `*ret` as it was | code only | `cmem::ret_val` | `cmem::ret_val` | proved | not recorded |
| An error is returned as the negative of its errno value, and is negative | code only | `cmem::neg`, `cmem::ret_code` | `cmem::neg`, `cmem::ret_code` | proved | not recorded |
| Every path that fails after `malloc()` frees the block: not a Verus proof but Rust ownership, `Block` and `MallocStr` free in `Drop`, and only `out_put()` and `malloc_str_into_raw()` give a string away | code only | | | wanted | - |
| `malloc(cap)` gives an empty block of `cap` bytes, or nothing | code only | | `cmem::block_alloc` | trusted | not recorded |
| A byte written to a block that is not full is appended to its contents | code only | | `cmem::block_push` | trusted | not recorded |
| A full block that ends in its only NUL is a C string of the bytes before the NUL (checked again at run time for the last byte) | code only | | `cmem::block_seal` | trusted | not recorded |
| The bytes of a C string argument, up to its NUL, have no NUL among them (`strlen()`; the pointer is valid by the one assumption) | code only | | `cmem::str_bytes` | trusted | not recorded |
| Writing a string through an out-parameter makes `*ret` that string; writing NULL makes it NULL | code only | | `cmem::out_put`, `cmem::out_put_null` | trusted | not recorded |
| Writing a plain value through an out-parameter makes `*ret` that value | code only | | `cmem::val_put` | trusted | not recorded |
| `*p` of a cursor argument is NULL or a C string, read once; the bytes handed out are that string | code only | | `cmem::cursor_load`, `cmem::cursor_bytes` | trusted | not recorded |
| A cursor may be moved to NULL or to a position inside its string or at its end, and nowhere else (the precondition; checked again at run time) | code only | | `cmem::cursor_move` | trusted | not recorded |
