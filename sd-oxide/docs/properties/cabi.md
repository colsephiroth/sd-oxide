# Properties of `cabi`

The columns and the statuses are explained in [README.md](README.md).

`cabi` is the side of `libsystemd` that faces the C caller, one of its
two modules with `unsafe`. The proved rows are about the helpers the
exported functions end in. The trusted rows are the primitives those
proofs lean on, each a few lines around one `unsafe` operation with a
contract Verus does not look behind; `OutVal`, `Strv`, `OutStrv`,
`CBuf` and `OutPtr` are opaque to Verus. The argument types outside
`verus!` (`OptStr`, `Out`, `OutBuf`, `OutStr`, `OutArr`, `FdsPtr`,
`SockAddrPtr`, `PathPtr`, `Handle`, `OwnedHandle`) are not verified: they are checked by review,
by Miri (`tests/cabi.rs`) and by the differential tests. One assumption is under all of it and is not
provable from this side: the pointers C passes are what the prototype
and the man page say.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A function with an out-parameter returns its success code and writes the result, or returns a negative errno value and leaves `*ret` as it was | code only | `cabi::ret_put`, `cabi::ret_only` | `cabi::ret_put`, `cabi::ret_only` | proved | not recorded |
| `sd_listen_fds_with_names()` hands out all the names, in order, or none of them: on failure (`ENOMEM`, or `EINVAL` for a name with a NUL) `*names` is as it was | sd_listen_fds(3), Description | `cabi::names_out` | `cabi::names_out` | proved | not recorded |
| Every path that fails after `malloc()` frees what was allocated: not a Verus proof but Rust ownership, `Strv` frees its strings and itself in `Drop`, and only `strv_put()` gives it away | code only | | | wanted | - |
| Writing a value through an out-parameter makes `*ret` that value | code only | | `cabi::out_put` | trusted | not recorded |
| `malloc()` of an array of `cap + 1` pointers gives an empty list with room for `cap` strings, or nothing | code only | | `cabi::strv_alloc` | trusted | not recorded |
| A string without NUL pushed to a list that is not full is appended to it as a `malloc()`ed copy; on failure the list is unchanged | code only | | `cabi::strv_push` | trusted | not recorded |
| Writing a list through `char ***` makes `*ret` that list, NULL-terminated | code only | | `cabi::strv_put` | trusted | not recorded |
| A list made for C before anything is written has all the names, in order, and is full, so that handing it over cannot fail | code only | `cabi::strv_copy` | `cabi::strv_copy` | proved | not recorded |
| An array handed to C is a copy of exactly the items given, in order, in a block of its own, or nothing is written (`ENOMEM`) | code only | `cabi::array_out` | `cabi::array_out` | proved | not recorded |
| A string handed to C is the bytes given followed by one NUL, which is its only NUL; a string with a NUL in it is refused (`EINVAL`) and nothing is written | code only | `cabi::cstr_out`, `cabi::cstr_null` | `cabi::cstr_out`, `cabi::cstr_null` | proved | not recorded |
| A copy of a slice in a block from `malloc()` holds the slice, or there is no block | code only | | `cabi::cbuf_copy` | trusted | not recorded |
| Writing a block through `T **` makes `*ret` that array, and writing NULL makes it NULL | code only | | `cabi::ptr_put`, `cabi::ptr_put_null` | trusted | not recorded |
| Writing NULL through `char ***` makes `*ret` no list, which C reads as a list without strings | code only | | `cabi::strv_put_null` | trusted | not recorded |
