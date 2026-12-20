# Properties of `cabi`

The columns and the statuses are explained in [README.md](README.md).

`cabi` is the side of `libsystemd` that faces the C caller, one of its
two modules with `unsafe`. The proved rows are about the helpers the
exported functions end in. The trusted rows are the primitives those
proofs lean on, each a few lines around one `unsafe` operation with a
contract Verus does not look behind; `OutVal`, `Strv` and `OutStrv`
are opaque to Verus. The argument types outside `verus!` (`OptStr`,
`Out`, `OutBuf`, `FdsPtr`, `SockAddrPtr`, `PathPtr`) are not
verified: they are checked by review, by Miri (`tests/cabi.rs`) and by
the differential tests. One assumption is under all of it and is not
provable from this side: the pointers C passes are what the prototype
and the man page say.

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A function with an out-parameter returns its success code and writes the result, or returns a negative errno value and leaves `*ret` as it was | code only | `cabi::ret_put`, `cabi::ret_only` | `cabi::ret_put`, `cabi::ret_only` | proved |
| `sd_listen_fds_with_names()` hands out all the names, in order, or none of them: on failure (`ENOMEM`, or `EINVAL` for a name with a NUL) `*names` is as it was | sd_listen_fds(3), Description | `cabi::names_out` | `cabi::names_out` | proved |
| Every path that fails after `malloc()` frees what was allocated: not a Verus proof but Rust ownership, `Strv` frees its strings and itself in `Drop`, and only `strv_put()` gives it away | code only | | | wanted |
| Writing a value through an out-parameter makes `*ret` that value | code only | | `cabi::out_put` | trusted |
| `malloc()` of an array of `cap + 1` pointers gives an empty list with room for `cap` strings, or nothing | code only | | `cabi::strv_alloc` | trusted |
| A string without NUL pushed to a list that is not full is appended to it as a `malloc()`ed copy; on failure the list is unchanged | code only | | `cabi::strv_push` | trusted |
| Writing a list through `char ***` makes `*ret` that list, NULL-terminated | code only | | `cabi::strv_put` | trusted |
