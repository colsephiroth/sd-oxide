# Properties of `sys`

The columns and the statuses are explained in [README.md](README.md).

`sys` is the side of `libsystemd` that faces the C library, the other
of its two modules with `unsafe`: one safe function per system call,
whose argument types (`Fd`, slices, `&CStr`, fixed-size arrays) leave
no way to pass a bad pointer or length. Nothing here is proved by Verus
except that an `Fd` holds a non-negative number; the module is checked
by review and by the differential tests. `env_unset()`, the C library's
`unsetenv()`, has no result to state a contract about and so no row. Miri cannot run it (foreign
functions), so it is not covered by `tools/miri.sh`. `Iovs` is opaque to Verus:
a list of byte strings, of which it knows what `new()` and `push()` say.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| An `Fd` is a non-negative number: `Fd::new()` refuses the rest, so no wrapper passes `-1` or `AT_FDCWD` by accident | code only | `sys::Fd::new` | `sys::Fd::new` | proved | not recorded |
| `fcntl(F_SETFD)` sets close-on-exec or fails with an errno value | code only | | `sys::fd_cloexec` | trusted | not recorded |
| `getenv()` gives a copy of the variable's value, which has no NUL byte in it, or nothing; no lock of Rust's standard library is taken | code only | | `sys::env` | trusted | not recorded |
| `setlocale(LC_MESSAGES, NULL)` gives a copy of the current locale name, which has no NUL byte in it, or nothing; it queries, never sets, and takes no lock of Rust's standard library | code only | | `sys::locale_messages` | trusted | not recorded |
| A new `Iovs` is an empty list; `push()` appends the string given to one that is not full, and changes nothing in one that is | code only | | `sys::Iovs::new`, `sys::Iovs::push` | trusted | not recorded |
| Each wrapper passes the kernel buffers of exactly the length it states, and reads back no more than the kernel says it wrote | code only | | | wanted | - |
