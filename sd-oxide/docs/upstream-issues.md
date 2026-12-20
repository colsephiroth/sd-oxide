# Possible upstream issues

Things in upstream systemd that look like bugs, inconsistencies or
undocumented oddities, found while porting. Nothing here has been reported
upstream; Cole verifies each one first.

Each entry names the upstream file and function, the input that shows it,
what upstream does against what its docs or the rest of its code lead one to
expect, the version, and a status:

- **suspected**: read in the source or seen in a port, not yet run against 263
- **confirmed against 263**: reproduced with a v263 build
- **filed**: reported upstream (with a link)

Entries that are probably intentional are kept too, marked as such, so they
can be checked once and then dropped.

Several threads append to this file. Re-read it before each edit and add new
entries at the end.

---

## 1. `slice_build_subslice()` does not check the length of the name it builds

- **Where:** `src/basic/unit-name.c`, `slice_build_subslice()`, v263.
- **Input:** a valid slice whose name is close to the limit, such as
  `aaaa….slice` with 244 `a` (250 bytes), and the subslice name `bbbbbbbbbb`.
- **Upstream:** returns `aaaa…-bbbbbbbbbb.slice`, 261 bytes, with success.
  That is not a valid unit name (`unit_name_is_valid()` refuses 256 bytes or
  more), so the caller gets an invalid name and fails later, if at all.
- **Expected:** an error, as every other builder in the same file gives:
  `unit_name_build_from_type()`, `unit_name_change_suffix()` and
  `unit_name_replace_instance_full()` each re-check the result with the
  comment "Verify that this didn't grow too large".
- **Status:** suspected (read in the source; sd-oxide's port keeps the same
  behavior on purpose). Not reachable through `systemd-escape`, so it needs a
  small C test against 263 to confirm.

## 2. Long unit names are hashed together with their terminating NUL

- **Where:** `src/basic/unit-name.c`, `unit_name_hash_long()`, which calls
  `siphash24_string()` in `src/basic/siphash24.c`; v263.
- **Input:** any path whose escaped name is 256 bytes or more, for example
  `/waldo` followed by 246 `a`, with suffix `.mount`.
- **Upstream:** `siphash24_string(s)` hashes `strlen(s) + 1` bytes, so the
  hash in the shortened name (`…_7736d9ed33c2ec55.mount`) covers the NUL.
  A reimplementation that hashes just the name gets `4ae6b8654966f881`.
- **Expected:** nothing documents the exact hash, so this is only a trap for
  reimplementations. Upstream's own test pins the value, so it must not change.
- **Status:** probably intentional; confirmed against 263 indirectly (sd-oxide
  matches upstream's test value only when the NUL is hashed). Not worth filing
  unless the hashed name format is documented somewhere as plain SipHash.

## 3. Mangling a path that is not a valid mount or device escapes the raw input

- **Where:** `src/basic/unit-name.c`, `unit_name_mangle_with_suffix()`, v263.
- **Input:** `/.././dev/..` (for example `systemctl status /.././dev/..`).
- **Upstream:** the path is simplified to `/dev/..` to try `.device` and
  `.mount`; both fail because of the `..`, and the fallback then escapes the
  original, unsimplified input: `-..-.-dev-...service`.
- **Expected:** either the simplified path or a refusal; turning a path into
  a `.service` name is surprising.
- **Status:** probably intentional: upstream's test-unit-name.c asserts this
  exact output, with the comment "We don't skip the last '..', and it makes
  this an invalid device or mount name". Confirmed against 263 (part of the
  unit name differential test, whose path list includes this input; 0
  differences).
