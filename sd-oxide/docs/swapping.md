# Swapping C for Rust

systemd's own build can take the functions that `sd-oxide-ffi` exports
from Rust instead of C, so that upstream's programs and upstream's tests
run on the ports. It is off by default; with the option off the build is
upstream's.

    meson setup build-oxide -Dsd-oxide=true -Dtests=true
    ninja -C build-oxide
    meson test -C build-oxide --no-rebuild

How it works: `src/basic/meson.build` runs `tools/build-ffi-object.sh`,
which builds the static library with cargo, links the members the exported
functions need into one relocatable object (`ld -r`), and leaves only the
exported functions global (`objcopy --keep-global-symbols`, the list is
`tools/ffi-symbols.sh`: one name per `shim!`), so nothing of Rust's
runtime shows in `libsystemd-shared`'s symbols. The object becomes part of
`libbasic`, which is compiled with `-DSD_OXIDE=1`, and the C definitions of
the same functions sit between `#ifndef SD_OXIDE` and `#endif`. The swap
is function by function: the rest of a C file stays, and calls the Rust.

Swapped (`swapped` in `port-map.tsv`; `tools/progress.py --check` fails
unless the exported functions and the compiled-out ones are the same
set):

- `src/basic/unit-name.c`, 25 of its 29 public functions: validation
  (`unit_name_is_valid()`, `unit_prefix_is_valid()`,
  `unit_instance_is_valid()`, `unit_suffix_is_valid()`), taking names apart
  and building them (`unit_name_to_prefix()`, `_to_instance()`,
  `_to_prefix_and_instance()`, `_to_type()`, `_change_suffix()`,
  `_build()`, `_build_from_type()`, `_replace_instance_full()`,
  `_template()`, `_prefix_equal()`), escaping (`unit_name_escape()`,
  `_unescape()`, `_path_escape()`, `_path_unescape()`), long names
  (`unit_name_is_hashed()`, `_hash_long()`), paths
  (`unit_name_from_path_instance()`, `unit_name_to_path()`) and slices
  (`slice_build_parent_slice()`, `slice_build_subslice()`,
  `slice_name_is_valid()`);
- `src/basic/extract-word.c`: `extract_first_word()`;
- `src/libsystemd/sd-daemon/sd-daemon.c`: all 20 exported functions, and
  `src/libsystemd/sd-id128/sd-id128.c`: all 12. These are the functions
  of `crates/libsystemd`, linked into `libsystemd_static`, so the build's
  `libsystemd.so.0` and `libsystemd-shared` both carry them, and PID 1,
  `systemd-notify` and everything else in the tree calls the Rust. The
  internal `id128_get_machine()`, `id128_get_machine_at()` and
  `id128_get_boot()` stay C and call the swapped
  `sd_id128_get_machine()`. `sd_notifyf()`, `sd_pid_notifyf()` and
  `sd_pid_notifyf_with_fds()` are `variadic.c`: `vasprintf()` in C, the
  rest in Rust;
- `src/libsystemd/sd-login/sd-login.c`: all 71 exported functions,
  those that take a process id, a pidfd or a socket
  (`sd_pid_get_session()`, `sd_pidfd_get_session()`,
  `sd_peer_get_session()` and the nine like each) and those that read
  the files of a user, session, seat or machine (`sd_uid_*()`,
  `sd_session_*()`, `sd_seat_*()`, `sd_machine_*()`, `sd_get_seats()`,
  `sd_get_sessions()`, `sd_get_uids()`, `sd_get_machine_names()`), the
  six of `sd_login_monitor`, and the static helpers. So
  `loginctl`, `systemd-logind`'s clients and everything else in the
  tree that asks about sessions through the library calls the Rust;
- `src/libsystemd/sd-journal/journal-send.c`: all 12 exported functions,
  and the internal `journal_fd_nonblock()` and `close_journal_fd()`, which
  belong to the same socket: `systemd-coredump` makes it non-blocking
  before it logs a crash of journald. The six that take a `printf()`
  format are in `variadic.c`. Upstream closes the socket under valgrind at
  the end of a test; here valgrind reports it as open. systemd's own
  programs log through `log_internal()`, which has a socket of its own and
  stays C;
- `src/libsystemd/sd-path/sd-path.c`: both exported functions,
  `sd_path_lookup()` and `sd_path_lookup_strv()`, and the static helpers.
  So `systemd-path`, and `lookup_paths_init()` in PID 1 and everything
  else, which asks them for the user's configuration, data and runtime
  directories, call the Rust;
- of sd-bus, the functions that look at a string or a type code and
  nothing else: all 10 of `src/libsystemd/sd-bus/bus-type.c`
  (`bus_type_is_valid()`, `_is_basic()`, `_is_trivial()`,
  `_is_container()`, `_get_alignment()`, `_get_size()`, and the exported
  `sd_bus_interface_name_is_valid()`, `sd_bus_service_name_is_valid()`,
  `sd_bus_member_name_is_valid()`, `sd_bus_object_path_is_valid()`), the
  four of `bus-signature.c` (`signature_element_length()`,
  `signature_is_single()`, `signature_is_pair()`,
  `signature_is_valid()`) and the four name validators of
  `bus-internal.c` (`object_path_is_valid()`,
  `interface_name_is_valid()`, `service_name_is_valid()`,
  `member_name_is_valid()`). Only the four `sd_bus_*` are symbols of
  `libsystemd.so.0`; the others are internal to systemd, and its
  sd-bus, PID 1 and `busctl` call the Rust for them. The message code
  itself (`bus-message.c`) stays C: it reaches into `struct
  sd_bus_message` from many files, so it cannot be swapped function by
  function.
- `src/libsystemd/sd-journal/sd-journal.c`:
  `sd_journal_get_catalog_for_message_id()`, the message-catalog lookup by
  id. It opens the compiled database (`CATALOG_DATABASE`), resolves the
  `LC_MESSAGES` locale and searches it through the verified reader in
  `crates/libsystemd/src/catalog.rs`; `catalog.c` and the rest of
  `sd-journal.c` stay C. `sd_journal_get_catalog()` is not swapped: it
  reads the current entry, which waits on journal reading (L5).

Ported but not swapped, and why:

- `unit_name_from_path()` and `unit_name_mangle_with_suffix()` log
  through upstream's variadic `log_internal()`; the ports return what to
  log instead, and a shim would have to call back into C's logging. They
  stay C and call the swapped functions.
- `extract_first_word_and_warn()` logs as well, and
  `extract_many_words_internal()` is variadic; both stay C on top of the
  swapped `extract_first_word()`.
- `specifier_printf()` (`src/shared/specifier.c`): its C interface is a
  table of C callbacks called lazily with `void *userdata`; the verified
  port is a closed function of a table of values. Swapping needs a
  verified loop that drives C callbacks, which is not written.
  `specifier_escape()` could be swapped and is not yet.
- Drop-ins and `conf_files_list*()`: the C functions read directories and
  order the result in one call; the port has the ordering as a verified
  function of listings, with the reading outside it, so there is no C
  function with the port's shape.
- `unit_name_to_app_id()` and `xdg_app_id_is_valid()` have no port.

Files of upstream's tree that differ from v263 for this, and no other
file of upstream's does (`.github/` has four new ones, and one more line in
`CODEOWNERS`, see `CLAUDE.md`):

- `meson_options.txt`: the option `sd-oxide`;
- `src/basic/meson.build`: the cargo step, the object and `-DSD_OXIDE=1`
  for `libbasic`, all under the option;
- `src/basic/unit-name.c`: four `#ifndef SD_OXIDE` ... `#endif` pairs;
- `src/basic/extract-word.c`: one pair;
- `src/libsystemd/meson.build`: a second cargo step
  (`tools/build-ffi-object.sh ... libsystemd`), its object,
  `sd-oxide/crates/libsystemd/src/variadic.c` as a source and
  `-DSD_OXIDE=1` for `libsystemd_static`, all under the option. The step
  gets the build's `libdir` and `split-bin`, which sd-path answers with.
  `-Dextra-exec-search-path` and, but for `libdir`, a prefix other than
  `/usr` do not reach it: such a build answers with `/usr` and without the
  extra entries;
- `src/libsystemd/sd-daemon/sd-daemon.c`: one pair around all of its
  functions;
- `src/libsystemd/sd-id128/sd-id128.c`: three pairs around its public
  functions and the two static helpers of `sd_id128_get_invocation()`;
- `src/libsystemd/sd-login/sd-login.c`: one pair, around every function
  of the file;
- `src/libsystemd/sd-path/sd-path.c`: one pair, around every function
  of the file;
- `src/libsystemd/sd-bus/bus-type.c` and
  `src/libsystemd/sd-bus/bus-signature.c`: one pair each around all of
  their functions;
- `src/libsystemd/sd-bus/bus-internal.c`: two pairs, around
  `object_path_is_valid()` and around the three name validators.
- `src/libsystemd/sd-journal/sd-journal.c`: one pair, around
  `sd_journal_get_catalog_for_message_id()`.
- `src/libsystemd/sd-journal/journal-send.c`: one pair, around everything
  after the macros: the socket, the twelve public functions and their
  helpers.

What the swapped build was tested with, and how to repeat it: build two
trees, `-Dsd-oxide=true` and without, both with `-Dtests=true`, run
`meson test` in each and compare `meson-logs/testlog.json`;
`SD_SWAP_BUILD_ON=... SD_SWAP_BUILD_OFF=... tools/stats.sh` records the
counts as a `swap-tests` row. A third tree with `-Db_sanitize=address`
runs the tests of the swapped areas under AddressSanitizer. Do this in
build directories of their own (`/build*` is ignored by git), not in the
one that holds the oracles.

Booting it: `tools/vm-test/` boots a systemd built with the option as
PID 1 of a QEMU guest and runs a script of about 110 commands on it
(`sdo-test.sh`: `systemd-escape` in every mode, template instances whose
`ExecStart=`, `Environment=` and `Description=` print every unit
specifier, drop-ins at the unit, template, instance, name-prefix and
type level, quoted word lists, mangled names given to `systemctl`,
nested slices made by `systemd-run`, `systemctl enable` with
`DefaultInstance=` and `Alias=`, `systemd-analyze verify` on a broken
unit, and the lists of all units and unit files). `build.sh` builds both
variants from a clone of this branch, `image.sh` puts each over an Arch
`base` tree and packs it as an initramfs, which is the root file system,
`boot.sh` runs QEMU without KVM, and `normalize.py` prints the test's
lines for comparison. It needs root in a container and nothing else;
`pod.yaml` is the pod it was run in. `expected.txt` is the outcome on
v263, the same with the option on and off. This is not upstream's
`test/integration-tests`: those need mkosi with privileges this setup
does not have, and are run by the scripts in
[`tools/vm-test/mkosi/`](../tools/vm-test/mkosi/README.md).

Limits to know: the Rust object carries the parts of Rust's `std` it
needs, about 17 MB before the final link drops unused sections; a failed
allocation inside a port stops the process where C returns `-ENOMEM`
(only the allocation of the returned string is reported); the
sanitizers do not instrument the Rust code, only the allocations it makes
through `malloc()`.
