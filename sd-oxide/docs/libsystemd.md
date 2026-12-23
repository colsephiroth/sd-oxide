# The public library

`crates/libsystemd` is a second track next to the service manager: a Rust
replacement for the public library `libsystemd.so.0` of v263, API by API.
It has sd-daemon and sd-id128: the 20 and the 12 functions that
`src/libsystemd/libsystemd.sym` exports for them, each with upstream's
name, prototype, behaviour and symbol version; and of the 308 functions
of sd-bus the four that validate a name
(`sd_bus_interface_name_is_valid()`, `sd_bus_service_name_is_valid()`,
`sd_bus_member_name_is_valid()`, `sd_bus_object_path_is_valid()`);
all 71 functions of sd-login; the two of sd-path; and the 12 functions of
sd-journal that send. The other 789 symbols
(the rest of sd-bus, sd-event, sd-journal's reader, sd-device,
sd-json, sd-varlink, sd-hwdb) are not there.

**The library is partial.** A program that needs any symbol outside
these does not start with it, and it must not be
installed in place of the real one. It is useful in two ways, and both
are tested: programs that use only these functions run on it through
`LD_LIBRARY_PATH`, and systemd's own build links the same Rust in place
of its C functions (`-Dsd-oxide=true`, [`swapping.md`](swapping.md)), in
which case the library stays complete.

    tools/build-libsystemd.sh                  # target/libsystemd/libsystemd.so.0
    tools/check-libsystemd-abi.sh BUILD/libsystemd.so.0
    cc prog.c -I ../src -L target/libsystemd -lsystemd
    LD_LIBRARY_PATH=target/libsystemd ./prog

`build-libsystemd.sh` builds the crate as a static library, compiles
`variadic.c` with the system's `cc`, and links both with a version script
that is upstream's `libsystemd.sym` with the symbols the library lacks
taken out and nothing else changed, so each symbol has the version node
it has upstream (`sd_notify@@LIBSYSTEMD_209`,
`sd_pidfd_get_inode_id@@LIBSYSTEMD_258`) and all 44 nodes are defined.
The SONAME is `libsystemd.so.0`. It needs libc and libgcc_s only.
`check-libsystemd-abi.sh` compares SONAME, exported functions with their
versions and the version nodes with those of a real v263 library using
readelf.

How it is built up:

- `daemon.rs` (in `verus!`) and `sd_verified::id128`, `::sha256`,
  `::hmac` hold everything that is a function of bytes: what
  `$LISTEN_PID`, `$LISTEN_PIDFDID`, `$LISTEN_FDS`, `$LISTEN_FDNAMES`,
  `$WATCHDOG_USEC` and `$WATCHDOG_PID` amount to, which address
  `$NOTIFY_SOCKET` names, the control message of a notification, the
  comparison of socket addresses, the formats of an ID. Verus proves
  these cannot panic, and the properties in `docs/properties/daemon.md`
  and `id128.md`. HMAC-SHA256 is a port into `sd-verified` and no new
  dependency; for it and SHA-256 only the absence of panics is proved,
  the values are tested (FIPS 180-4, RFC 4231, upstream's `test-sha256.c`
  and `test-hmac.c`, and against v263 through the application-specific
  IDs).
- `sd_bus.rs` has the sd-bus functions that are swapped so far (see
  [`swapping.md`](swapping.md)): each is one call into `sd_verified`'s
  `bus_signature` or `bus_names`, where Verus proves that a signature or
  a name is accepted exactly when the grammar of the D-Bus specification
  with v263's limits accepts it (`docs/properties/bus_signature.md`,
  `bus_names.md`, with the places where v263 is not the specification).
- `device.rs` (in `verus!`) and `sd_device.rs` are the start of
  sd-device, not exported to C yet: a device made from its path under
  `/sys` (`sd_device_new_from_syspath()`), what its uevent file, its
  `subsystem` and `driver` links and its attributes say (the
  `sd_device_get_*()` functions for syspath, devpath, sysname, sysnum,
  subsystem, driver subsystem, devtype, devnum, driver, devname, ifindex,
  diskseq and device id, `sd_device_get_sysattr_value()` with its cache),
  its parents (`sd_device_get_parent()`,
  `sd_device_get_parent_with_subsystem_devtype()`), and what udev's
  database under `/run/udev/data` says about it: properties
  (`sd_device_get_property_value()`, `_first()`, `_next()`), tags and
  current tags (`sd_device_get_tag_first()` and the like,
  `sd_device_has_tag()`, `sd_device_has_current_tag()`), device links
  (`sd_device_get_devlink_first()`, `_next()`),
  `sd_device_get_is_initialized()` and
  `sd_device_get_usec_initialized()`. Upstream keeps tags and device
  links in hash sets, in an order that changes from process to process;
  here they are sorted. `device.rs` has what
  is a function of bytes: the lines and keys of a uevent file, the
  numbers and names taken from it, the names derived from a path, the
  id, the entries of a database file (`docs/properties/device.md`). `sd_device.rs` reads the tree and
  resolves paths as `chase()` does for sd-device, through a `Tree` that
  is the system's `/sys` or, for the tests, a directory that stands for
  `/`. A device is also made from its device number
  (`sd_device_new_from_devnum()`), from subsystem and name
  (`sd_device_new_from_subsystem_sysname()`) and from its id
  (`sd_device_new_from_device_id()`, but not yet the id of a network
  interface, `n3`, which needs the kernel's answer for the interface's
  name). The names of its attributes (`sd_device_get_sysattr_first()`,
  `_next()`) and its child devices (`sd_device_get_child_first()`,
  `_next()`) are read from its directory, and sorted like the tags.
  Not there yet: `sd_device_get_usec_since_initialized()`, the action,
  sequence number and trigger UUID of an event, writing attributes,
  triggering an event, opening a device's node, a child device by its
  path from the device (`sd_device_new_child()`, used inside only), the
  constructors from a device node, an interface or a `struct stat`, the
  enumerator and the monitor. No
  `sd_device_*` symbol is exported or swapped until the whole of
  sd-device is: udev uses one `sd_device` object through public and
  private functions alike.
- `bus_message.rs` (in `verus!`) is a received D-Bus message:
  `bus_message::parse()` follows `bus_message_from_malloc()` (the fixed
  header, the sizes, every header field), and `Message` has the reader
  (`read_basic()`, `enter_container()`, `exit_container()`,
  `peek_type()`, `skip()`, `rewind()`, `at_end()`), which checks the body
  value by value as upstream does. It works on the bytes and gives
  numbers and spans of the body; nothing of it is exported to C yet, so
  the eight `sd_bus_message_*` functions it follows are `partial` in the
  port map. Verus proves that no sequence of bytes and calls makes it
  panic or read outside the message, and the properties in
  `docs/properties/bus_message.md`; the module header lists where v263
  is not the D-Bus specification. Not there yet:
  `sd_bus_message_read()` and `readv()` (variadic), `read_array()`,
  `read_strv()`, `copy()`, `verify_type()`, and all of building a
  message.
- `paths.rs` (tables, and the decisions in `verus!`) and `sd_path.rs` are
  sd-path: `sd_path_lookup()` and `sd_path_lookup_strv()`, which give the
  directory or the search list of one of the 78 types of `sd-path.h`,
  with a suffix below it. They follow `sd-path.c` and what it calls:
  `get_home_dir()` (`$HOME`, else the user database through
  `getpwuid_r()`), `tmp_dir()`, the parser of `user-dirs.dirs`,
  `search_from_environment()`, `default_PATH()`,
  `generator_binary_paths_internal()`, and for the two unit search paths
  `sd_unit_file::resolve::search_path()`, the port of
  `lookup_paths_init()`. `path_differential` runs
  `tools/oracle/path-oracle.c` on both libraries under generated
  environments, users, working directories and `user-dirs.dirs` files and
  compares every type. Two answers depend on the distribution's layout:
  the library directory of the architecture (`LIBDIR`) and whether `sbin`
  is a directory of its own (`HAVE_SPLIT_BIN`). They come from
  `SD_OXIDE_LIBDIR` and `SD_OXIDE_SPLIT_BIN` in the environment of cargo,
  and are Debian's without them: systemd's build passes its own, the test
  those in the `config.h` of the build it compares with, and whoever runs
  `build-libsystemd.sh` for a distribution with `/usr/lib64` sets them.
  `sd_path.rs` lists the differences from upstream;
- `login.rs` (in `verus!`) and `sd_login.rs` are the 71 sd-login
  functions: the 35 that read the files of logind and machined under
  `/run/systemd` for a user, session, seat or machine the caller names
  (`sd_uid_get_state()`, `sd_session_get_*()`, `sd_seat_get_sessions()`,
  `sd_get_machine_names()` and so on), and the 10 that take a process
  and read its control group from `/proc/PID/cgroup`
  (`sd_pid_get_session()`, `sd_pid_get_unit()`, `sd_pid_get_cgroup()`
  and so on), on the path functions of `sd_unit_file::cgroup`; and the
  20 that do the same for the process a pidfd names (`sd_pidfd_get_*()`)
  or the one at the other end of a socket (`sd_peer_get_*()`). A pidfd's
  process comes from `ioctl(PIDFD_GET_INFO)` or, on kernels before 6.13,
  from the descriptor's `fdinfo`; a socket's from `SO_PEERPIDFD` or,
  before 6.5, `SO_PEERCRED`. After the files are read the pidfd is asked
  again, so that a process id given to another process meanwhile is
  `ESRCH`. As upstream, the socket functions return the errors of the
  internal `cg_pid_get_*()` as they are (`ENXIO` for a process without a
  session) where the others return `ENODATA`. The last six are the
  monitor: an inotify descriptor on the four directories or on one of
  them, which C holds as a pointer whose bits are the descriptor's
  number plus one (the argument types `Handle` and, where it is closed,
  `OwnedHandle` of `cabi.rs`, which are never dereferenced), and
  `flush_fd()` to empty it. `login.rs` decides which file is read and
  what a value or a line amounts to; `sd_login.rs` reads the files and
  lists the directories, as methods of `Login`, which is told the
  directories, and at its end exports the 71 functions: `shim!`s that
  call those methods on `/run/systemd` and `/proc` and hand the result
  to C, a string or an array as a block from `malloc()` the caller
  frees, a list as a NULL-terminated array of such strings, `NULL` where
  upstream returns no list. A call that fails writes nothing. When
  memory runs out, a block for the caller or the contents of a file that
  do not fit are `-ENOMEM` as upstream, but a value, a list or a path in
  between ends the process, because it is allocated by Rust, where
  upstream returns `-ENOMEM`. A session or a seat is a name or `None`,
  upstream's `NULL`: the caller's own session (`sd_pid_get_session(0)`)
  and that session's seat. As upstream, the seat of the caller's session
  is the value of `SEAT` in the session's file joined to the directory
  as it is, not checked to be a file name. Verus proves that the file
  read for a name the caller passes is directly in its directory, and
  the other properties in `docs/properties/login.md`.
- `journal_send.rs` (in `verus!`) and `sd_journal_send.rs` are the
  sending half of sd-journal: `sd_journal_sendv()`, `sd_journal_print()`,
  `sd_journal_send()`, `sd_journal_perror()` with their `v` and
  `_with_location` forms, and `sd_journal_stream_fd()`. `journal_send.rs`
  makes the message: a list of pieces of the caller's memory, nothing is
  copied. Verus proves that whoever reads it by the rules of the Journal
  Native Protocol finds exactly the fields given, so that no value can add
  or hide one (`docs/properties/journal_send.md`). `sd_journal_send.rs`
  has the socket, which is one for the whole process as upstream's is, the
  memfd for a message that does not fit a datagram, and the exported
  functions. The man pages promise that `sd_journal_sendv()`,
  `sd_journal_sendv_with_location()` and the two `sd_journal_stream_fd()`
  may be called from a signal handler, and `sd_journal_perror()` has to work
  when memory has run out: they allocate nothing, as upstream. Where that
  uses `alloca()` they have arrays of a few sizes on the stack, up to four
  times as large. The differential test counts the calls of `malloc()` and
  runs without memory. Only a function name or message of more than 512 KiB
  is joined on the heap. The sending functions
  leave `errno` alone.
- `sd_daemon.rs` and `sd_id128.rs` are the exported functions: `shim!`s
  with safe bodies, outside `verus!`, that read the environment and
  files, make the system calls and call the verified code. They are
  tested, not proved.
- `sys.rs` is the edge to the C library: `extern "C"` declarations written
  by hand and one safe function around each call, whose argument types
  (`Fd`, slices, `&CStr`, fixed-size arrays) leave no pointer or length
  for the caller to get wrong. No crate is used for this: `rustix` covers
  most of the calls but not `mq_getattr()`, `secure_getenv()`, the keyring
  calls or a raw `getsockname()`, so `unsafe` would remain, and it would
  add three crates to a library that every program links and to the Verus
  run, which works without cargo. The declarations are those of Linux on
  x86-64 and aarch64, and the crate refuses to build elsewhere. `statx()`
  is used instead of `stat()` so that no `struct stat` layout is declared.
- `cabi.rs` is the edge to the C caller: the argument types of the
  `shim!`s (`OptStr`, `Out`, `OutBuf`, `OutNames`, `FdsPtr` with its
  count, `IoVecsPtr` with its count, `SockAddrPtr` with its length, `PathPtr`), each a pointer that
  only C can make, converted once to a slice, a `&CStr` or a typed
  out-parameter. The helpers the functions end in are proved in `verus!`
  over `external_body` primitives, as in `cmem.rs`
  (`docs/properties/cabi.md`): an out-parameter is written only on
  success, and `sd_listen_fds_with_names()` hands out all names or none.
- `variadic.c`: `sd_notifyf()`, `sd_pid_notifyf()` and
  `sd_pid_notifyf_with_fds()` take a `printf()` format and `...`, and so do
  `sd_journal_print()`, `sd_journal_send()` and the four like them. The
  formatting is libc's `vasprintf()` in upstream, and has to be here. So
  these nine are a small C file: each formats the strings and calls the
  Rust function under `sd_pid_notify_with_fds()`, or `sd_journal_sendv()`.
  `sd_journal_send()` takes several formats in one list of arguments, and
  steps over the arguments of each with `parse_printf_format()`, as
  upstream does. It is compiled by the
  script above with `cc`, or by meson in the swapped build; no `cc` crate
  and no `build.rs`. Rust could define them: not with the 1.85 that
  upstream's `.clippy.toml` names as the minimum, but rustc 1.100 accepts a
  C-variadic definition, as an `unsafe extern "C" fn` that passes its
  `VaList` to `vasprintf()` in an `unsafe` block. That would trade the C
  file for nine unsafe functions and a newer compiler; it has not been
  done.

The rule for `unsafe` is the one of [`c-interface.md`](c-interface.md): only in `cabi.rs`
(29 blocks: reads of C strings and arrays the caller passed, writes
through out-parameters, `malloc()`, `strdup()`-style copies and `free()`
for the name list) and `sys.rs` (53 blocks, one or two per wrapped call),
each block with a `// SAFETY:` comment, no `pub unsafe fn`, the crate
denies `unsafe_code` and these two modules allow it, `daemon.rs` and
`journal_send.rs` forbid it, and a `shim!` forbids it in its body.

Tests (`SD_ORACLE_LIBSYSTEMD` names the directory of a real v263
`libsystemd.so.0`, built without `-Dsd-oxide=true`; without it the
differential tests are skipped, because a distribution's library of
another version answers differently):

- `tests/id128_differential.rs`, `tests/daemon_differential.rs`: the
  same generated calls into upstream's library and into ours, through
  `tools/oracle/libsystemd-driver.c`, one process per library: return
  values, what is written through out-parameters and into buffers, which
  variables are left in the environment, close-on-exec flags, and for the
  notification functions the datagrams, descriptors and credentials that
  arrive at a socket. Descriptors of every kind (files, FIFOs, sockets of
  each family and type, message queues, pidfds), valid and invalid
  environments, NULL where it may be passed. They build the library and
  the driver themselves (`SD_OXIDE_LIBSYSTEMD` names a directory that has
  both instead).
- `tests/journal_send_differential.rs`: the sending functions of
  sd-journal through the same driver, which defines `sendmsg()`,
  `connect()` and the functions that open files in front of the C
  library's and leads `/run/systemd/journal` to a directory of the test. So
  it needs no journald and no privilege, and the driver can make up what
  the kernel answers. Compared are the result, `errno` after the call, every
  datagram that arrives and, of a memfd that is passed, name, mode, seals
  and content. Generated fields, formats with arguments of every type,
  locations, namespaces and program names; in a second test the limits
  (1024 pieces, `LINE_MAX`, 1 MiB, a namespace whose path does not fit an
  address), every `errno` value as the kernel's answer to the message and
  to the memfd, no free descriptor, no memory, nobody listening; in a third every
  byte in a field, a namespace and the program's name.
- `tests/journal_socket.rs`: that there is one socket for all threads, and
  that `journal_fd_nonblock()`, which `systemd-coredump` uses in the
  swapped build, changes that one.
- `tests/bus_names_differential.rs`: generated and mutated signatures
  (nesting and length around the limits, dict entries in and out of
  arrays), names and paths (lengths around 255 and 65536 bytes) and all
  256 type codes, through v263's own functions and through ours. The
  internal functions are not symbols of `libsystemd.so.0`, so the
  oracle is `tools/oracle/bus-oracle.c`, compiled with the flags of the
  reference build's `test-bus-signature` and linked against that
  build's `libsystemd-shared` (`tools/oracle/build-bus-oracle.sh`; it
  builds nothing inside the build directory). The second test plants
  five bugs in our answers, three of them rules of the D-Bus
  specification that v263 does not follow, and fails unless the
  comparison notices each.
- `tests/json_differential.rs`: the JSON text layer
  (`sd_verified::json`, not yet behind an entry point of the library).
  Generated values in JSON text, with every kind of escape, number and
  white space, nesting around the limit of 2048, names that come twice,
  and one text in five damaged, go through v263's `sd_json_parse()` and
  back out through `sd_json_variant_format()` with seven sets of flags
  (`tools/oracle/json-oracle.c`, built like the bus oracle by
  `tools/oracle/build-json-oracle.sh`), and through ours. Compared are
  the return value, the line and column where reading stopped, and every
  byte of the text written. A second test reads each value back from our
  own text.
- `tests/bus_message_differential.rs`: messages through v263's
  `bus_message_from_malloc()` and its reading functions (the same
  oracle, command `parse`) and through `bus_message`. Both print the
  error, or the header as parsed and what five passes over the body
  give: every value from where parsing left off, again after a rewind,
  `skip()` value by value, one `skip()` with the whole signature, and
  each container entered without naming it, rewound, skipped through and
  left; after each pass the read position, the open containers and
  `at_end()`. The messages are generated ones of random signatures in
  both byte orders with header fields of every kind (some unknown, some
  wrong) and with file descriptors, the same with one to three
  mutations, and the 20 files of upstream's fuzz corpus
  `test/fuzz/fuzz-bus-message/` as they are and mutated. Five planted
  bugs have to be noticed.
- `tests/device_differential.rs`: generated trees that stand for `/sys`
  (devices in devices, uevent files of good, bad and boundary lines,
  `subsystem` and `driver` links that are right, absolute, dangling,
  files or directories, attributes of every kind and around the largest
  size that is read, database files with entries of every kind, links
  out of `/sys`, in circles and in chains around
  the 128 steps a path may take, and in half of the trees directories and
  files without some permissions, and in a quarter files of the database,
  which count when the tests are not run as root), and on
  each tree paths written every way, devices named by their number, by a
  subsystem and name and by a device id (`b8:1`, `+SUBSYSTEM:NAME`, `nx`),
  with random sequences of calls,
  through v263's library and through ours. v263's runs in
  `tools/oracle/device-oracle.c` (`build-device-oracle.sh`), which is
  linked against the reference build's `libsystemd.so.0` and redirects
  the library's file system calls on `/`, `/sys`, `/run` and `/other` into the
  generated directory; ours runs in the test, on `Tree::at()`. The
  results, the values and the order of errors must be the same; tags,
  device links, the three properties that list them, and the names of
  attributes and child devices are compared
  sorted. Apart from the trees: database files around the 64 MiB that
  upstream reads, and tags and links around the longest that are valid.
- `tests/login_differential.rs`: trees laid out like `/run/systemd`
  (files, empty files, directories and symbolic links under valid,
  hidden and invalid names; values of the right and the wrong kind in
  every form an environment file allows; bytes that are not UTF-8, NUL
  bytes) and every one of the 35 functions asked about users, sessions,
  seats and machines that have a file, have none, or have an invalid
  name, through v263's `libsystemd.so.0` and through `sd_login`. Each
  tree also has a `proc` with `cgroup` files for pid 1, `self` and four
  more processes (paths of slices, units, sessions and user managers in
  and out of order, below the root of pid 1 or not, with ` (deleted)`,
  and with lines of other hierarchies), and links `machines/unit:UNIT`;
  the 10 functions that take a pid are asked about those processes,
  missing ones and invalid pids, and the functions for sessions and
  seats about the caller's own (`NULL`), whose session most trees give a
  file that names a seat, sometimes one with a slash or `..` in it. The
  library has `/run/systemd` and `/proc` compiled in, so the oracle,
  `tools/oracle/login-oracle.c`, defines `fopen64()`, `opendir()`,
  `open64()`, `openat64()` and `readlinkat()` itself and puts the tree
  in the place of those prefixes; any other path fails with `EXDEV`. It
  needs no privileges and reads nothing of the host. It uses the public
  interface only (`tools/oracle/build-login-oracle.sh`). Files of about
  64 MiB, the most upstream reads, are compared too. Seven planted bugs
  have to be noticed. A second test runs the same oracle program with
  the Rust `libsystemd.so.0` in the place of v263's (`LD_LIBRARY_PATH`)
  and compares what the two print, so the exported functions are called
  from C with and without each result pointer, after asking the program,
  for both libraries, which file the functions are in; the program's
  `open64()`, `opendir()` and `readlink()` redirect what Rust's standard
  library opens just as they do upstream's calls. For the pidfd and
  socket functions the program makes the descriptor itself (of a child
  that waits, has exited or was reaped, of itself, or one that is no
  pidfd, not connected or not open) and shows the files of one of the
  tree's processes for that process. A third test asks these functions
  again on kernels the program stands in for with its own `getsockopt()`
  and `ioctl()`: without `SO_PEERPIDFD`, so that `SO_PEERCRED` is asked,
  without `PIDFD_GET_INFO`, so that the `fdinfo` of the pidfd is read,
  and with a descriptor that names another process, or one that is gone,
  after the files were read. Each must give answers, and none where the
  process changed. Not reached: a process that has no descriptor left
  for the pidfd of a peer. For the monitor the program makes one for a
  category, looks at the descriptor (open, close-on-exec, non-blocking,
  inotify), moves a file into one of the tree's directories and deletes
  it, then a hundred more, and prints after each step whether the
  descriptor is readable and what the flush returns. Every function has
  to succeed at least once in the second test, one call in ten in all,
  and twenty monitors have to see their file.
- `tests/cabi.rs`: the argument types and the functions that make no
  system call, from Rust. `tools/miri.sh` runs it under Miri. Miri cannot
  run `sys.rs` (calls into the C library), so the system call wrappers
  are covered by the differential tests only.
- upstream's tests on the swapped build, next to the same tests on a
  build without the option (`swap-tests` in the statistics): all of
  `meson test`, which includes `test-daemon`, `test-id128`,
  `test-libsystemd-sym` and everything that calls `sd_notify()` or reads
  the machine ID. (`test-hmac` and `test-sha256` test upstream's C, which
  is not swapped: other C code still calls it.) A build with
  `-Db_sanitize=address` runs `test-daemon`, `test-id128`, the
  `test-bus-*` that need no bus (`-signature`, `-marshal`, `-address`,
  `-match`, `-objects`, `-vtable`, `-introspect`) and `fuzz-bus-message`
  on the 20 files of `test/fuzz/fuzz-bus-message/`; in a
  container without ptrace the leak checker has to be off
  (`ASAN_OPTIONS=detect_leaks=0`).
- `tools/libsystemd-programs.py REF_BUILD SWAPPED_BUILD`: real programs.
  Upstream's example `man/id128-app-specific.c` and a small
  socket-activated service (`tools/oracle/libsystemd-example.c`) linked
  against the partial library alone and run with each library;
  `systemd-notify` and `systemd-socket-activate` of the swapped build
  next to those of the reference build, with a socket of the script as
  `$NOTIFY_SOCKET`.

- `tests/fork_safety.rs`: see "After `fork()`" below.

**After `fork()`.** A program with several threads may fork and call the
library in the child before `exec()`. The C does nothing there that could
wait for another thread, except what the C library does itself, and the
Rust must not add to that. It reads the environment with the C library's
`getenv()` and `secure_getenv()` and removes variables with its
`unsetenv()` (`sys::env()`, `sys::secure_env()`, `sys::env_unset()`), each
where upstream calls the same function; `std::env` is not used, because it
takes a lock of Rust's standard library that a thread missing in the child
may hold forever. `tests/fork_safety.rs` forks a process in which four
threads hold that lock almost all the time and calls `sd_listen_fds()`,
`sd_listen_fds_with_names()`, `sd_watchdog_enabled()`, `sd_notify()`,
`sd_pid_notify()`, `sd_pid_notify_with_fds()`,
`sd_id128_get_invocation()` and `sd_id128_get_invocation_app_specific()`
in the child, 100 times; with `std::env` in the library the first child
hangs. What else was looked at, in all of the crate and what it calls of
`sd-verified` and `sd-unit-file`:

- no lock, `Once`, lazily initialised static or hash map anywhere; the
  only statics are the per-thread caches of the three IDs, which are
  `const`-initialised `Cell`s without destructor, as upstream's
  `thread_local` variables are, and like them are inherited by the child;
- the process ID is `getpid()` on every call (`sys::pid()`), not a cached
  value, where upstream has a cache that it resets in the child;
- files are opened with `std::fs`, which takes no lock; times are
  `clock_gettime()`;
- memory: the Rust allocates with `malloc()` where upstream works in
  place: a copy of each variable read, the path of `$NOTIFY_SOCKET`, the
  names of `sd_listen_fds_with_names()`. glibc's `malloc()` is usable in
  the child of a fork, but it is not async-signal-safe, and upstream's
  `sd_listen_fds()` and `sd_watchdog_enabled()` do not call it. So in a
  signal handler, or in a forked child with a C library whose `malloc()`
  is not usable there, these are not as safe as the C;
- a panic would write through a lock of the standard library. The
  verified code is proved not to panic, the workspace lints deny `unwrap`,
  `expect` and `panic!`, and the build ends the process on a panic
  (`panic = "abort"`); nothing formats or prints;
- `unsetenv()` takes glibc's own lock of the environment, in upstream's C
  as here: a child forked while another thread is inside `setenv()` waits
  on it in both;
- the sd-bus functions of `sd_bus.rs` read their argument and nothing
  else: no environment, no allocation, no lock;
- `sd_journal_sendv()`, `sd_journal_sendv_with_location()` and the
  functions for the stream allocate nothing and take no lock. The child
  sends on the socket of its parent, as in upstream's C. Of the other
  sending functions only `sd_journal_send()` and its `_with_location` form
  allocate, as upstream's do;
- the sd-login functions of `sd_login.rs` read files, directories and
  links with `std::fs` and allocate, where upstream reads them with
  stdio and allocates too;
- the sd-path functions of `sd_path.rs` read the environment with the C
  library's `secure_getenv()` and `getenv()`, ask the user database
  with `getpwuid_r()`, which may take locks of the C library as it does
  under upstream's code, and allocate.

So all 32 functions of sd-daemon and sd-id128 are as safe after `fork()`
as upstream's with glibc, with the one difference in the use of
`malloc()` named above, and the sd-login functions need what upstream's
need, a `malloc()` that is usable there. `tests/fork_safety.rs` does not
call the sd-login functions.

Not covered: `sd_id128_get_machine()` with a machine ID present (the
test machine has no `/etc/machine-id`, and the function reads no other
path; what it does with the file's contents is `id128::read_contents()`,
proved against its specification and unit-tested);
`sd_id128_get_invocation()` from the kernel keyring; `sd_booted()` on a
booted system; `AF_VSOCK` notification sockets beyond the parsing of the
address; sending credentials for another process, which needs privilege.

**The libsystemd track** has the same two numbers for a second, separate
scope: the public library `libsystemd.so.0`. The summary prints them after
the ones above, `tools/stats.sh` records them as a second `converted` row
(corpus `upstream v263 public libsystemd.so.0`), a second `verified` row
(corpus `sd-oxide libsystemd crates`) and one `exported-api` row per API,
and its port map is `port-map-libsystemd.tsv`, in the format of
`port-map.tsv`.

- In scope: every `.c` and `.h` file of `src/libsystemd` (tests left out
  as above), and the sources outside it that the exported symbols need,
  each with the header of its name. Those are
  `tools/libsystemd-public-scope.txt`, derived from the build: the library
  is linked from all of `libsystemd_static.a` and what that needs of
  `libbasic.a` (the objects of `src/basic` and `src/fundamental`) and
  `libc-wrapper.a` (`src/libc`); starting from the 27 objects that define
  the 910 symbols of `src/libsystemd/libsystemd.sym`, undefined symbols
  are followed to the objects that define them, one object at a time. That
  reaches 68 of the 79 objects of libsystemd, 113 of the 135 of libbasic
  (108 sources of `src/basic`, 4 of `src/fundamental`, one object the
  build generates) and 10 of the 17 of libc-wrapper: 190 sources.
  `tools/progress.py --public-libsystemd-scope BUILD` recomputes the file.
  The 11 libsystemd sources not reached (`sd-network`, `sd-resolve`,
  journal verification and a few more, none of which exports a symbol)
  are in the scope all the same, as part of `src/libsystemd`.
- At v263 that is 5491 functions and 98433 lines in 288 files with
  functions. The two scopes overlap: 5102 of those functions (90345 lines)
  are rows of `port-map.tsv` as well, and a function in both counts in
  both, with the same status. What only this scope has is 41 files of
  `src/libsystemd` that PID 1 does not reach, and `src/libc`, whose
  syscall wrappers are almost all defined by a macro and so are not rows.
- An annotation may name a function of either scope. The swapped set is
  one set for both (`swapped_functions()` in the script).
- The summary also lists the exported symbols by API, which is the
  directory of `src/libsystemd` whose file defines the function
  (`sd-daemon`, `sd-id128`, `sd-bus`, ...): how many are exported, and of
  those ported, tested and swapped. Three of the 910 symbols are not rows
  of the port map and can only count as exported: the variable
  `sd_bus_object_vtable_format`, and `sd_json_variant_type_to_string()`
  and `_from_string()`, which a macro defines.
- Verified, for this track, is counted over the Rust the library is made
  of: every module of the crates in `LIBSYSTEMD_TRACK_CRATES`
  (`crates/libsystemd`) and the modules of the other crates that they
  name (`sd_verified::hex`), followed through those crates
  (`crate::bytes`). The levels are the ones above; the properties are
  counted once, for all crates.
