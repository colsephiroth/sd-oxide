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

## 4. A path of `PATH_MAX - 1` bytes escapes to a name that does not unescape

- **Where:** `src/basic/unit-name.c`, `unit_name_path_escape()` and
  `unit_name_path_unescape()`, with `path_is_valid_full()` in
  `src/basic/path-util.c`; v263.
- **Input:** a relative, normalized path of exactly 4095 bytes, such as 16
  components of 255 `a` joined by `/`.
- **Upstream:** `systemd-escape -p` accepts it (the path is under
  `PATH_MAX`) and drops nothing, since there is no leading slash.
  `systemd-escape -p -u` on the result fails with `-EINVAL`: it puts a slash
  in front, which makes 4096 bytes, and `path_is_normalized()` refuses that.
  With the slash already there (`/aaa…`, 4096 bytes) escaping fails too.
- **Expected:** unescaping accepts everything escaping produces. Found while
  trying to prove just that with Verus: the round trip only holds up to the
  final `path_is_normalized()` check.
- **Status:** confirmed against 263. Harmless in practice: a unit name is at
  most 255 bytes. Probably not worth filing.

## 5. Unescaping accepts spellings that escaping never produces

- **Where:** `src/basic/unit-name.c`, `unit_name_unescape()`, v263.
- **Input:** `a\x2fb`, `\x41`, `\x2d`, `\x2F`.
- **Upstream:** `systemd-escape -u` prints `a/b`, `A`, `-`, `/`. Any byte may
  be written as `\xNN`, in either case of hex digit, so several names
  unescape to the same string and `escape(unescape(e)) == e` does not hold.
  `\x2f` gives a slash without going through `-`; with `-p`, `a\x2fb`
  becomes `/a/b`.
- **Expected:** nothing documents unescaping as strict, and
  `unit_name_path_unescape()` re-checks its result with
  `path_is_normalized()`, so `\x2f` cannot smuggle in `//` or `..`. Only
  `unescape(escape(x)) == x` can be specified, not the other direction.
- **Status:** probably intentional. Confirmed against 263.

## 6. Which drop-in wins between a unit's names depends on hash order

- **Where:** `src/shared/dropin.c`, `unit_file_find_dropin_dirs()`, which
  walks the `aliases` set with `SET_FOREACH`; the set comes from
  `unit_file_find_fragment()` and `add_names()` in `src/shared/unit-file.c`
  through `unit_find_paths()` in `src/systemctl/systemctl-util.c`; v263.
- **Input:** two drop-ins with the same file name in the `.d` directories of
  two names of one unit. With aliases: `a.service`, symlinks `b.service` and
  `c.service` to it, and `a.service.d/10-x.conf`, `b.service.d/10-x.conf`,
  `c.service.d/10-x.conf`. Without any symlink: `a-b@.service`,
  `etc/a-@.service.d/50-z.conf` and `run/a-.service.d/50-z.conf`, asking for
  `a-b@zz.service`; here the second name is the template `a-b@.service`,
  which `add_names()` adds to the names of every instance.
- **Upstream:** `conf_files_list_strv()` keeps the first directory that has a
  file name, and the directories are ordered by the set's iteration order,
  which follows a per-process random hash seed. 30 runs of
  `systemctl cat b.service` printed the drop-in of `a`, `b` and `c` 9, 14 and
  7 times; 30 runs of `systemctl --global cat a-b@zz.service` printed the
  one below `etc` 21 times and the one below `run` 9 times.
- **Expected:** the same answer on every run. In the second case also `etc`
  before `run`, as the search path has it: the template's directories are
  searched as a separate name, so a directory later in the path can win.
  PID 1 passes the unit's id as `name`, which is searched first, so there
  only the order among the other aliases is random.
- **Status:** confirmed against 263. sd-oxide searches the name asked for
  first and the other names sorted.

## 7. The comment in `unit_file_find_fragment()` names the wrong unit file

- **Where:** `src/shared/unit-file.c`, `unit_file_find_fragment()`, the
  comment with the examples; v263.
- **Input:** `foo@.service`, `foo@inst.service`, and a symlink
  `foo-alias@.service` to `foo@.service`; ask for `foo-alias@inst.service`.
- **Upstream:** the comment says `foo-alias@inst.service → …/foo@inst.service,
  {foo@inst.service, foo-alias@inst.service}`. `systemctl cat` and
  `systemd-analyze unit-files` in 263 give `…/foo@.service`: the instance has
  no entry of its own, the lookup falls back to the template
  `foo-alias@.service`, and the alias found there leads to `foo@.service`
  without looking for `foo@inst.service`. The two lines above it also leave
  out the template name, which is in the set for every instance.
- **Expected:** comment and code agree. If the comment is right, an instance
  reached through a template alias misses its own unit file.
- **Status:** confirmed against 263.

## 8. `unit_file_build_name_map()` resolves the search directories outside the root

- **Where:** `src/shared/unit-file.c`, `unit_file_build_name_map()`:
  `chase(*dir, /* root= */ NULL, 0, &resolved_dir, NULL)`; v263.
- **Input:** a root directory (`--root=`) in which a search directory, or a
  directory above it, is an absolute symlink, such as
  `ROOT/etc/systemd/system → /srv/units`.
- **Upstream:** the search path already has the root in front, and it is
  followed without a root, so the symlink leads to `/srv/units` on the host
  and not to `ROOT/srv/units`. Symlinks of unit files are resolved with
  `lp->root_dir` a few lines below.
- **Expected:** symlinks stay below the root, as for the unit files.
- **Status:** suspected. Read in the source; not run, since `systemctl cat`
  refuses `--root=` and `systemd-analyze unit-files` has no such option.

## 9. `%f` fails for any unit whose name merely looks hashed

- **Where:** `src/basic/unit-name.c`, `unit_name_to_path()`, which refuses
  with `-ENAMETOOLONG` when `unit_name_is_hashed()` says yes; reached from
  `specifier_filename()` in `src/core/unit-printf.c`; v263.
- **Input:** a short, ordinary unit whose prefix ends in `_` and sixteen
  lowercase hex digits, such as `backup_0123456789abcdef.service`, with
  `ExecStart=/bin/echo %f`.
- **Upstream:** `unit_name_is_hashed()` only looks at the last 17 bytes of
  the prefix, not at the length, so this 31 byte name counts as a hashed
  long name. `systemd-analyze verify` in 263 prints `Failed to resolve unit
  specifiers in '%f': File name too long` and `Unit configuration has fatal
  error, unit will not be started`. `backup_0123456789abcdeg.service` gives
  `/backup_0123456789abcdeg`, and so does the instance
  `x@backup_0123456789abcdef.service`, whose `%f` comes from the instance
  and skips the check.
- **Expected:** only names that `unit_name_hash_long()` can have produced
  are refused: those are always `UNIT_NAME_MAX - 1` bytes long.
- **Status:** confirmed against 263. sd-oxide does the same.

## 10. `%T` and `%V` ignore `$TMPDIR` for a root of `/`, which other specifiers treat as no root

- **Where:** `src/shared/specifier.c`, `specifier_tmp_dir()` and
  `specifier_var_tmp_dir()`: `if (root)`; v263.
- **Input:** `specifier_printf()` with `system_and_tmp_specifier_table`, the
  root `/` (or the empty string) and `TMPDIR=/some/dir`; the text `%T %V`.
- **Upstream:** `/tmp /var/tmp`. With a `NULL` root it is `/some/dir
  /some/dir`. `specifier_machine_id()` and the os-release specifiers go
  through `empty_or_root()` and read the host's files for both.
- **Expected:** one meaning of "no root" for all specifiers of a table.
- **Status:** confirmed against 263 through `tools/oracle/unit-oracle.c`
  (`generic - 2f ...`). Whether a caller passes `/` unnormalized was not
  checked; unit files are not affected, their root is always `NULL`.

## 11. A backslash before a carriage return is kept inside double quotes in env files

- **Where:** `src/basic/env-file.c`, `parse_env_file_internal()`, state
  `DOUBLE_QUOTE_VALUE_ESCAPE`: `else if (c != '\n')`; v263.
- **Input:** an os-release with `ID="a\<CR>b"`, and for comparison
  `VERSION_ID=a\<CR>b` and `BUILD_ID="a\<LF>b"`.
- **Upstream:** `%o` is `a\<CR>b`, backslash and carriage return kept; `%w`
  and `%B` are `ab`. Everywhere else in the function a line ends at any of
  `NEWLINE` (`"\n\r"`), and the unquoted state `VALUE_ESCAPE` eats an escaped
  `\r` like an escaped `\n`. A file with CRLF line ends and a continuation
  line inside double quotes keeps `\`, CR and LF in the value.
- **Expected:** `strchr(NEWLINE, c)` here too, or `\n` only in both escape
  states.
- **Status:** confirmed against 263 with `$SYSTEMD_OS_RELEASE`. Probably an
  oversight, and harmless.

## 12. `%L` is simplified in the user manager, `%S`, `%C`, `%E`, `%D` and `%t` are not

- **Where:** `src/libsystemd/sd-path/sd-path.c`, `get_path_alloc()`, which
  calls `path_simplify_full()` only when a suffix is given;
  `manager_setup_prefix()` in `src/core/manager.c` passes the suffix `log`
  for the logs directory alone; v263.
- **Input:** a user manager with `XDG_STATE_HOME=/a//b/./c/`,
  `XDG_CACHE_HOME=/a/../b`, `XDG_CONFIG_HOME=//x`.
- **Upstream:** `%S` is `/a//b/./c/`, `%L` is `/a/b/c/log`, `%C` is
  `/a/../b`, `%E` is `//x`: the variables are taken as they are, checked
  only for a leading slash, and one of the five directories is cleaned up.
- **Expected:** all of them simplified, or the docs saying the variables are
  used verbatim.
- **Status:** confirmed against 263. Cosmetic.

## 13. A line that is not valid UTF-8 fails the whole file, with a message that says it is ignored

- **Where:** `src/shared/conf-parser.c`, `parse_line()`:
  `return log_syntax_invalid_utf8(unit, LOG_WARNING, filename, line, l);`,
  and `config_parse()`, which returns on any negative result; v263.
- **Input:** `bad.service` with `Description=a\xffb` as line 2 of `[Unit]`,
  then a valid `[Service]` with `ExecStart=/bin/true`.
- **Upstream:** logs `bad.service:2: String is not UTF-8 clean, ignoring
  assignment: …`, then stops reading the file: `log_syntax_invalid_utf8()`
  returns `-EINVAL`, and `systemd-analyze verify` ends with `Unit bad.service
  failed to load properly, please adjust/correct and reload service manager:
  Invalid argument`.
- **Expected:** what the message says, the one line ignored and the rest of
  the file read. That is what the same call does in the value parsers of
  `conf-parser.c`, which log it and then `return 0`. `parse_line()` passes
  the result on, unlike its other warnings (missing `=`, unknown section).
- **Status:** confirmed against 263.

## 14. The byte order mark is removed from the first line that has one, not only from the first line

- **Where:** `src/shared/conf-parser.c`, `config_parse()`: `bom_seen` is set
  only when a line starts with the BOM, so every line is tested until one
  does; v263.
- **Input:** a unit file whose third line is `\xef\xbb\xbf[Service]`.
- **Upstream:** removes the three bytes and reads `[Service]`, so the unit
  loads. With a BOM also in front of a later `ExecStart=`, that one stays:
  `Unknown key '\ufeffExecStart' in section [Service], ignoring.`
- **Expected:** a BOM is a mark at the start of a file. On any other line it
  would be part of the key (or make the section header invalid), as it is
  for the second one.
- **Status:** confirmed against 263. Harmless; probably an oversight
  (`bom_seen = true` missing for a first line without a BOM).

## 15. `read_line_full()` refuses a line of exactly `limit` bytes, and "Line too long" names the line before

- **Where:** `src/basic/fileio.c`, `read_line_full()`: `if (n >= limit)
  return -ENOBUFS;` comes before each read, also before the one that would
  find the end of the line. `src/shared/conf-parser.c`, `config_parse()`
  logs `"%s:%u: Line too long"` before `line++`. v263.
- **Input:** a unit file with a line of exactly `LONG_LINE_MAX` (1048576)
  bytes before its newline.
- **Upstream:** `systemd-analyze verify` fails with `No buffer space
  available`; with 1048575 bytes the unit loads. The line number in the
  message is that of the last line read, one less than the long line's (0
  for the first line of a file).
- **Expected:** the comment in `read_line_full()` says "limit is the maximum
  numbers of characters in the returned string", which a line of exactly
  that many bytes does not exceed; and the message should name the line
  that is too long.
- **Status:** the limit is confirmed against 263; the line number is read in
  the source (the message is only logged with `CONFIG_PARSE_WARN`).

## 16. `systemctl show` fails for a never-started unit with `StateDirectoryAccounting=yes`

- **Where:** `src/core/dbus-execute.c`, `property_get_quota_usage()` returns
  the error of `unit_get_exec_quota_stats()` (`src/core/unit.c`), which opens
  the first directory of the list with `xopenat()`. v263.
- **Input:** a service with `StateDirectory=foo` and
  `StateDirectoryAccounting=yes` (or `Cache`/`Logs`, or a `…DirectoryQuota=`)
  that has not run, so `/var/lib/foo` is not there.
- **Upstream:** `systemctl show foo.service` prints nothing and fails with
  `Failed to get properties: No such file or directory`: one unreadable
  property fails `GetAll` for the unit.
- **Expected:** `StateDirectoryQuotaUsage` reads as unset (both values
  `UINT64_MAX`), as it does when no directory is configured, and the other
  properties are shown.
- **Status:** confirmed against 263 (`systemctl` 263 talking to a 263 manager
  over its private socket).

## 17. `parse_size()` takes a minus sign after `\v` or `\f`

- **Where:** `src/basic/parse-util.c`, `parse_size()`: it skips `WHITESPACE`
  (space, tab, newline, carriage return), calls `strtoull()`, and then
  refuses a negative number with `if (*p == '-') return -ERANGE`. `strtoull()`
  skips everything `isspace()` accepts, so after a vertical tab or form feed
  `p` does not point at the sign. v263.
- **Input:** `MemoryMax=\v-18446744073709540000`, `MemoryLow=\f-18446744073709551611K`
  (with the control characters themselves).
- **Upstream:** `MemoryMax=11616` and `MemoryLow=5120`: the negated value
  modulo 2^64.
- **Expected:** refused like `MemoryHigh=-5` is.
- **Status:** confirmed against 263. `safe_atou_full()` and friends check for
  the sign after skipping the same characters `strtoull()` skips.

## 18. `parse_size()`'s overflow check wraps for `18446744073709551615` with a fraction

- **Where:** `src/basic/parse-util.c`, `parse_size()`:
  `if (l + (frac > 0) > ULLONG_MAX / table[i].factor) return -ERANGE;`.
  With `l == ULLONG_MAX` and a fraction the left side wraps to 0. v263.
- **Input:** `MemorySwapMax=18446744073709551615.5K`.
- **Upstream:** `MemorySwapMax=18446744073709551104` (`l * 1024` wrapped,
  plus 512).
- **Expected:** `-ERANGE`, as for `18446744073709551615K`.
- **Status:** confirmed against 263.

## 19. `PIDFile=` with a refused path fails the whole unit

- **Where:** `src/core/load-fragment.c`, `config_parse_pid_file()`:
  `r = path_simplify_and_warn(…); if (r < 0) return r;`. The other path
  settings return 0 there, which ignores the line; a negative return from a
  parser without `CONFIG_PARSE_RELAXED` ends the parse of the file. v263.
- **Input:** `PIDFile=/proc/foo` (or `/sys/…`, `/dev/…`, or a path with `..`)
  in a service.
- **Upstream:** the unit's load state is `error` (`Invalid argument`), where
  `ReadWritePaths=`, `WorkingDirectory=` and the rest log "ignoring" and
  load the unit.
- **Expected:** the line is ignored, as its log message says.
- **Status:** confirmed against 263.

## 20. `WatchdogUSec` reads as `infinity` until the service has been started

- **Where:** `src/core/dbus-service.c`, `property_get_watchdog_usec()` →
  `service_get_watchdog_usec()` (`src/core/service.h`) reads
  `watchdog_original_usec`, which `service_init()` sets to `USEC_INFINITY`
  and which is copied from `watchdog_usec` only when the service is started
  (`src/core/service.c`). v263.
- **Input:** a loaded, never started service with `WatchdogSec=30`.
- **Upstream:** `systemctl show -p WatchdogUSec` says `infinity`; the
  varlink description of the same unit reports `watchdog_usec` (30s).
- **Expected:** the configured value, as for the other timeouts.
- **Status:** confirmed against 263 for D-Bus; the varlink side is read in
  the source.

## 21. One argument with a colon makes `systemd-analyze verify` look at none of them

- **Where:** `src/analyze/analyze-verify.c`, `process_aliases()`: every
  argument with a `:` is taken as `FILE:ALIAS` and copied; when the copy
  fails, `verify_units()` returns before any unit is loaded. v263.
- **Input:** `systemd-analyze verify a.service 'systemd-backlight@backlight:acpi_video0.service'`
  with both found on the unit path (the second is a name the backlight
  rules really make).
- **Upstream:** only `Couldn't process aliases: No such file or directory`;
  nothing is said about `a.service`.
- **Expected:** probably intentional for the `FILE:ALIAS` form, but a unit
  whose name has a colon cannot be verified by name at all, and the message
  does not say which argument it is about.
- **Status:** confirmed against 263.

## 22. Booleans: `y`, `n`, `t` and `f` are accepted and not documented

- **Where:** `src/basic/parse-util.c`, `parse_boolean()`, against
  `man/systemd.syntax.xml`, "Boolean arguments used in configuration files
  can be written in various formats": it names `1`, `yes`, `true`, `on` and
  `0`, `no`, `false`, `off`. v263.
- **Input:** `RemainAfterExit=T`, `GuessMainPID=F`, `PrivateNetwork=Y`,
  `NoNewPrivileges=oN`.
- **Upstream:** all four are taken (yes, no, yes, yes): the code also knows
  `y`, `t`, `n` and `f`, and compares without regard to case, which the page
  does not say either.
- **Expected:** the page lists what is accepted, or says the list is not
  complete.
- **Status:** confirmed against 263. Documentation only; in `parse.rs` the
  set of words is proved (`parse_boolean_spec()`, `lemma_boolean_case()`).

## 23. Sizes: `P`, `E`, `B`, fractions and sums are accepted where the pages name `K`, `M`, `G`, `T`

- **Where:** `src/basic/parse-util.c`, `parse_size()`, as
  `config_parse_memory_limit()` uses it, against
  `man/systemd.resource-control.xml`, `MemoryMin=` to `MemoryZSwapMax=`: "If
  the value is suffixed with K, M, G or T, the specified memory size is
  parsed as Kilobytes, Megabytes, Gigabytes, or Terabytes (with the base
  1024)". (`man/systemd.exec.xml` does name P and E for `Limit*=`.) v263.
- **Input:** `MemoryMax=1P`, `MemoryMin=2B`, `MemoryLow=1.5G`,
  `MemoryHigh=1G 512M`, `MemorySwapMax=512M 1G`.
- **Upstream:** 1125899906842624, 2, 1610612736 and 1610612736; the last is
  refused with "Invalid argument", because the suffixes of a sum must come in
  falling order. None of this is in the page.
- **Expected:** the page describes the syntax `parse_size()` takes, as
  `systemd.time(7)` does for time spans.
- **Status:** confirmed against 263. Documentation only.

## 24. Time spans: fractions, `µs` (U+00B5) and the `INT64_MAX` limit are not in `systemd.time(7)`

- **Where:** `src/basic/time-util.c`, `parse_time()` and
  `extract_multiplier()`, against `man/systemd.time.xml`, "Parsing Time
  Spans". v263.
- **Input:** `RestartSec=1.5h`; `RuntimeMaxSec=3µs` with the micro sign
  U+00B5 (the page writes `μs` with the Greek letter U+03BC, the code takes
  both); `TimeoutStartSec=9223372036854775808us`.
- **Upstream:** 1h 30min; 3us; and "Numerical result out of range" for the
  third, which is 2^63 microseconds, half of what the 64 bit result could
  hold: the number is read with `strtoll()`. The page mentions neither
  decimal fractions nor the second spelling nor a limit, and `infinity` is
  described with the single settings only.
- **Expected:** the page names fractions and `infinity`; the limit is
  probably fine as it is, a number that large having no use.
- **Status:** confirmed against 263. Documentation only.

## 25. systemd.syntax(7) says quotes only count at the edges of an item; `extract_first_word()` takes them anywhere

- **Where:** `man/systemd.syntax.xml`, "Quoting": "the opening quote may
  appear only at the beginning or after whitespace that is not quoted, and
  the closing quote must be followed by whitespace or the end of line".
  `src/basic/extract-word.c`, `extract_first_word()` with
  `EXTRACT_UNQUOTE`: a quote opens and closes wherever it stands. v263.
- **Input:** `a"b c"d e`, and `"a b"c d`.
- **Upstream:** the words `ab cd`, `e`, and `a bc`, `d`: a quote in the
  middle of a word starts a quoted part, and what follows the closing quote
  is still the same word.
- **Expected:** by the man page, `a"b`, `c"d`, `e` with the quotes kept (or
  an error), and no word made of a quoted and an unquoted part.
- **Status:** confirmed against 263 (`extract_first_word()` from the 263
  build, flags `EXTRACT_UNQUOTE`). The code is probably what is meant (shell
  behaviour); the man page is stricter than the code. `docs/properties/words.md`
  has it as contradicted.

## 26. systemd.syntax(7) says a line ending in a backslash is continued; one ending in two is not

- **Where:** `man/systemd.syntax.xml`: "Lines ending in a backslash are
  concatenated with the following line while reading and the backslash is
  replaced by a space character." `src/shared/conf-parser.c`,
  `config_parse()`: the line continues only if the backslash is itself not
  escaped, that is, after an odd number of backslashes. v263.
- **Input:** a service file with `ExecStart=/bin/echo a\\` (two
  backslashes), then a line ` garbage`.
- **Upstream:** `systemd-analyze verify` says `:3: Missing '=', ignoring
  line.`: the second line was not joined to the first. With one backslash
  it is joined and there is no message.
- **Expected:** nothing else from the code, but the man page does not say
  that a doubled backslash at the end of a line is a backslash and not a
  continuation; its Quoting section only says "any backslashes should be
  doubled".
- **Status:** confirmed against 263. A gap in the documentation, not a bug
  in the code. `docs/properties/lexer.md` has it as contradicted;
  `lexer::lemma_escaped` proves the odd/even rule for our port.

## 27. systemd.unit(5) calls unit name escaping "fully reversible" and its results "valid unit names"; the empty string and relative paths are neither

- **Where:** `man/systemd.unit.xml`, "String Escaping for Inclusion in Unit
  Names": the escaping maps "strings containing arbitrary byte values
  (except NUL) into valid unit names", and "is fully reversible, as long as
  it is known whether the escaped string was a path".
  `src/basic/unit-name.c`, `unit_name_escape()` and
  `unit_name_path_escape()`. v263.
- **Input:** the empty string; with `--path`, the empty string and
  `foo/bar`.
- **Upstream:** `systemd-escape ''` prints an empty line, and no unit name
  can have an empty prefix. `systemd-escape --path ''` prints `-`, which
  unescapes to `/`; `systemd-escape --path foo/bar` prints `foo-bar`, which
  unescapes to `/foo/bar`. For both `--path` cases the tool itself warns
  "escaping is likely not going to be reversible".
- **Expected:** the man page to name the exceptions: the empty string, and
  for paths everything that is not an absolute, normalized path (it does
  say that leading, trailing and duplicate slashes are dropped).
- **Status:** confirmed against 263 (`systemd-escape`). Documentation only;
  the tool knows. What does hold is proved: `escape::lemma_roundtrip`,
  `escape::lemma_path_roundtrip` and `name::lemma_escape_is_prefix` in
  `docs/properties/escape.md`.
