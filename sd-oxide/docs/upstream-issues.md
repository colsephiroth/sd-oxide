# Possible upstream issues

Things in upstream systemd that look like bugs, inconsistencies or
undocumented oddities, found while porting. Nothing here has been reported
upstream; Cole verifies each one first.

A bug that could be used to do harm does not go here: see "Bugs that stay
private" in [`../CONTRIBUTING.md`](../CONTRIBUTING.md) before you add an entry.

Each entry names the upstream file and function, the input that shows it,
what upstream does against what its docs or the rest of its code lead one to
expect, the version, and a status.

## Evidence bar

Maintainers' time is not ours to spend. An entry is ready to file only when
it has all of:

1. **A reproducer** in [`../upstream-repro/`](../upstream-repro/README.md)
   that shows the problem from scratch on a clean v263 build, with the exact
   commands and their output saved under `results/`.
2. **The same script run against current upstream main**, so that nothing
   already fixed is reported.
3. **Why it is a bug**: the man page passage it contradicts, or the sibling
   code that handles the same case differently, with exact source lines.
   Without that it stays "possibly intended".
4. **Impact** in one sentence: who it hurts and how. Cosmetic and
   documentation-only entries are batched or dropped.
5. **A check that upstream does not know it already** (issue tracker and
   git log), with the search terms.
6. **Cole's review.**

Statuses, in order:

- **suspected**: read in the source or seen in a port, not yet run against 263
- **confirmed against 263**: seen with a v263 build, by hand or in a test
- **reproduced**: has a reproducer script and a saved transcript
- **still present on main** / **fixed on main** (with the commit, if found):
  the reproducer's verdict on the main commit named
- **ready to file**: all six points met. Only Cole sets this.
- **filed**: reported upstream (with a link)

"known upstream: LINK" is added to any status when an upstream issue or
pull request already covers it. An entry that turns out to be intended,
not reproducible or trivial is marked **demoted**, with the reason, and
kept so that it is not found again.

Entries that are probably intentional are kept too, marked as such, so they
can be checked once and then dropped.

Several people and their sessions append to this file. Re-read it before each
edit and add new entries at the end. A new entry takes the number after the
highest one used here or in an open pull request. If two pull requests still
use the same number, the one that merges second takes a new one, in the entry,
the names of its files in `upstream-repro/` and every place that cites it.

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
  **Demoted** (2026-12-20): the function has one caller,
  `src/login/logind-user.c:77`, which passes `user.slice` and a decimal
  UID, so no caller can make it build a name that is too long (the same on
  main `d478e6a6fd` (2026-12-20)). A missing check without a way to reach it is
  not worth a report; at most a line in somebody's cleanup patch.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

## 6. Which drop-in wins between a unit's names depends on hash order

- **Where:** `src/shared/dropin.c:365-369`, `unit_file_find_dropin_dirs()`
  (the same lines at v263 and at main `d478e6a6fd`): the directories of
  `name` first, then `SET_FOREACH(n, aliases)`. The manager passes `u->id,
  u->aliases` (`src/core/load-dropin.c:19-35`); `systemctl` without a
  manager passes `/* name= */ NULL, names`
  (`src/systemctl/systemctl-util.c:610-612`, `unit_find_paths()`), where
  `names` holds every name of the unit, for an instance also its template.
  A `Set` is walked in the order of a hash whose key is random per process
  (`src/basic/hashmap.c:802-803`, `shared_hash_key_initialize()`).
- **Input:** two drop-ins with the same file name in the `.d` directories of
  two names of one unit. (1) `a.service` with the symlinks `b.service` and
  `c.service`, and `b.service.d/10-x.conf`, `c.service.d/10-x.conf`.
  (2) No symlink: `t@.service`, `t@zz.service.d/50-z.conf` in the first
  directory of the unit path and `t@.service.d/50-z.conf` in the second.
- **Upstream:** `conf_files_list_strv()` keeps the first directory that has
  a file name, so the order of the directories decides. (1) The manager
  itself (40 runs of `systemd --user --test`) used the drop-in of `b` 19
  times and that of `c` 21 times: which setting is in effect changes from
  one start of the manager to the next. (2) 40 runs of `systemctl --global
  cat t@zz.service` printed the instance's drop-in 23 times and the
  template's 17 times, where the manager uses the instance's every time.
- **Why it is a bug:** for (2), systemd.unit(5), "Description"
  (`man/systemd.unit.xml:208-211`): "For instantiated units, this logic
  will first look for the instance `.d/` subdirectory (e.g.
  `foo@bar.service.d/`) and read its `.conf` files, followed by the
  template `.d/` subdirectory". For (1) the page only says "dropins for the
  aliased name and all aliases are loaded" (`:223-224`) and gives no order
  between aliases, but no order is not the same as a different one each
  time; the sibling is the same function's own handling of `name`, which is
  put first on purpose.
- **Impact:** a unit with two aliases whose drop-in directories hold a file
  of the same name gets one or the other at random on each boot, and
  `systemctl cat`/`edit` with `--global` or `--root=` (and for template
  names) can show a different drop-in than the manager uses; both need an
  unusual layout, so few people are hit, but those who are cannot find out
  why.
- **Might be intended?** No. Nothing in the history says the order is meant
  to be arbitrary: `4562c35527` (2020-05-27, "core: store unit aliases in a
  separate set", PR #15940) put the unit's id in front and left the other
  names in a set, as they had been before. An oversight with little reach.
- **Known upstream:** none found. Searched issues and PRs for `drop-in
  alias order random`, `dropin alias`, `drop-in order aliases symlink`,
  `unit_file_find_dropin_dirs`, `systemctl cat template drop-in instance
  order`, `alias drop-in random OR nondeterministic`.
- **Reproducer:** `upstream-repro/06-dropin-order-between-names.sh` (stock
  binaries: `systemd --user --test`, `systemctl --global cat`). Transcripts:
  `results/06-dropin-order-between-names.v263.txt`,
  `….main-d478e6a6.txt`. On a booted system (not run by us): make the
  three files of (1) below `/run/systemd/system`, then `systemctl
  daemon-reexec; systemctl show -p DropInPaths a.service` a few times.
- **Candidate fix:** `upstream-repro/patches/06-dropin-order-between-names.patch`
  (walk the aliases sorted; `systemctl` passes the name asked for). The
  reproducer says absent with it.
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Awaits Cole's review. sd-oxide searches the name asked for first and the
  other names sorted.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

## 8. With `--root=`, an absolute symlink in the unit search path is followed on the host

- **Where:** `src/shared/unit-file.c`, `unit_file_build_name_map()`:
  `chase(*dir, /* root= */ NULL, 0, &resolved_dir, NULL)` (`:431`) and
  `opendir(*dir)` (`:448`); the unit file found is then read with
  `fopen(fragment, "re")` in `src/core/load-fragment.c:6355`. v263.
- **Input:** a root directory in which a search directory is an absolute
  symlink, `ROOT/etc/systemd/system → /srv/units`, with a
  `probe.service` in `ROOT/srv/units` and another in `/srv/units` of the
  host; then `systemd-analyze --system --root=ROOT verify probe.service`.
- **Upstream:** the search path already has the root in front and is used
  as a plain path, so the symlink leads to `/srv/units` on the host and
  not to `ROOT/srv/units`. `verify` reads the host's `probe.service` and
  reports its lines under the name `ROOT/etc/systemd/system/probe.service`.
  With a relative symlink to the same directory of the root it reads the
  one below the root.
- **Expected:** symlinks stay below the root. `systemd-analyze(1)` says of
  `--root=`: "operate on files underneath the specified root path".
- **Also seen, in the same transcript:** a unit file that is itself an
  absolute symlink is read on the host by `verify` as well, and is not
  found if its target exists only below the root. `systemctl --root=ROOT
  is-enabled` (`src/shared/install.c`) follows that file symlink below the
  root (`unit_file_load()` chases with `root_dir`) and says `linked`, but
  for the directory symlink it reads the host's file too: its first open
  is `xopenat(AT_FDCWD, path, O_RDONLY|O_NOCTTY|O_NOFOLLOW)` (`:2191`),
  which stops only at a symlink in the last component.
- **Impact:** an offline check of an image or a build root
  (`systemd-analyze verify --root=`, `systemctl --root= is-enabled`) uses
  unit files of the machine it runs on, without a word, when a unit
  directory of the image is an absolute symlink. The comment above the
  `chase()` call names such layouts: "distributions such as NixOS where
  most paths in /etc/ are symlinks to some other location on the
  filesystem".
- **Status:** reproduced on v263:
  [`upstream-repro/08-root-symlink-leaves-root.sh`](../upstream-repro/08-root-symlink-leaves-root.sh),
  transcript in `results/08-root-symlink-leaves-root.v263.txt`. Not run
  against main (this was written where no main build was at hand; the
  `chase()` line was unchanged on main `d478e6a6fd`, 2026-12-20). Not
  searched for in upstream's tracker. Possibly intended: `--root=` may be
  meant as a prefix and no more, and what it promises needs settling
  before this is more than an inconsistency between two tools.

## 9. `%f` fails for any unit whose name merely looks hashed

- **Where:** `src/basic/unit-name.c:525-545`, `unit_name_is_hashed()`, and
  `:672-673`, `unit_name_to_path()`: `if (unit_name_is_hashed(name)) return
  -ENAMETOOLONG;` (the same lines at v263 and at main `d478e6a6fd`). Reached
  from `specifier_filename()` (`src/core/unit-printf.c:83`), from
  `mount_add_extras()` when `Where=` is not set (`src/core/mount.c:603`,
  main `:602`), and from `automount.c:259`, `swap.c:333`, `device.c:162`.
- **Input:** a short, ordinary unit whose prefix ends in `_` and sixteen
  lowercase hex digits: `backup_0123456789abcdef.service` with
  `ExecStart=/bin/echo %f`, and `mnt-backup_0123456789abcdef.mount` without
  `Where=`. Both names are what `systemd-escape --path` makes of
  `/backup_0123456789abcdef` and `/mnt/backup_0123456789abcdef`.
- **Upstream:** `unit_name_is_hashed()` looks at the last 17 bytes of the
  prefix and not at the length, so a 31 byte name counts as a shortened
  long name. `systemd-analyze verify` prints `Failed to resolve unit
  specifiers in '%f': File name too long` and `Unit configuration has fatal
  error, unit will not be started`; the mount unit fails with `Failed to
  derive mount point path from unit name, because unit name is hashed`. The
  same files named `…abcdeg` load, and `%f` is `/backup_0123456789abcdeg`.
- **Why it is a bug:** the sibling is the function that makes hashed names,
  `unit_name_hash_long()` (`src/basic/unit-name.c:547-590`): it refuses
  names shorter than `UNIT_NAME_MAX` (`:555-556`) and always returns a name
  of exactly `UNIT_NAME_MAX - 1` (255) bytes (`:575-584`), so no name of
  another length is one of its results. systemd.unit(5), "Specifiers"
  (`man/systemd.unit.xml:2536-2538`, main `:2535-2537`), describes `%f` as
  "the unescaped prefix name prepended with /", without exception.
- **Impact:** a unit named after a path whose last component ends in `_`
  and sixteen hex digits (an ID-like directory name) cannot use `%f`, and
  as a mount or automount unit must spell out `Where=`; the error message
  ("File name too long", "name is hashed") is wrong for it. Rare.
- **Might be intended?** No: the check is there so that a hash is not
  unescaped as if it were a path (`1d0727e76f`, 2022-03-15, "core: shorten
  long unit names that are based on paths and append path hash at the
  end"); short names were not thought of. Upstream's `test-unit-name.c`
  (`:136-147`) only tests long names.
- **Known upstream:** none found. Searched for `"unit name is hashed"`,
  `unit_name_is_hashed`, `hashed unit name %f ENAMETOOLONG`, `"File name too
  long" specifier %f`, `"is hashed" unit name` (only PR #23367, the feature
  itself).
- **Reproducer:** `upstream-repro/09-specifier-f-hashed-looking-name.sh`
  (stock binaries: `systemd-analyze --user verify`, `systemd-escape`,
  `systemd --user --test`). Transcripts:
  `results/09-specifier-f-hashed-looking-name.v263.txt`,
  `….main-d478e6a6.txt`. On a booted system (not run by us): the same
  service file in `/run/systemd/system`, then `systemd-analyze verify
  backup_0123456789abcdef.service`.
- **Candidate fix:** `upstream-repro/patches/09-specifier-f-hashed-looking-name.patch`
  (a length check, and two lines for `test-unit-name.c`).
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Awaits Cole's review. sd-oxide does the same as upstream.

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
  **Demoted** (2026-12-20): trivial. The table is used by
  `systemd-tmpfiles`, `systemd-sysusers` and `systemd-repart`, which parse
  `--root=` with `suppress_root=false` (`src/tmpfiles/tmpfiles.c:5049`), so
  `--root=/` does reach it, but asking for a root explicitly and expecting
  the caller's `$TMPDIR` is not a case anyone has, and "an explicit root
  ignores `$TMPDIR`" is a defensible reading. Not run through a stock
  binary; the code is unchanged on main `d478e6a6fd` (2026-12-20).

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

## 13. A line that is not valid UTF-8 fails the whole file, with a message that says it is ignored

- **Where:** `src/shared/conf-parser.c:203-204`, `parse_line()`:
  `if (!utf8_is_valid(l)) return log_syntax_invalid_utf8(unit, LOG_WARNING,
  filename, line, l);` (the same lines at v263 and at main `d478e6a6fd`).
  `log_syntax_invalid_utf8_internal()` (`src/basic/log.c:1650-1669`) logs
  "String is not UTF-8 clean, ignoring assignment: %s" and returns
  `-EINVAL`; `config_parse()` stops at any negative result.
- **Input:** `latin1.service` with `Description=caf\xe9` (é in ISO 8859-1)
  as line 2, then a valid `[Service]` with `ExecStart=/bin/true`.
- **Upstream:** logs `latin1.service:2: String is not UTF-8 clean, ignoring
  assignment: Description=caf…` at warning level, then gives up on the
  file: `Unit latin1.service failed to load properly, please adjust/correct
  and reload service manager: Invalid argument`, load state `error`.
- **Why it is a bug:** the message and the result disagree. The siblings a
  few lines below in the same function (`conf-parser.c:259-263`) log
  "Missing '=', ignoring line." and "Missing key name before '=', ignoring
  line." through `log_syntax(…, 0, …)`, which returns 0, and the file is
  read on; the errors that are meant to end the parse there use `LOG_ERR`
  and say so ("Invalid section header"). No man page says what an invalid
  UTF-8 line does.
- **Impact:** one non-UTF-8 byte outside a comment, such as an old Latin-1
  `Description=`, makes a unit unloadable (or a whole `.network`, `.conf`
  or other `config_parse()` file ignored), and the log tells the admin the
  line was merely skipped.
- **Might be intended?** Possibly, in part. The line came with `78d17fa099`
  (2018-06-04, "conf-parser: reject utf8-invalid lines", PR #9149): "reject
  lines", at warning level, with a helper whose text says "ignoring
  assignment", reads like the line was to be skipped; that the helper
  returns `-EINVAL` "in all cases" is from `d04ce5a9c4` (2018-01). But
  failing a file with undecodable bytes is defensible. What is not intended
  either way is the message: the fix is either to ignore the line or to say
  the file is refused.
- **Known upstream:** none found. Searched for `"not UTF-8 clean"`,
  `"String is not UTF-8 clean" unit`, `UTF-8 clean`, `utf8 conf-parser
  invalid line unit fails to load`.
- **Reproducer:** `upstream-repro/13-invalid-utf8-line.sh` (stock binaries:
  `systemd-analyze --user verify`, `systemd --user --test`). Transcripts:
  `results/13-invalid-utf8-line.v263.txt`, `….main-d478e6a6.txt`. On a
  booted system (not run by us): `printf '[Unit]\nDescription=caf\xe9\n[Service]\nExecStart=/bin/true\n'
  > /run/systemd/system/latin1.service; systemd-analyze verify latin1.service`.
- **Candidate fix:** `upstream-repro/patches/13-invalid-utf8-line.patch`
  (ignore the line, as the message says).
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Awaits Cole's review; the open question is which of the two fixes
  upstream would want.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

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
  The code named above is unchanged on main `d478e6a6fd` (2026-12-20); not re-run there, no reproducer yet.

## 16. `systemctl show` and `systemctl status` fail for a never-started unit with `StateDirectoryAccounting=yes`

- **Where:** `src/core/dbus-execute.c:1489-1493`,
  `property_get_quota_usage()`: `r = unit_get_exec_quota_stats(…); if (r <
  0) return r;` (the same lines at v263 and at main `d478e6a6fd`).
  `unit_get_exec_quota_stats()` (`src/core/unit.c:7063-7109`, main
  `:7058-7104`) opens the first directory of the list with `xopenat()` and
  returns its error (`:7091-7093`, main `:7086-7088`).
- **Input:** a service with `StateDirectory=acct` and
  `StateDirectoryAccounting=yes` (or `Cache`/`Logs`, or a `…DirectoryQuota=`)
  that has not run yet, so the directory is not there.
- **Upstream:** `systemctl show acct.service`, `systemctl show -p LoadState
  acct.service` and `systemctl status acct.service` all print only `Failed
  to get properties: No such file or directory` and exit 1: one property
  that cannot be read fails `GetAll` for the unit. Once the directory
  exists the same commands work.
- **Why it is a bug:** the sibling getters for values that may not be
  available report "unset" instead of failing the call:
  `property_get_current_tasks()` (`src/core/dbus-unit.c:1205-1209`, the
  same at main) logs unless the error is `-ENODATA` and appends
  `UINT64_MAX`; so do `property_get_available_memory()` (`:1161-1165`) and
  `property_get_cpu_usage()` (`:1228-1232`) next to it. `unit_get_exec_quota_stats()`
  itself returns `UINT64_MAX` for both values when no directory is
  configured (`unit.c:7073-7077`). systemd.exec(5),
  "StateDirectoryAccounting=" (`man/systemd.exec.xml:1805-1817`), says
  nothing about the unit having to have run. `systemctl status` of a unit
  that has not started is an ordinary thing to do.
- **Impact:** whoever sets `StateDirectoryAccounting=yes` or a directory
  quota (new in v258) cannot `systemctl status` or `show` the unit, nor read
  any of its properties with `GetAll`, until its first start has made the
  directory: right after installing it, after a failure before that point,
  or after the directory is removed.
- **Might be intended?** No. The getter came with `a89afe1948` (2025-07-01,
  "Add quota support for DBus", part of PR #35892); the missing directory
  was not thought of.
- **Known upstream:** none found. Searched for `StateDirectoryAccounting`,
  `StateDirectoryQuotaUsage`, `unit_get_exec_quota_stats`,
  `property_get_quota_usage`, `"Failed to get properties" quota`,
  `systemctl show "Failed to get properties" "No such file or directory"`
  (only PR #35892, the feature itself).
- **Reproducer:** `upstream-repro/16-show-quota-usage.sh`. Route: the small
  C harness (`harness/user-manager.c`, a user manager in test mode serving
  its private socket), read with the build's stock `systemctl --user`;
  no stock command reaches a property getter without a running manager.
  Transcripts: `results/16-show-quota-usage.v263.txt`,
  `….main-d478e6a6.txt`. On a booted system (not run by us):
  `printf '[Service]\nExecStart=/bin/true\nStateDirectory=acct\nStateDirectoryAccounting=yes\n'
  > /run/systemd/system/acct.service; systemctl daemon-reload; systemctl
  status acct.service`.
- **Candidate fix:** `upstream-repro/patches/16-show-quota-usage.patch`
  (report both values as unset when they cannot be read).
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Awaits Cole's review. The strongest of the eight.

## 17. `parse_size()` takes a minus sign after `\v` or `\f`

- **Where:** `src/basic/parse-util.c:225-234`, `parse_size()` (the same
  lines at v263 and at main `d478e6a6fd`): `p += strspn(p, WHITESPACE);`,
  then `l = strtoull(p, &e, 10);`, then `if (*p == '-') return -ERANGE;`.
  `WHITESPACE` is space, tab, newline and carriage return; `strtoull()`
  skips everything `isspace()` accepts, so after a vertical tab or form feed
  `p` does not point at the sign.
- **Input:** `MemoryMax=\v-18446744073709540000`,
  `MemoryLow=\f-18446744073709551611K` (with the control characters
  themselves), next to `MemoryHigh=-5`.
- **Upstream:** `MemoryMax: 11616` and `MemoryLow: 5120`, the negated value
  modulo 2^64; `MemoryHigh=-5` is refused with "Invalid memory limit '-5',
  ignoring: Numerical result out of range".
- **Why it is a bug:** the check was added to do exactly this, `2d49a208f8`
  (2015-11-10): "parse-util: really refuse parsing negative values as
  positive ones". The siblings in the same file were given the fix this
  month: `0768421bd7` (2026-12-03, merged with PR #45172, in v263),
  "parse-util: handle all leading whitespace in unsigned parsing": "Vertical
  tabs and form feeds … could bypass leading-whitespace rejection and the
  check for a negative sign", changed `safe_atou_full()` and
  `safe_atollu_full()` to `while (isspace((unsigned char) *s)) s++;`
  (`parse-util.c:446-447`, `:535-536`) and left `parse_size()` as it was.
- **Impact:** none known in practice: nobody writes a vertical tab before a
  size, and the result is a wrong number where an error was due. It is a
  hole in a check upstream has just closed elsewhere, so worth one small
  patch together with #18, not an issue of its own.
- **Might be intended?** No (see the two commits).
- **Known upstream:** the class is, `parse_size()` is not:
  https://github.com/systemd/systemd/pull/45172 fixed `safe_atou*()` only.
  Searched for `parse_size`, `parse_size negative`, `parse_size strtoull`,
  `vertical tab form feed whitespace`; no issue or open PR for
  `parse_size()`.
- **Reproducer:** `upstream-repro/17-parse-size-minus-after-vt.sh` (stock
  binaries: `systemd --user --test` dumps what the manager parsed).
  Transcripts: `results/17-parse-size-minus-after-vt.v263.txt`,
  `….main-d478e6a6.txt`. A maintainer would rather add the two
  `ASSERT_ERROR(parse_size("\v-1", …), ERANGE)` lines of the patch to
  `src/test/test-parse-util.c`.
- **Candidate fix:** `upstream-repro/patches/17-18-parse-size.patch`, with
  test cases; `test-parse-util` passes with it.
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Low impact: batch with #18 as one patch. Awaits Cole's review.

## 18. `parse_size()`'s overflow check wraps for `18446744073709551615` with a fraction

- **Where:** `src/basic/parse-util.c:263-264`, `parse_size()` (the same
  lines at v263 and at main `d478e6a6fd`):
  `if (l + (frac > 0) > ULLONG_MAX / table[i].factor) return -ERANGE;`.
  With `l == ULLONG_MAX` and a fraction the left side wraps to 0.
- **Input:** `MemorySwapMax=18446744073709551615.5K`, next to
  `MemoryHigh=18446744073709551615K`.
- **Upstream:** `MemorySwapMax: 18446744073709551104` (`l * 1024` wrapped,
  plus 512); the same number without the fraction is refused with
  "Numerical result out of range".
- **Why it is a bug:** the line is the overflow check, and the sibling
  input one character shorter is refused by it. `test-parse-util.c`
  (`:169-175`) expects `-ERANGE` for `1024E` and the like.
- **Impact:** none known in practice: the input has to start with exactly
  2^64 - 1 and have a fraction. One line in the same patch as #17.
- **Might be intended?** No.
- **Known upstream:** none found. Searched for `parse_size overflow`,
  `parse_size` (issues and PRs).
- **Reproducer:** `upstream-repro/18-parse-size-overflow-fraction.sh` (stock
  binaries, as #17). Transcripts:
  `results/18-parse-size-overflow-fraction.v263.txt`,
  `….main-d478e6a6.txt`.
- **Candidate fix:** `upstream-repro/patches/17-18-parse-size.patch`.
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Low impact: batch with #17. Awaits Cole's review.

## 19. `PIDFile=` with a refused path fails the whole unit while logging "ignoring"

- **Where:** `src/core/load-fragment.c:5862-5864`, `config_parse_pid_file()`
  (the same lines at v263 and at main `d478e6a6fd`): `r =
  path_simplify_and_warn(n, PATH_CHECK_ABSOLUTE|PATH_CHECK_NON_API_VFS, …);
  if (r < 0) return r;`. A negative return from a parser ends the parse of
  the file.
- **Input:** `PIDFile=/proc/foo` (or `/sys/…`, `/dev/…`), or a path with
  `..` such as `PIDFile=/run/a/../foo.pid`, in a service.
- **Upstream:** logs `pid.service:4: PIDFile= path is below API VFS,
  ignoring: /proc/foo` at warning level, then `Unit pid.service failed to
  load properly, please adjust/correct and reload service manager: Invalid
  argument`; the load state is `error`.
- **Why it is a bug:** `path_simplify_and_warn()`
  (`src/shared/parse-helpers.c:42-43`, `:78-84`) writes ", ignoring" and
  logs a warning unless the caller passes `PATH_CHECK_FATAL`, which this
  one does not. `load-fragment.c` calls it 28 times; the other 27 follow a
  failure with `return 0` or `continue` (for example `ReadWritePaths=` at
  `:5228-5230` and the settings of path units at `:2226-2228`), and the
  ones that mean the unit to fail pass `PATH_CHECK_FATAL` and get the
  message without "ignoring" and the load state `bad-setting`
  (`WorkingDirectory=`, `:2719-2722`).
- **Impact:** a service whose `PIDFile=` is not normalized or points below
  `/proc`, `/sys` or `/dev` does not load at all, and the only log line
  says the setting was ignored, which sends the admin looking elsewhere.
- **Might be intended?** The `return r` is as old as the function
  (`a9353a5c5b`, 2018-11-09, "core: log about /var/run/ prefix used in
  PIDFile=…"), whose message is about something else; the API VFS check was
  added in `8049bce619` (2024-02-05) without touching it. Refusing to load
  a forking service with a broken `PIDFile=` could be wanted, but then
  `PATH_CHECK_FATAL` is how the file says so. As it stands it is neither.
- **Known upstream:** none found. Searched for `PIDFile "below API VFS"`,
  `config_parse_pid_file`, `PIDFile "failed to load properly"`, `PIDFile
  ignoring`, `PIDFile "Invalid argument" load`.
- **Reproducer:** `upstream-repro/19-pidfile-refused-path.sh` (stock
  binaries: `systemd-analyze --user verify`, `systemd --user --test`).
  Transcripts: `results/19-pidfile-refused-path.v263.txt`,
  `….main-d478e6a6.txt`. On a booted system (not run by us): the same
  `pid.service` in `/run/systemd/system`, then `systemd-analyze verify
  pid.service`.
- **Candidate fix:** `upstream-repro/patches/19-pidfile-refused-path.patch`
  (`return 0`).
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Awaits Cole's review. (An earlier version of this entry named
  `WorkingDirectory=` among the settings that ignore the line; it does not,
  it is fatal on purpose.)

## 20. `WatchdogUSec` reads as `infinity` until the service has been started

- **Where:** `src/core/dbus-service.c:46` and `:370` (the same at v263 and
  at main `d478e6a6fd`): the property is served by
  `service_get_watchdog_usec()` (`src/core/service.h:294-297`, main
  `:300-303`), which returns `watchdog_override_usec` or
  `watchdog_original_usec`. `service_init()` sets the latter to
  `USEC_INFINITY` (`src/core/service.c:219`), and it is copied from
  `watchdog_usec` only when the service is started (`service.c:3674`, main
  `:3681`).
- **Input:** a loaded, never started service with `WatchdogSec=30`, and one
  without `WatchdogSec=`.
- **Upstream:** `systemctl show -p WatchdogUSec` says `infinity` for both.
  The manager's own dump of the first says `WatchdogSec: 30s`; once
  started they would say `30s` and `0` (`service.c:3674` copies
  `watchdog_usec`, whose default is 0; read in the source, the harness
  starts nothing). The varlink description of the unit
  reports `watchdog_usec` (`src/core/varlink-service.c:135`), the
  configured value; that side is read in the source, not run.
- **Why it is a bug:** until v245 the property was `bus_property_get_usec`
  on `watchdog_usec`, the configured value. `4793c31083` (2020-05-26,
  "service: Display updated WatchdogUSec from sd_notify", fixing #15726)
  switched it to `service_get_watchdog_usec()` so that a running service
  shows a `WATCHDOG_USEC=` override; that a service that has not started
  now shows the initial `USEC_INFINITY` is a side effect the commit message
  does not mention. The sibling properties `TimeoutStartUSec`,
  `RuntimeMaxUSec` and the rest report what is configured before the first
  start (the reproducer's control). `infinity` is also wrong as "no
  watchdog": that is 0.
- **Impact:** anything that reads a stopped service's watchdog setting over
  D-Bus (`systemctl show`, monitoring, configuration checks) gets
  `infinity` instead of what the unit file says; nothing misbehaves at run
  time.
- **Might be intended?** Showing the value in effect for a running service
  is intended. `infinity` before the first start is not: it is the
  initializer of a field that the comment in `service.h:172` describes as
  "the watchdog timeout that was in effect when the unit was started".
- **Known upstream:** none found for the not-started case. Searched for
  `WatchdogUSec`, `WatchdogUSec infinity`, `WatchdogUSec never started`,
  `WatchdogUSec inactive`, `watchdog_original_usec`. Related and closed:
  https://github.com/systemd/systemd/issues/15726, the request that led to
  the change.
- **Reproducer:** `upstream-repro/20-watchdog-usec-before-start.sh`. Route:
  the small C harness (`harness/user-manager.c`) read with the build's
  stock `systemctl --user`, plus `systemd --user --test` for what was
  parsed. Transcripts: `results/20-watchdog-usec-before-start.v263.txt`,
  `….main-d478e6a6.txt`. On a booted system (not run by us):
  `printf '[Service]\nExecStart=/bin/sleep 1d\nWatchdogSec=30\n' >
  /run/systemd/system/wd.service; systemctl daemon-reload; systemctl show
  -p WatchdogUSec wd.service`.
- **Candidate fix:** `upstream-repro/patches/20-watchdog-usec-before-start.patch`
  (report `watchdog_usec` while `watchdog_original_usec` is still the
  initial value; a stopped service keeps showing the value of its last
  start, which a fuller fix would also change).
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Low impact. Awaits Cole's review.

## 21. One argument with a colon makes `systemd-analyze verify` look at none of them

- **Where:** `src/analyze/analyze-verify.c:16-60`, `process_aliases()` (the
  same lines at v263 and at main `d478e6a6fd`): every argument is split at
  the first `:` (`:29`), and what stands before it is copied as a file
  (`:49-51`); when the copy fails, `verb_verify()` logs "Couldn't process
  aliases: %m" (`:71-73`) and returns before any unit is loaded.
- **Input:** `systemd-analyze verify a.service 't@backlight:acpi_video0.service'`
  with both found on the unit path. Names of this shape are real:
  `rules.d/99-systemd.rules.in:74` wants
  `systemd-backlight@backlight:$name.service`, and device units of PCI
  paths have colons too.
- **Upstream:** only `Couldn't process aliases: No such file or directory`,
  exit status 1; nothing is said about `a.service`, whose unknown key is
  reported when the second argument has no colon.
- **Why it is a bug:** systemd-analyze(1), "systemd-analyze verify FILE..."
  (`man/systemd-analyze.xml:814-816`): "A unit's name on disk can be
  overridden by specifying an alias after a colon". That documents
  `FILE:ALIAS`; it does not say that a unit which is named with a colon can
  no longer be verified by name, which worked before the alias syntax came
  with `bb43d85319` (PR #20101, v250). And the message names neither the
  argument nor the file it failed to copy.
- **Impact:** an instance such as
  `systemd-backlight@backlight:acpi_video0.service` cannot be checked with
  `systemd-analyze verify` by name, and anyone who passes it among other
  units gets one line that does not say which argument is at fault.
- **Might be intended?** The split is intended and the ambiguity is
  inherent in the syntax; upstream may well answer "by design" for the
  first half. The message, and failing all arguments for one, are not
  design. Reads as a small usability bug, not more.
- **Known upstream:** none found. Searched for `systemd-analyze verify
  colon`, `"Couldn't process aliases"`, `analyze verify alias colon unit
  name` (only PR #20101, the feature itself).
- **Reproducer:** `upstream-repro/21-verify-colon-in-unit-name.sh` (stock
  binaries: `systemd-analyze --user verify`). Transcripts:
  `results/21-verify-colon-in-unit-name.v263.txt`, `….main-d478e6a6.txt`.
  On a booted system (not run by us): `systemd-analyze verify
  systemd-backlight@backlight:acpi_video0.service`.
- **Candidate fix:** none written.
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Low impact. Awaits Cole's review.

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
  The passage and the code are unchanged on main `d478e6a6fd` (2026-12-20).
  Documentation only: to be batched into one man page patch, or dropped.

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
  The passage and the code are unchanged on main `d478e6a6fd` (2026-12-20).
  Documentation only: to be batched into one man page patch, or dropped.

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
  The passage and the code are unchanged on main `d478e6a6fd` (2026-12-20).
  Documentation only: to be batched into one man page patch, or dropped.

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
  The passage and the code are unchanged on main `d478e6a6fd` (2026-12-20).
  Documentation only: to be batched into one man page patch, or dropped.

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
  The passage and the code are unchanged on main `d478e6a6fd` (2026-12-20).
  Documentation only: to be batched into one man page patch, or dropped.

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
- **On main:** the passage and the code are unchanged on main
  `d478e6a6fd` (2026-12-20). To be batched into one man page patch with
  22 to 26, or dropped.
- **Status:** confirmed against 263 (`systemd-escape`). Documentation only;
  the tool knows. What does hold is proved: `escape::lemma_roundtrip`,
  `escape::lemma_path_roundtrip` and `name::lemma_escape_is_prefix` in
  `docs/properties/escape.md`.

## 28. `id128_read_fd()` returns `-EINVAL`, not `-EUCLEAN`, for an invalid ID file of 13 or 14 bytes

- **Where:** `src/libsystemd/sd-id128/id128-util.c:99-101`,
  `id128_read_fd()` (v263; `:100-102` at main `d478e6a6fd`):
  `case STRLEN("uninitialized"): case STRLEN("uninitialized\n"): return
  strneq(buffer, "uninitialized\n", l) ? -ENOPKG : -EINVAL;`. It is under
  `sd_id128_get_machine()`, `sd_id128_get_boot()`, `id128_get_machine()`
  and every other reader of an ID file.
- **Input:** a file with `0123456789abc` (13 bytes), or the same and a
  newline (14 bytes); next to it files with invalid contents of 12 and of
  33 bytes.
- **Upstream:** `-EINVAL` for 13 and 14 bytes, `-EUCLEAN` for 12 and 33.
- **Why it is a bug:** the comment at the head of the same function
  (`:86-89`) lists what it returns: "-ENOMEDIUM: an empty string, -ENOPKG:
  "uninitialized" or "uninitialized\n", -EUCLEAN: other invalid strings".
  sd_id128_get_machine(3), Errors: "-EUCLEAN: Returned by any of the
  functions described here when the configured value has invalid format."
  The line came with `057bf780e9` ("sd-id128: make id128_read() or friends
  return -ENOPKG when the file contents is "uninitialized""), which added
  the two `case` labels for the new word and gave everything else of that
  length `-EINVAL`, where the `default:` branch below says `-EUCLEAN`.
- **Impact:** small: a caller that tells "corrupt machine ID"
  (`-EUCLEAN`) from a programming error (`-EINVAL`) is told the wrong one
  for a truncated `/etc/machine-id` of exactly these lengths. No caller in
  the tree branches on `-EUCLEAN` (the `ERRNO_IS_MACHINE_ID_UNSET()` users
  look for `-ENOENT`, `-ENOMEDIUM`, `-ENOPKG`), so today it changes a log
  message only.
- **Might be intended?** No: comment, man page and the other lengths
  agree with each other.
- **Known upstream:** none found. Searched issues and pull requests of
  systemd/systemd for `id128_read_fd EINVAL` and `machine-id EUCLEAN
  EINVAL uninitialized` (2026-12-20).
- **Reproducer:** `upstream-repro/28-id128-read-einval.sh`. It calls
  `id128_read_at()` of the build's libsystemd-shared through
  `harness/id128-read.c`, with the flags `sd_id128_get_machine()` passes:
  `/etc/machine-id` itself cannot be replaced without root. Transcripts:
  `results/28-id128-read-einval.v263.txt` (this tree's build without
  `-Dsd-oxide=true`), `….main-d478e6a6.txt`. A maintainer would rather add
  one `ASSERT_ERROR(id128_read_fd(…), EUCLEAN)` to `test-id128.c`.
- **In sd-oxide:** `id128::read_contents()` follows the code;
  `docs/properties/id128.md` has the row as contradicted.
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Low impact: a one-line patch. Awaits Cole's review.

## 29. A backslash in a file descriptor name is lost in `sd_listen_fds_with_names()`, and one at the end fails the call

- **Where:** `src/libsystemd/sd-daemon/sd-daemon.c:124`,
  `sd_listen_fds_with_names()` (the same line at v263 and at main
  `d478e6a6fd`): `n_names = strv_split_full(&l, e, ":",
  EXTRACT_DONT_COALESCE_SEPARATORS);`. `strv_split_full()` is
  `extract_first_word()`, which without `EXTRACT_RETAIN_ESCAPE` drops a
  backslash and keeps the character after it, and returns `-EINVAL` for a
  backslash at the end of the string. The same call reads the manager's
  own descriptors at `src/core/main.c:3335`. The names are joined without
  any escaping: `src/core/exec-invoke.c:2527`, `strv_join(p->fd_names,
  ":")`.
- **Input:** `systemd-socket-activate --fdname='a\b'` and `--fdname='ab\'`;
  in a unit, `FileDescriptorName=a\b` or a descriptor stored with
  `FDNAME=ab\`.
- **Upstream:** the service gets the name `ab` for `a\b`. For `ab\`,
  `sd_listen_fds_with_names()` returns `-EINVAL` and no descriptors, where
  `sd_listen_fds()` in the same process returns 1. A name `a\:b` cannot be
  set, but `LISTEN_FDNAMES=a\:b` from any other source is one name,
  `a:b`, not two.
- **Why it is a bug:** a backslash is a valid character of such a name:
  `src/basic/fd-util.c:555-574`, `fdname_is_valid_full()`, "Names and
  globs allow printable ASCII except ':' (the $LISTEN_FDNAMES separator),
  up to 255 characters", and systemd.socket(5) for `FileDescriptorName=`
  says the same. sd_listen_fds(3) calls `$LISTEN_FDNAMES` "a
  colon-separated list of names" and knows no escaping. So a name that
  every check accepts does not arrive, and the only forbidden character
  can arrive after all.
- **Impact:** a service that looks for its descriptors by name
  (`FileDescriptorName=`, or the fd store after a restart) does not find
  the one whose name has a backslash; with a backslash at the end it gets
  an error and none of its descriptors. Rare: such names are unusual.
- **Might be intended?** Unlikely: the flag was chosen for empty names
  (`8dd4c05b54`, "core: add support for naming file descriptors passed
  using socket activation"), nothing says names are escaped, and the
  writer does not escape.
- **Known upstream:** none found. Searched issues and pull requests of
  systemd/systemd for `LISTEN_FDNAMES backslash`,
  `sd_listen_fds_with_names backslash` and `FileDescriptorName backslash`
  (2026-12-20).
- **Reproducer:** `upstream-repro/29-listen-fdnames-backslash.sh` (the
  build's `systemd-socket-activate` and `libsystemd.so.0`, and
  `harness/listen-names.c`, which prints what
  `sd_listen_fds_with_names()` returns). Transcripts:
  `results/29-listen-fdnames-backslash.v263.txt` (this tree's build
  without `-Dsd-oxide=true`), `….main-d478e6a6.txt`.
- **Candidate fix:** `EXTRACT_RETAIN_ESCAPE` added to the flags at both
  call sites; not written or tested as a patch here.
- **In sd-oxide:** `daemon::split_names()` follows the code;
  `docs/properties/daemon.md` has the row as contradicted, and the
  differential test generates such names.
- **Status:** reproduced; still present on main `d478e6a6fd` (2026-12-20).
  Awaits Cole's review.

## 30 to 36. sd-bus takes messages, signatures and names that the D-Bus specification calls invalid

Seven places where the message layer of sd-bus
(`src/libsystemd/sd-bus/bus-message.c`, `bus-signature.c`,
`bus-internal.c`) is more lenient, and one where it is stricter, than the
D-Bus Specification (0.43). They are kept as one group because they share
the evidence and the judgement: each may well be intended ("be liberal in
what you accept"), none is a memory safety problem, and the man pages say
nothing either way. sd-oxide follows the code in all of them; the
`contradicted` rows of `docs/properties/bus_signature.md`,
`bus_names.md`, `bus_wire.md` and `bus_message.md` name them.

- **30. Protocol version and header padding.** `message_from_header()`
  takes `IN_SET(h->version, 1, 2)`; the specification has "Major protocol
  version of the sending application ... is 1". And nothing checks the
  bytes between the end of the header fields and the body, which "must be
  zero" like all padding: `message_peek_fields()` checks padding inside
  the fields only.
- **31. Booleans.** `sd_bus_message_read_basic()`: `*(int*) ret =
  !!*(uint32_t*) q`. The specification: "Only 0 and 1 are valid values."
  A boolean of 2 is read as true.
- **32. Unknown header fields.** `message_skip_fields()` walks the value
  of a field it does not know by the signature in the field's variant,
  which only has to pass `signature_is_valid()`: it may be empty or hold
  several types, where a variant holds one single complete type. Arrays
  in such a value are skipped by length without a look at the elements,
  so their contents are not validated at all (on purpose, see the comment
  in the function: to bound the CPU time).
- **33. A body without a signature.** `message_parse_fields()` does not
  compare the body size with the signature field. A message with a body
  and no `SIGNATURE` field is taken, with the empty signature; nothing
  can be read from it. The specification: "If omitted, it is assumed to
  be the empty signature "" (i.e. the body must be 0-length)."
- **34. Signatures and names.** `signature_is_valid(s, true)`, which is
  what the `SIGNATURE` field and every value of type `g` are checked
  with, takes a dict entry outside an array (`{ss}`, `i{sv}`); the
  specification allows one "only as an array element type". `{` counts
  towards the limit of 32 structs. `member_name_is_valid()` takes a name
  that begins with a digit (`1a`); the specification: "must not begin
  with a digit". `object_path_is_valid()` refuses a path of more than
  65536 bytes (`BUS_PATH_SIZE_MAX`); the specification: "The path may be
  of any length", up to the limits on a message.
- **35. Array lengths.** `sd_bus_message_read_basic()` and
  `sd_bus_message_enter_container()` stop at the end of an array only
  between elements (`message_end_of_array()`); an element that begins
  inside the array may end after it. The reader gets the value; only
  `sd_bus_message_exit_container()` then fails, with `-EBUSY`. An array
  of 2 bytes that holds one 32-bit integer is read as that integer.
- **36. A signature of 255 bytes.** `signature_is_valid()` and
  `sd_bus_message_seal()` (`message_append_field_signature()`: `l >
  SD_BUS_MAXIMUM_SIGNATURE_LENGTH` is the error) take 255 bytes, the
  maximum of the specification. The three readers of a signature
  (`message_peek_field_signature()`, `sd_bus_message_read_basic()`,
  `bus_message_enter_variant()`) refuse a length byte of 255 ("avoid
  overflow right below", though `l` is a `size_t` or the sum an `int`).
  So sd-bus can send a message it cannot receive.

- **Where the same on main:** the functions named are the same text at
  v263 and at main `d478e6a6fd` (compared with `diff`; only blank lines
  differ). Not run there: the main build here has no test programs.
- **Impact:** small. A peer can get such messages past sd-bus's own
  validation, so a service that passes values on (a proxy, a logger)
  cannot rely on sd-bus having enforced the specification. For 35 a
  caller that reads elements and ignores the result of
  `sd_bus_message_exit_container()` takes values the sender put outside
  the array it declared; they are still inside the message body.
- **Might be intended?** 30 (version 2 looks like a leftover of kdbus
  and GVariant marshalling), 32 and 34 probably; 31, 33, 35 and 36 look
  like oversights.
- **Known upstream:** none found. Searched issues and pull requests of
  systemd/systemd for `sd-bus boolean`, `member_name_is_valid`,
  `signature_is_valid dict entry`, `bus message version 2`,
  `message_skip_fields` (2026-12-20).
- **Reproducer:** `upstream-repro/30-sd-bus-message-not-the-specification.sh`
  for 30 to 35: nine messages, written out in hex, through the build's
  `fuzz-bus-message`, which prints what it parsed. Transcript:
  `results/30-sd-bus-message-not-the-specification.v263.txt`. For 36 and
  the path length, `tests/bus_names_differential.rs` and
  `tests/bus_message_differential.rs` compare with v263 at these
  lengths.
- **In sd-oxide:** `sd_verified::bus_signature`, `bus_names`, `bus_wire`
  and `libsystemd::bus_message` follow the code. The differential tests
  plant the specification's rule for the version, for booleans, for dict
  entries, for the digit and for the path length as bugs and check that
  the comparison with v263 notices each.
- **Status:** 30 to 35 reproduced on v263, not run on main (same source
  there); 36: the readers' refusal confirmed against 263, the writer's
  limit read in the source. Awaits Cole's review.

## 37. Days counted from the end of the month: every further value of a list may be 3 less

- **Where:** `src/shared/calendarspec.c:169-210`, `chain_valid()` (v263;
  the same lines at main `0f21734f61`): `if (end_of_month) to -= 3;` at
  `:176-177` changes the parameter, and `:207` passes it on, `return
  chain_valid(c->next, from, to, end_of_month);`, so the bound of the day
  falls by 3 for each component of the chain: 28 for the first, 25 for the
  second, 22 for the third. The chain is sorted by then
  (`normalize_chain()`), so the first is the smallest value.
- **Input:** `*-*~27,28`, `*-*~1,26`, `*-*~1,2,23` as `OnCalendar=` or
  with `systemd-analyze calendar`.
- **Upstream:** `Failed to parse calendar specification '*-*~27,28':
  Invalid argument`. `*-*~27`, `*-*~28` and the range `*-*~27..28` are
  accepted, and so is the list counted from the start, `*-*-27,28`.
  `*-*~1,25` and `*-*~1,2,22` are the largest lists of their length that
  are accepted.
- **Why it is a bug:** the comment on the line says what is meant,
  "Forbid dates more than 28 days from the end of the month", one bound
  for all values. systemd.time(7), "Calendar Events", describes `~` and
  lists (",") without any tie between them. The function's other
  parameters are the same at every step; only this one is changed in
  place before the recursion.
- **Impact:** a timer for, say, the last and the second-last day of the
  month written as a list up to 25 works, and from 26 on the unit fails to
  load with "Failed to parse calendar specification"; the limit depends on
  how many values the list has, which nothing explains. Rare: `~` is
  seldom used with lists.
- **Might be intended?** No reason for it is visible in the code or the
  page.
- **Known upstream:** not checked: the session that found this cannot
  search systemd/systemd. To do before anything else.
- **Reproducer:** `upstream-repro/37-calendar-end-of-month-list.sh`
  (`systemd-analyze calendar` of the build, with `TZ=UTC`). Transcript:
  `results/37-calendar-end-of-month-list.v263.txt` (this tree's build
  without `-Dsd-oxide=true`). Not run against a build of main; main's
  source has the same lines.
- **Candidate fix:** take the 3 off in `calendar_spec_valid()`, or in a
  local variable; not written or tested as a patch here.
- **In sd-oxide:** `calendar::chain_valid()` follows the code
  (`valid_to_spec()`); `docs/properties/calendar.md` has the row as
  contradicted. Found by `tests/calendar_differential.rs`.
- **Status:** reproduced on v263; main read, not run. Awaits Cole's
  review.

## 38. With `--root=`, which symlinks `disable` removes depends on the order of the directory listing

- **Where:** `src/shared/install.c`, `remove_marked_symlinks_fd()` (v263).
  A removed symlink is remembered by its path without the root
  (`skip_root(lp->root_dir, p)`, then `mark_symlink_for_removal()`), "to
  remove any symlinks to it, too". The test for those is
  `chase(p, lp->root_dir, CHASE_NONEXISTENT, &dest, …)` followed by
  `set_contains_symlink(remove_symlinks_to, …, dest, dest_name)`, and
  `chase()` returns `dest` with the root in front.
- **Input:** a root directory with `/etc/systemd/system/b.service`, a
  symlink to a unit file named `a.service` elsewhere in the search path,
  and `/etc/systemd/system/c.service`, a symlink to `b.service`; then
  `systemctl --root=DIR disable a.service`.
- **Upstream:** `b.service` goes, because it leads to a file called
  `a.service`. Whether `c.service` goes depends on which of the two
  `readdir()` returns first: met before `b.service` is removed it still
  resolves to `a.service` and is removed; met after, it resolves to
  `DIR/etc/systemd/system/b.service`, which is not equal to the remembered
  `/etc/systemd/system/b.service`, and stays. The pass that the removal
  triggers (`restart`) cannot find it either. Without `--root=` the two
  paths are equal and `c.service` always goes. (`unmask` calls the same
  function but remembers no names, only paths, so with a root it removes
  no further symlinks in either order.)
- **Expected:** the same result in both orders and with or without a root:
  compare the path below the root on both sides.
- **Status:** seen in `install_differential` (one tree in 4,000 operations
  of the default seed, when our port listed the directory sorted and
  upstream did not; our port now uses the listing's own order, which is
  what makes the two agree). No stand-alone reproducer yet, the input above
  is reconstructed from that tree, and nothing was checked on main.
  Possibly known and accepted: the function's use of `rp ?: p` suggests
  the root was thought of. Low impact: a leftover dangling symlink in an
  image being prepared offline.

## 39. `systemctl revert` reports files as removed that it did not remove

- **Where:** `src/shared/install.c`, `unit_file_revert()` (v263). For each
  path it is about to remove it first calls `get_files_in_directory()`,
  which opens the path with `opendir()` and so follows a symlink; it then
  removes the path with `rm_rf(…, REMOVE_ROOT|REMOVE_PHYSICAL)`, which does
  not follow it, and adds an `INSTALL_CHANGE_UNLINK` for every name the
  listing gave.
- **Input:** a root directory with `/usr/lib/systemd/system/a.service`, a
  directory `/opt/dir` holding `important.txt`, and
  `/etc/systemd/system/a.service`, a relative symlink to that directory
  (`../../../opt/dir`); then `systemctl --root=DIR revert a.service`.
- **Upstream:** prints `Removed 'DIR/etc/systemd/system/a.service/important.txt'.`
  and `Removed 'DIR/etc/systemd/system/a.service'.`; only the symlink is
  gone, `important.txt` is still in `/opt/dir`. Run here against the 263
  reference build, exit status 0.
- **Expected:** one line, for the symlink.
- **Why it is only a wrong message:** nothing behind the symlink is
  deleted, and a symlink that leads to the root directory is refused
  outright by `rm_rf()`.
- **Status:** confirmed against 263, by hand as above. No reproducer
  script yet, and not checked on main. Our port prints the same lines, to
  match.

## 40. A real number does not survive `sd_json_variant_format()` and `sd_json_parse()`

- **Where:** `src/libsystemd/sd-json/sd-json.c`, `json_parse_number()`:
  the digits before the point, the digits after it and the exponent are
  each summed up in a `double` and combined as
  `(x + (y / shift)) * xexp10i(exponent)`; and `json_format()`, which
  writes a real with `"%.*e"` and `DECIMAL_DIG` digits. v263.
- **Input:** `0.3`, parsed, formatted, and the result parsed and
  formatted again.
- **Upstream:** the first text is `2.999999999999999888978e-01` (the
  `double` nearest to 0.3, in full). Reading that back gives
  `3.000000000000000444089e-01`, the next `double` up: 22 digits go
  through `10.0 * x + digit` and a division, and each step rounds.
  `2136771246065e-142` moves down by a few units in the last place on
  every pass: `2.136771246064998776408e-130`, then `…7575158e-130`, then
  `…6774325e-130`.
- **Expected:** the formatter prints more digits than are needed to tell
  two `double`s apart (17), which only serves to get the same value back;
  the parser does not give it back. A value that is exact in a few
  digits (`1.5`, `0.1` as first read, `1e23`) is stable.
- **Impact:** a real that is relayed or stored and re-read through
  sd-json (Varlink messages, JSON records rewritten by a tool) can change
  in its last bits each time. Small, and silent.
- **Might be intended?** The parser's comment and history were not read
  for this; a correctly rounding parser (`strtod()` in the C locale) is
  more code, and the imprecision may be a known trade.
- **In sd-oxide:** `json::real_value()` follows the code, operation by
  operation; `json_differential.rs` compares it with v263 and its
  round-trip test allows the last bits of a real to differ.
- **Status:** confirmed against 263, by hand through
  `tools/oracle/json-oracle.c` (2026-12-22). No reproducer script, not run
  against main, upstream's tracker not searched.

## 41. sd-json writes a DEL character raw in a string and refuses to read it back

- **Where:** `src/libsystemd/sd-json/sd-json.c`: `json_parse_string()`
  refuses a raw byte 0x7f along with the control characters below 0x20
  (a check of its own, "Check for control character 0x7f"), while `json_format_string()`
  escapes only those below 0x20 and writes 0x7f as it is. v263.
- **Input:** `"a\u007fb"`: parsed (the escape is accepted), formatted,
  and the result parsed again.
- **Upstream:** the first `sd_json_parse()` returns 0; the text of
  `sd_json_variant_format()` is the five bytes `22 61 7f 62 22`; a second
  `sd_json_parse()` of that text returns `-EINVAL`.
- **Expected:** what sd-json writes, sd-json reads. RFC 8259 does not
  require DEL to be escaped, so the writer is within the grammar and the
  reader is stricter than it; either the reader accepts a raw DEL or the
  writer writes `\u007f`.
- **Impact:** a value with a DEL in a string (a file name, a field of a
  log record) that passes through sd-json twice, such as a Varlink reply
  that is re-read or a JSON file rewritten by a tool, fails the second
  time with `-EINVAL` for the whole document. Rare: DEL is unusual in
  text.
- **Might be intended?** The reader has a separate check for this one
  byte, so its strictness looks deliberate, though no comment says why;
  that the writer does not match looks like an oversight.
- **In sd-oxide:** `json::parse_string()` and `json::format_string()`
  follow the code; `docs/properties/json.md` has the row as contradicted,
  and the round-trip test of `json_differential.rs` expects the failure.
- **Status:** confirmed against 263, by hand through
  `tools/oracle/json-oracle.c` (2026-12-22). No reproducer script, not run
  against main, upstream's tracker not searched.

## 42. `systemctl show` fails for a unit with `CPUAffinity=numa` and a NUMA node the host does not have

- **Where:** `src/core/dbus-execute.c`, `property_get_cpu_affinity()`:
  with `cpu_affinity_from_numa` it calls `numa_to_cpu_set()` and returns
  its error. `numa_to_cpu_set()` (`src/shared/numa-util.c`) reads
  `/sys/devices/system/node/nodeN/cpulist` for every node of the mask
  (`numa_node_get_cpus()`) and fails with the first one that is not
  there. v263.
- **Input:** a service with `CPUAffinity=numa` and `NUMAMask=5`, loaded
  on a machine that has only node 0.
- **Upstream:** `systemctl show x.service` prints only `Failed to get
  properties: No such file or directory`: one property that cannot be
  read fails `GetAll` for the unit, as in entry 16. With `NUMAMask=0` the
  same unit shows `CPUAffinity=0-3` (the CPUs of node 0 here).
- **Expected:** the unit can be inspected whatever its mask says; the
  affinity of a node that is not there is empty, or the property reports
  the mask it cannot resolve. A unit file is often written for another
  machine than the one it is looked at on.
- **Impact:** a unit whose `NUMAMask=` names a node the machine lacks
  cannot be shown, and no reader of `GetAll` gets a single property of
  it, which is when one would want to look at it. `systemctl status`
  failed the same way in entry 16; it was not run here. Rare:
  `CPUAffinity=numa` is unusual.
- **Might be intended?** Unlikely, for the reasons given under entry 16:
  the sibling getters report "unset" when a value is not available.
- **Known upstream:** not searched.
- **In sd-oxide:** `Unit::show_error()` gives the error for this case,
  and `settings_differential.rs` checks that upstream fails exactly where
  it says so, with the same error text.
- **Status:** confirmed against 263 by the differential test (164 units
  over seven seeds, 2026-12-22). No reproducer script, `systemctl status`
  not run, not run against main.

## 43. A version with a byte above 0x7f after `~` is ordered by whether `char` is signed

- **Where:** `src/fundamental/string-util.c`, `strverscmp_improved()`:
  where one of the strings has ended it returns `CMP(*a, *b)`, on plain
  `char`. v263.
- **Input:** `systemd-analyze compare-versions '~é' '~'`.
- **Upstream:** on x86-64, `~é < ~`. The comment above the line says "If
  at least one string reaches the end, then longer is newer", which is the
  other way round. The byte 0xc3 is negative as a signed `char` and so
  less than the NUL. Where `char` is unsigned (Arm, PowerPC, RISC-V,
  s390x) the same code gives `~é > ~` (read, not run).
- **Expected:** one answer on every machine. Such a byte is dropped as an
  invalid character everywhere else in the function; only directly after
  `~` is it looked at.
- **Impact:** small. Such a version is not a valid one, and
  `compare-versions` warns about it. `ConditionVersion=`,
  `ConditionOSRelease=` and the version sorting of `.v/` directories use
  the function without the warning.
- **In sd-oxide:** `sd_verified::vercmp` follows the code, for the machine
  it is built for.
- **Status:** confirmed against 263 (x86-64, 2026-12-22). No reproducer
  script, not run against main, upstream's tracker not searched. Awaits
  Cole's review.

## 44. `systemctl mask` succeeds without masking where the unit is a symlink that ends in `..`

- **Where:** `src/shared/install.c:741-783`,
  `chroot_unit_symlinks_equivalent()`, and `:843`, its caller
  `create_symlink()` (v263). The function returns an `int`: 1, 0, or a
  negative `errno` where `path_extract_directory()` or
  `path_extract_filename()` fails, and `-EINVAL` is what the latter gives
  for a path that ends in `..`. The caller tests it with
  `if (chroot_unit_symlinks_equivalent(…))`, so an error counts as "the
  symlink exists already and leads to the right place".
- **Input:** a root directory with `/etc/systemd/system/foo.service`, a
  symlink to `..`; then `systemctl --root=DIR mask foo.service`, with or
  without `--force`.
- **Upstream:** exit status 0, no output, and the symlink still leads to
  `..`: the unit is not masked.
- **Expected:** what a symlink to any other place that is not the target
  gets, such as `../x`: `File '…/foo.service' already exists and is a
  symlink to ../x` and exit status 1, and with `--force` a mask in its
  place. `systemctl(1)` says of `mask` that it links the unit files to
  `/dev/null`.
- **Impact:** small: nobody has such a symlink on purpose. But a command
  that is used to keep something from starting reports success and has done
  nothing. `enable`, `link` and the others that make symlinks go through
  the same function. Testing for `> 0`, or handing the error on, is the fix.
- **Might be intended?** No.
- **Known upstream:** not searched yet.
- **In sd-oxide:** `install.rs` does the same.
  `masking_a_symlink_to_the_directory_above` in `install_differential`
  runs both for `..`, `../..`, `missing/..` and, as the control, `../x`.
- **Status:** confirmed against 263, by hand and in that test. No
  reproducer script yet, and not checked on main.

## 45. `systemctl revert` reports the second path it fails to remove as removed

- **Where:** `src/shared/install.c:3908-3928`, `unit_file_revert()` (v263).
  After `q = rm_rf(…)` the path is passed over, without a line that says it
  was removed, `if (q < 0 && q != -ENOENT && r >= 0)`. `r` is the first
  error so far, so the test holds for the first path that fails and for no
  later one: that one goes on to `install_changes_add(…,
  INSTALL_CHANGE_UNLINK, …)`, for the files that were in it and for itself,
  and its error is lost.
- **Input:** two units with a drop-in directory each, neither of which can
  be removed whole, for instance because something is mounted in it: a bind
  mount on `DIR/etc/systemd/system/a.service.d/bind` and one on the file
  `DIR/etc/systemd/system/b.service.d/20.conf`; then
  `systemctl --root=DIR revert a.service b.service`.
- **Upstream:** `Removed 'DIR/etc/systemd/system/b.service.d/20.conf'.`,
  `Removed 'DIR/etc/systemd/system/b.service.d'.` and `Failed to revert
  units: Directory not empty.`, exit status 1. Both directories are still
  there, and so is `20.conf`. Reverting `b.service` alone says `Failed to
  revert units: Device or resource busy.` and nothing else.
- **Expected:** no such lines for `b.service.d`. The loop over the
  dependencies in `install_info_mask_dependencies()` passes over every
  failure and keeps the first error with `RET_GATHER()`.
- **Impact:** small: the command does fail, but names as removed what it
  could not remove, and symlinks that lead to it are removed as if it were
  gone.
- **Might be intended?** No.
- **Known upstream:** not searched yet.
- **In sd-oxide:** `install::revert()` does the same.
  `reverting_leaves_mounts_alone` in `install_differential` runs this case
  with both.
- **Status:** confirmed against 263, in that test. No reproducer script yet,
  and not checked on main.

## 46. With `--root=` named by a symlink, a unit that has a drop-in cannot be enabled, disabled or asked about

- **Where:** `src/shared/install.c:2391`, `unit_file_search()` (v263). It
  lists the drop-ins with `conf_files_list_strv(…, /* root= */ NULL, …)`,
  which gives their paths with every symlink and `..` resolved, those in the
  root directory's own path too. `unit_file_load()` then opens each with
  `chase_and_open(path, root_dir, …)`, and `chase()` refuses a path that
  does not start with the root directory as it was given: `ECHRNG`.
- **Input:** a root directory `DIR` with `/usr/lib/systemd/system/a.service`
  and any file `/etc/systemd/system/a.service.d/10.conf`, and a symlink
  `LINK` to `DIR`; then `systemctl --root=LINK enable a.service`. A path
  with `..` in it, such as `DIR/../DIR`, does the same.
- **Upstream:** `Failed to enable unit a.service: Channel number out of
  range`, exit status 1, and the same for `disable` and `is-enabled`. With
  `--root=DIR` all three work, and with `LINK` they do for a unit without a
  drop-in.
- **Expected:** the same as with `--root=DIR`.
- **Impact:** `systemctl --root=` fails for some units, with a message that
  names no path, where the image is reached through a symlink.
- **Might be intended?** No.
- **Known upstream:** not searched yet.
- **In sd-oxide:** `install.rs` does the same.
  `dropins_below_a_root_that_is_named_otherwise` in `install_differential`
  runs both.
- **Status:** confirmed against 263, by hand and in that test. No
  reproducer script yet, and not checked on main.

## 47. systemd.exec(5) says repeated `SecureBits=` are ORed; the last one replaces the others

- **Where:** `man/systemd.exec.xml`, `SecureBits=`: "This option may appear
  more than once, in which case the secure bits are ORed. If the empty
  string is assigned to this option, the bits are reset to 0." Against
  `src/core/load-fragment.c`, `config_parse_exec_secure_bits()`, which is
  `DEFINE_CONFIG_PARSE(…, secure_bits_from_string)`: the macro
  (`src/shared/conf-parser.h`) stores what the parser returns, `*i = r`, and
  `secure_bits_from_string()` starts from 0. v263.
- **Input:** a service with `SecureBits=noroot` and, on the next line,
  `SecureBits=keep-caps`.
- **Upstream:** `systemctl show -p SecureBits` gives 16, `keep-caps` alone.
- **Expected:** 17 by the page. `CoredumpFilter=`, which the same page
  describes in the same words, does add to what is there
  (`config_parse_exec_coredump_filter()`: `c->coredump_filter |= f`).
- **Impact:** a drop-in that adds a secure bit takes away the ones of the
  unit file, such as `noroot-locked`, without a word.
- **Might be intended?** Unlikely: the page is explicit.
- **Known upstream:** not searched.
- **In sd-oxide:** replaced, as upstream does.
- **Status:** confirmed against 263 by the differential test (2026-12-22).
  No reproducer script, not run against main.

## 48. An event loop told to exit waits up to 90 s for a bus connection that is still authenticating

- **Where:** `src/libsystemd/sd-bus/sd-bus.c:3776`, `quit_callback()`, the
  exit source that `sd_bus_attach_event()` adds (line 3912): it calls
  `sd_bus_flush()`, whose first step is `bus_ensure_running()`, a loop of
  `sd_bus_process()` and `sd_bus_wait(bus, UINT64_MAX)` until the
  connection is authenticated. Only `BUS_AUTH_TIMEOUT` (90 s,
  `bus-internal.h:331`) ends it.
- **Input:** a program with a bus connection attached to its event loop and
  a SIGTERM source, told to stop while the peer of the connection listens
  but does not accept.
- **Upstream:** `sd_event_loop()` returns after 90 s. With
  `sd_bus_set_close_on_exit(bus, false)` it returns at once.
- **Why it is a bug:** `sd_bus_flush()` has a comment on the neighbouring
  case, "We never were connected? Don't hang in inotify for good", and
  returns early for it. The default stop timeout of a service is also 90 s,
  so such a service is killed.
- **Impact:** a service that is stopped while it connects to a bus that is
  going away as well hangs until it is killed.
- **Might be intended?** Possibly: sd_bus_set_close_on_exit(3) documents the
  flush, and sd_bus_flush(3) is a call that blocks.
- **Known upstream:** not found in a short search of issues and pull
  requests of systemd/systemd (2026-12-22; `sd_bus_flush exit hang`,
  `close_on_exit flush`, `quit_callback sd_bus_flush`).
- **Reproducer:** `upstream-repro/48-bus-exit-flush.sh`, transcript
  `results/48-bus-exit-flush.v263.txt`. The same program gave the same 90 s
  with a 263 library built with `-Dsd-oxide=true`.
- **In sd-oxide:** none of this code is ported. It was found looking for the
  reason why some smoke boots of `tools/vm-test/mkosi/` wait 90 s for
  `dbus-broker.service` to stop in the initrd. That dbus-broker hangs at
  this point is likely from its source, and not shown.
- **Status:** reproduced on 263; not run against main.
