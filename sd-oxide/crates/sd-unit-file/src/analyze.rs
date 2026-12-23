// SPDX-License-Identifier: LGPL-2.1-or-later
//! The table verbs of `systemd-analyze` (`src/analyze/`), built on
//! [`crate::format_table`]. Each verb builds a [`Table`] and renders it,
//! matching v263 byte for byte when the output is piped (the unconstrained
//! width case; see `tests/analyze_table_differential.rs`).
//!
//! Implemented: `exit-status` ([`exit_status`]), `architectures`
//! ([`architectures`]) and `capability` ([`capabilities`]) — the horizontal
//! table verbs over the ported data tables in [`crate::exit_status`],
//! [`crate::architecture`] and [`crate::capability`] — and the three
//! time verbs `timespan` ([`timespan`]), `timestamp` ([`timestamp`]) and
//! `calendar` ([`calendar`]), which build the vertical (field-name) table
//! that `systemd-analyze` prints for each of `src/analyze/analyze-timespan.c`
//! `verb_timespan`, `src/analyze/analyze-timestamp.c` `verb_timestamp` and
//! `src/analyze/analyze-calendar.c` `verb_calendar`, over the ported
//! time code in [`crate::parse`], [`crate::timestamp`] and
//! [`crate::calendar`]. The glue itself is not a port of any single upstream
//! function and carries no `// port:` annotation.
//!
//! The time verbs take the current time `now` and a [`Clock`] (the C
//! library's time-zone state) so a test can fix both; the only non-matching
//! pieces are the now-relative lines (`From now`, and `Next elapse` and its
//! `(in UTC)`), which `tests/analyze_time_differential.rs` leaves out of the
//! comparison. Two small pieces upstream reads from process state are not
//! ported and are approximated here (each documented at its use): whether
//! the `µ` glyph is spelled in UTF-8 ([`locale_is_utf8`], upstream's
//! `is_locale_utf8()`), and whether the local zone is UTC
//! ([`in_utc_timezone`], upstream's `in_utc_timezone()`).
#![forbid(unsafe_code)]

use crate::format_table::{Cell, Table};
use crate::localtime::Clock;
use crate::parse::{self, USEC_PER_SEC};
use crate::timestamp::{self, TimestampStyle, FORMAT_TIMESTAMP_MAX};
use crate::{architecture, calendar, capability, exit_status};

/// What a verb produced: the bytes it would write to stdout and stderr, and
/// whether it succeeded (exit `0`) or failed (exit `1`). Mirrors how each
/// `verb_*` returns `0` after printing a table, or logs one error and
/// returns a negative errno (which `systemd-analyze` maps to exit `1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    /// The rendered table (empty on error, since the verb returns before
    /// printing).
    pub stdout: Vec<u8>,
    /// The error message (with its trailing newline), empty on success.
    pub stderr: Vec<u8>,
    /// `true` for exit `0`, `false` for exit `1`.
    pub success: bool,
}

impl Output {
    /// A success: `stdout`, no error, exit 0.
    fn ok(stdout: Vec<u8>) -> Output {
        Output { stdout, stderr: Vec::new(), success: true }
    }

    /// An error: the message `"<prefix><arg><suffix>\n"`, no stdout, exit 1.
    fn error(prefix: &[u8], arg: &[u8], suffix: &[u8]) -> Output {
        let mut stderr = Vec::with_capacity(prefix.len() + arg.len() + suffix.len() + 1);
        stderr.extend_from_slice(prefix);
        stderr.extend_from_slice(arg);
        stderr.extend_from_slice(suffix);
        stderr.push(b'\n');
        Output { stdout: Vec::new(), stderr, success: false }
    }

    /// An error whose message is a fixed string (with its trailing newline).
    fn message(msg: &[u8]) -> Output {
        Output { stdout: Vec::new(), stderr: msg.to_vec(), success: false }
    }
}

/// A header cell from a string literal.
fn header(s: &str) -> Cell {
    Cell::header(s.as_bytes())
}

/// A string cell from a string literal.
fn text(s: &str) -> Cell {
    Cell::str(s.as_bytes())
}

/// `verb_exit_status`: a table of exit statuses (`NAME`, `STATUS`, `CLASS`),
/// the whole set when `args` is empty, or just the ones named (by name or by
/// number) otherwise. `STATUS` is right-aligned. A name or number that is
/// not a valid exit status is one error, printed to stderr, exit 1.
#[must_use]
pub fn exit_status(args: &[Vec<u8>]) -> Output {
    let mut table = Table::new(3);
    table.add_cell(header("name"));
    let status = table.add_cell(header("status"));
    table.add_cell(header("class"));
    table.set_align_percent(status, 100);

    if args.is_empty() {
        for &(code, name, cl) in exit_status::MAPPINGS {
            table.add_cell(text(name));
            table.add_cell(Cell::Int(i32::from(code)));
            table.add_cell(text(cl.as_str()));
        }
    } else {
        for arg in args {
            let Some(code) = exit_status::from_string(arg) else {
                return Output::error(b"Invalid exit status \"", arg, b"\".");
            };
            table.add_cell(text(exit_status::name(code).unwrap_or("-")));
            table.add_cell(Cell::Int(i32::from(code)));
            table.add_cell(text(exit_status::class(code).unwrap_or("-")));
        }
    }
    Output::ok(table.render())
}

/// The support label `add_arch()` gives architecture `a` (`native`,
/// `secondary` or `foreign`). The `uname` label is not reachable here (see
/// the [`crate::architecture`] note on `uname_architecture`).
fn arch_support(a: u32) -> &'static str {
    if a == architecture::native() {
        "native"
    } else if architecture::secondary() == Some(a) {
        "secondary"
    } else {
        "foreign"
    }
}

/// `add_arch()`: one architecture row (its name and support label).
fn add_arch(table: &mut Table, a: u32) {
    table.add_cell(text(architecture::to_string(a).unwrap_or("")));
    table.add_cell(text(arch_support(a)));
}

/// `verb_architectures`: a table of architectures (`NAME`, `SUPPORT`; the
/// hidden `id`/enum column upstream uses only for sorting is omitted). The
/// whole set in enum order when `args` is empty, or the ones named
/// (including the keywords `native`, `uname`, `secondary`) sorted by enum
/// value otherwise. An unknown name is one error, exit 1.
#[must_use]
pub fn architectures(args: &[Vec<u8>]) -> Output {
    let mut table = Table::new(2);
    table.add_cell(header("name"));
    table.add_cell(header("support"));

    if args.is_empty() {
        for a in 0..architecture::count() {
            add_arch(&mut table, a);
        }
    } else {
        let mut ids = Vec::with_capacity(args.len());
        for arg in args {
            let a = if arg.as_slice() == b"native" || arg.as_slice() == b"uname" {
                // uname_architecture() is not ported; it equals
                // native_architecture() in this environment.
                architecture::native()
            } else if arg.as_slice() == b"secondary" {
                match architecture::secondary() {
                    Some(a) => a,
                    None => return Output::message(b"No secondary architecture.\n"),
                }
            } else {
                match architecture::from_string(arg) {
                    Some(a) => a,
                    None => return Output::error(b"Architecture \"", arg, b"\" not known."),
                }
            };
            ids.push(a);
        }
        // `table_set_sort(table, 0)`: sort by the enum id, stably.
        ids.sort_unstable();
        for a in ids {
            add_arch(&mut table, a);
        }
    }
    Output::ok(table.render())
}

/// `table_add_capability()`: one capability row (its name, or `cap_???` when
/// unnamed, and its number).
fn add_capability(table: &mut Table, c: u32) {
    table.add_cell(text(capability::capability_to_name(c).unwrap_or("cap_???")));
    table.add_cell(Cell::Uint(c));
}

/// `verb_capabilities`: a table of capabilities (`NAME`, `NUMBER`; `NUMBER`
/// right-aligned). Every capability up to the running kernel's last one when
/// `args` is empty, or the ones named (by name or number) sorted by number
/// otherwise. A name or number beyond the last known capability is one
/// error, exit 1.
#[must_use]
pub fn capabilities(args: &[Vec<u8>]) -> Output {
    let mut table = Table::new(2);
    table.add_cell(header("name"));
    let number = table.add_cell(header("number"));
    table.set_align_percent(number, 100);

    // `last_cap = MAX(CAP_LAST_CAP, cap_last_cap())`.
    let last = capability::CAP_LAST_CAP.max(capability::cap_last_cap());

    if args.is_empty() {
        for c in 0..=last {
            add_capability(&mut table, c);
        }
    } else {
        let mut caps = Vec::with_capacity(args.len());
        for arg in args {
            match capability::capability_from_name(arg) {
                Some(c) if c <= last => caps.push(c),
                _ => return Output::error(b"Capability \"", arg, b"\" is not known."),
            }
        }
        // `table_set_sort(table, 1)`: sort by number, stably.
        caps.sort_unstable();
        for c in caps {
            add_capability(&mut table, c);
        }
    }
    Output::ok(table.render())
}

// ===========================================================================
// The time verbs: timespan, timestamp, calendar.
//
// Each builds the vertical (field-name) table that `table_new_vertical()`
// makes: two columns, the header row hidden, the first column right-aligned
// and the second left. A `TABLE_FIELD` cell is a string with a `:` appended.
// ===========================================================================

/// `table_new_vertical()`: a two-column table whose header row (`key`,
/// `value`) is hidden and whose first column is right-aligned (100), the
/// second left (0). Field/value rows added afterwards inherit those
/// alignments from the header cells above them.
fn vertical() -> Table {
    let mut table = Table::new(2);
    let key = table.add_cell(header("key"));
    table.set_align_percent(key, 100);
    table.add_cell(header("value")); // align 0 (the default)
    table.set_header(false);
    table
}

/// Add one `TABLE_FIELD`, value row: the field name with a trailing colon in
/// the right-aligned first column, the value bytes in the second.
fn field(table: &mut Table, name: &[u8], value: &[u8]) {
    let mut f = Vec::with_capacity(name.len() + 1);
    f.extend_from_slice(name);
    f.push(b':');
    table.add_cell(Cell::Str(f));
    table.add_cell(Cell::Str(value.to_vec()));
}

/// The message `strerror()` gives for the errnos the time parsers return
/// (`%m` in the error strings). The default is the one for `EINVAL`, the
/// error these parsers return for almost everything malformed.
fn strerror(e: i32) -> &'static [u8] {
    match e {
        2 => b"No such file or directory",     // ENOENT
        34 => b"Numerical result out of range", // ERANGE
        35 => b"Resource deadlock avoided",     // EDEADLK
        105 => b"No buffer space available",    // ENOBUFS
        _ => b"Invalid argument",               // EINVAL and the fallback
    }
}

/// `is_locale_utf8()` as far as it decides the `µ` glyph here: upstream
/// defaults to UTF-8 and only a false-y `$SYSTEMD_UTF8` or an explicit
/// non-UTF-8 `LC_CTYPE` turns it off. The `setlocale()`/`nl_langinfo()`
/// path needs the C library and is not ported; we honour `$SYSTEMD_UTF8`
/// and otherwise default to `true`, which matches the oracle whenever the
/// environment is cleared (as the differential test runs it) and in the
/// common case.
fn locale_is_utf8() -> bool {
    match std::env::var_os("SYSTEMD_UTF8") {
        Some(v) => !matches!(
            v.as_encoded_bytes(),
            b"0" | b"no" | b"false" | b"off" | b"n" | b"f"
        ),
        None => true,
    }
}

/// `glyph(GLYPH_MU)` followed by `s`: the field name of the µs row, the
/// `µ` spelled in UTF-8 (`GREEK SMALL LETTER MU`) where [`locale_is_utf8`]
/// holds, else the ASCII `u`.
fn mu_s() -> Vec<u8> {
    let mut v = Vec::new();
    if locale_is_utf8() {
        v.extend_from_slice("\u{03bc}".as_bytes());
    } else {
        v.push(b'u');
    }
    v.push(b's');
    v
}

/// Append a `log_notice` hint line (upstream's `time_parsing_hint()`) to
/// `out`: `Hint: this expression is a valid <desc>. Use 'systemd-analyze
/// <verb> "<p>"' instead?`.
fn push_hint(out: &mut Vec<u8>, desc: &[u8], verb: &[u8], p: &[u8]) {
    out.extend_from_slice(b"Hint: this expression is a valid ");
    out.extend_from_slice(desc);
    out.extend_from_slice(b". Use 'systemd-analyze ");
    out.extend_from_slice(verb);
    out.extend_from_slice(b" \"");
    out.extend_from_slice(p);
    out.extend_from_slice(b"\"' instead?\n");
}

/// `time_parsing_hint()`: for each of `calendar`/`timestamp`/`timespan` that
/// is enabled and for which `p` parses, append its hint to `out`, in that
/// order. The validity checks reuse the ported parsers, so the hints match
/// upstream's for any `p` that parses the same way (the now-relative inputs
/// that `parse_timestamp()` reads differently are avoided in the test).
fn time_parsing_hint(
    out: &mut Vec<u8>,
    p: &[u8],
    now: u64,
    clock: &mut Clock,
    calendar_c: bool,
    timestamp_c: bool,
    timespan_c: bool,
) {
    if calendar_c {
        let zone = clock.local_zone();
        if calendar::from_string(p, &zone).is_ok() {
            push_hint(out, b"calendar specification", b"calendar", p);
        }
    }
    if timestamp_c && matches!(timestamp::parse_timestamp(p, now, clock), timestamp::Parsed::At(_)) {
        push_hint(out, b"timestamp", b"timestamp", p);
    }
    if timespan_c && parse::parse_time(p, USEC_PER_SEC).is_ok() {
        push_hint(out, b"timespan", b"timespan", p);
    }
}

/// `in_utc_timezone()`: whether the local time zone is UTC. Upstream reads
/// the C library's `timezone` and `daylight` globals after `tzset()` and is
/// `true` only when both are zero (standard offset zero, and no daylight
/// saving time). This port does not maintain those globals (see the note in
/// [`crate::calendar`]); we read the loaded zone's current rule instead.
///
/// The zone's current rule — a data file's trailing POSIX `TZ` string, or
/// the value of `$TZ` itself when no file is used — is what glibc parses
/// into `tz_rules`, and from which it sets `timezone` and `daylight`. So a
/// data file's standard and daylight offsets come from re-parsing that
/// string, as glibc does, not from the file's historical time types (which
/// would, for instance, make `Atlantic/Reykjavik` look as if it still kept
/// daylight saving time). Both offsets being zero means both globals are
/// zero. For the rare data file with no trailing rule we fall back to the
/// offset at `now` and whether any time type is a DST type.
///
/// This is a best effort, not an exact match: glibc's globals are *stateful*
/// — set by the last conversion `parse_timestamp` made — so the oracle's
/// `(in UTC)` line can appear or not for the very same zone depending on the
/// date it last converted (observed for `Atlantic/Reykjavik`), and for a
/// zone whose trailing rule has offset zero yet whose file keeps nearby
/// transitions (the Morocco zones). Reproducing that would mean modelling
/// glibc's internal global state, which this port does not. The approximation
/// is right for the ordinary stable zones; the `(in UTC)` line is therefore
/// left out of the differential comparison (its content is the plain
/// `format_timestamp` UTC rendering, which other rows exercise).
fn in_utc_timezone(clock: &mut Clock, now: u64) -> bool {
    use sd_verified::tz;
    clock.tzset();
    let state = clock.state();
    if state.use_tzfile {
        if let Some(spec) = state.tzspec.clone().filter(|s| !s.is_empty()) {
            let mut scratch = tz::tz_new();
            tz::tzset_parse_tz(&mut scratch, &spec, None, true);
            return scratch.rule0.offset == 0 && scratch.rule1.offset == 0;
        }
        // No trailing rule: use the offset at `now` and the file's types.
        let has_dst = state.types.iter().any(|t| t.isdst);
        let secs = (now / USEC_PER_SEC) as i64;
        return !has_dst && matches!(clock.localtime(secs), Some(l) if l.gmtoff == 0);
    }
    state.rule0.offset == 0 && state.rule1.offset == 0
}

/// The `TABLE_TIMESTAMP`/`TABLE_TIMESTAMP_UTC` rendering: `format_timestamp`
/// (pretty) for `utc == false`, `format_timestamp_style(TIMESTAMP_UTC)`
/// otherwise, falling back to `-` as upstream's table does.
fn timestamp_cell(usec: u64, utc: bool, clock: &mut Clock) -> Vec<u8> {
    let style = if utc { TimestampStyle::Utc } else { TimestampStyle::Pretty };
    timestamp::format_timestamp_style(usec, style, FORMAT_TIMESTAMP_MAX, clock)
        .unwrap_or_else(|| b"-".to_vec())
}

/// The `TABLE_TIMESTAMP_RELATIVE` rendering (`format_timestamp_relative`),
/// `-` where it has none. This is the now-relative value the differential
/// test excludes.
fn relative_cell(usec: u64, now: u64) -> Vec<u8> {
    timestamp::format_timestamp_relative(usec, now, false).unwrap_or_else(|| b"-".to_vec())
}

/// Decimal text of a `u64`, zero-padded to at least `width` digits.
fn decimal(v: u64, width: usize) -> Vec<u8> {
    let s = v.to_string().into_bytes();
    if s.len() >= width {
        s
    } else {
        let mut out = vec![b'0'; width - s.len()];
        out.extend_from_slice(&s);
        out
    }
}

/// `verb_timespan`: for each argument, a vertical table of `Original` (the
/// input), the microsecond count, and the `Human` form
/// ([`crate::timestamp::format_timespan`]). A parse error stops the run and
/// is reported like upstream's, with hints that the input may be a calendar
/// specification or a timestamp. Tables are separated by a blank line.
#[must_use]
pub fn timespan(args: &[Vec<u8>], now: u64, clock: &mut Clock) -> Output {
    let mut stdout = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        match parse::parse_time(arg, USEC_PER_SEC) {
            Err(e) => {
                let mut stderr = Vec::new();
                stderr.extend_from_slice(b"Failed to parse time span '");
                stderr.extend_from_slice(arg);
                stderr.extend_from_slice(b"': ");
                stderr.extend_from_slice(strerror(e));
                stderr.push(b'\n');
                time_parsing_hint(&mut stderr, arg, now, clock, true, true, false);
                // `verb_timespan` returns on the first failure.
                return Output { stdout, stderr, success: false };
            }
            Ok(usec) => {
                let mut table = vertical();
                field(&mut table, b"Original", arg);
                field(&mut table, &mu_s(), &decimal(usec, 0));
                field(&mut table, b"Human", &timestamp::format_timespan(usec, 0));
                stdout.extend_from_slice(&table.render());
                // `putchar('\n')` after each table but the last.
                if i + 1 < args.len() {
                    stdout.push(b'\n');
                }
            }
        }
    }
    Output { stdout, stderr: Vec::new(), success: true }
}

/// The `UNIX seconds` value: `@SECONDS`, with `.MICROSECONDS` (six digits)
/// appended when the time is not a whole second.
fn unix_seconds(usec: u64) -> Vec<u8> {
    let mut v = vec![b'@'];
    v.extend_from_slice(&decimal(usec / USEC_PER_SEC, 0));
    let frac = usec % USEC_PER_SEC;
    if frac != 0 {
        v.push(b'.');
        v.extend_from_slice(&decimal(frac, 6));
    }
    v
}

/// `test_timestamp_one`: the vertical table for one timestamp — `Original
/// form`, `Normalized form`, the `(in UTC)` form when the local zone is not
/// UTC, `UNIX seconds`, and the now-relative `From now`.
fn timestamp_table(arg: &[u8], usec: u64, now: u64, clock: &mut Clock) -> Vec<u8> {
    let mut table = vertical();
    field(&mut table, b"Original form", arg);
    field(&mut table, b"Normalized form", &timestamp_cell(usec, false, clock));
    if !in_utc_timezone(clock, now) {
        field(&mut table, b"(in UTC)", &timestamp_cell(usec, true, clock));
    }
    field(&mut table, b"UNIX seconds", &unix_seconds(usec));
    field(&mut table, b"From now", &relative_cell(usec, now));
    table.render()
}

/// `verb_timestamp`: for each argument, the table [`timestamp_table`] builds,
/// or an error (with a hint that the input may be a calendar specification or
/// a timespan) to stderr. Unlike `timespan`, a failure does not stop the run
/// (`RET_GATHER`). A blank line precedes every table but the first.
#[must_use]
pub fn timestamp(args: &[Vec<u8>], now: u64, clock: &mut Clock) -> Output {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let mut success = true;
    for (i, arg) in args.iter().enumerate() {
        // `puts("")` before each argument but the first.
        if i > 0 {
            stdout.push(b'\n');
        }
        match timestamp::parse_timestamp(arg, now, clock) {
            timestamp::Parsed::At(usec) => {
                stdout.extend_from_slice(&timestamp_table(arg, usec, now, clock));
            }
            timestamp::Parsed::Err(e) => {
                stderr.extend_from_slice(b"Failed to parse \"");
                stderr.extend_from_slice(arg);
                stderr.extend_from_slice(b"\": ");
                stderr.extend_from_slice(strerror(e));
                stderr.push(b'\n');
                time_parsing_hint(&mut stderr, arg, now, clock, true, false, true);
                success = false;
            }
            // glibc's own code has no defined answer for this zone; upstream
            // never reaches it for a defined zone. Report it as a parse
            // failure so the run still ends with exit 1.
            timestamp::Parsed::Unsupported => {
                stderr.extend_from_slice(b"Failed to parse \"");
                stderr.extend_from_slice(arg);
                stderr.extend_from_slice(b"\": ");
                stderr.extend_from_slice(strerror(22));
                stderr.push(b'\n');
                success = false;
            }
        }
    }
    Output { stdout, stderr, success }
}

/// `weekday_to_string()` for the weekday index
/// [`crate::calendar::calendar_spec_weekday_conflicts`] returns (0 is
/// Monday).
fn weekday_name(wday: i32) -> &'static [u8] {
    match wday {
        0 => b"Mon",
        1 => b"Tue",
        2 => b"Wed",
        3 => b"Thu",
        4 => b"Fri",
        5 => b"Sat",
        6 => b"Sun",
        _ => b"?",
    }
}

/// `test_calendar_one`: the table for one calendar specification, appended to
/// `stdout`, or an error (and hint) to `stderr`. Returns whether it
/// succeeded. The weekday-mismatch warning (`warn_on_weekday_mismatch`) and
/// the now-relative `Next elapse`/`(in UTC)`/`From now` lines are produced as
/// upstream does; the differential test leaves the now-relative ones out.
fn calendar_one(
    p: &[u8],
    base: u64,
    now: u64,
    clock: &mut Clock,
    stdout: &mut Vec<u8>,
    stderr: &mut Vec<u8>,
) -> bool {
    let zone = clock.local_zone();
    let spec = match calendar::from_string(p, &zone) {
        Ok(s) => s,
        Err(e) => {
            stderr.extend_from_slice(b"Failed to parse calendar specification '");
            stderr.extend_from_slice(p);
            stderr.extend_from_slice(b"': ");
            stderr.extend_from_slice(strerror(e));
            stderr.push(b'\n');
            time_parsing_hint(stderr, p, now, clock, false, true, true);
            return false;
        }
    };

    // `warn_on_weekday_mismatch`: a day of the week that cannot fall on the
    // fixed date means the timer never elapses.
    if let Some(wday) = calendar::calendar_spec_weekday_conflicts(&spec) {
        if let (Some(y), Some(mo), Some(d)) =
            (spec.year.first(), spec.month.first(), spec.day.first())
        {
            stderr.extend_from_slice(b"Weekday constraint does not match the fixed date ");
            stderr.extend_from_slice(&decimal(u64::try_from(y.start).unwrap_or(0), 4));
            stderr.push(b'-');
            stderr.extend_from_slice(&decimal(u64::try_from(mo.start).unwrap_or(0), 2));
            stderr.push(b'-');
            stderr.extend_from_slice(&decimal(u64::try_from(d.start).unwrap_or(0), 2));
            stderr.extend_from_slice(b" (which is a ");
            stderr.extend_from_slice(weekday_name(wday));
            stderr.extend_from_slice(b"), so this timer will never elapse.\n");
        }
    }

    let normalized = calendar::calendar_spec_to_string(&spec, &zone);

    // Compute the first elapse before building the table: on an error other
    // than "does not elapse again" upstream prints no table at all.
    let next = calendar::calendar_spec_next_usec(&spec, base, clock);
    if let calendar::Next::Err(e) = next {
        if e != calendar::ENOENT {
            stderr.extend_from_slice(b"Failed to determine next elapse for '");
            stderr.extend_from_slice(p);
            stderr.extend_from_slice(b"': ");
            stderr.extend_from_slice(strerror(e));
            stderr.push(b'\n');
            return false;
        }
    }

    let mut table = vertical();
    // `Original form` only when the normalized form differs (streq(t, p)).
    if normalized != p {
        field(&mut table, b"Original form", p);
    }
    field(&mut table, b"Normalized form", &normalized);
    match next {
        calendar::Next::At(elapse) => {
            field(&mut table, b"Next elapse", &timestamp_cell(elapse, false, clock));
            if !in_utc_timezone(clock, now) {
                field(&mut table, b"(in UTC)", &timestamp_cell(elapse, true, clock));
            }
            field(&mut table, b"From now", &relative_cell(elapse, now));
        }
        // "does not elapse again": one "never" line.
        calendar::Next::Err(_) => field(&mut table, b"Next elapse", b"never"),
        // No defined answer for this zone; upstream has no such state. Print
        // the deterministic head and stop (no elapse line).
        calendar::Next::Unsupported => {}
    }
    stdout.extend_from_slice(&table.render());
    true
}

/// `verb_calendar`: for each argument, the table [`calendar_one`] builds (or
/// its error, and a hint that the input may be a timestamp or a timespan).
/// `base` is the base time for the elapse search (upstream's `--base-time`
/// or the current time); failures do not stop the run (`RET_GATHER`). A
/// blank line follows every table but the last.
#[must_use]
pub fn calendar(args: &[Vec<u8>], base: u64, now: u64, clock: &mut Clock) -> Output {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let mut success = true;
    for (i, arg) in args.iter().enumerate() {
        if !calendar_one(arg, base, now, clock, &mut stdout, &mut stderr) {
            success = false;
        }
        // `putchar('\n')` after each argument but the last, unconditionally.
        if i + 1 < args.len() {
            stdout.push(b'\n');
        }
    }
    Output { stdout, stderr, success }
}
