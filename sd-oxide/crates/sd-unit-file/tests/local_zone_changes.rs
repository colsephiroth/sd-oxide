// SPDX-License-Identifier: LGPL-2.1-or-later
//! When a change of the local time zone's file is seen. glibc looks at
//! `/etc/localtime` again in each `mktime()` and `tzset()` while `TZ` is
//! unset, and at no other time; so do [`Clock`] and, through it, the
//! calendar expressions and the timestamps.
//!
//! No test changes `/etc/localtime`: the file is one of the test's own,
//! which [`Clock::with_default_file`] takes in its place. The values
//! expected of `calendar_spec_next_usec()` are those of systemd v263 and
//! glibc 2.39, which a program linked against that build gave for the same
//! sequence of files, in a mount namespace with a directory of its own over
//! the one `/etc/localtime` points into.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use sd_unit_file::calendar::{calendar_spec_next_usec, from_string, CalendarSpec, LocalZone, Next};
use sd_unit_file::localtime::Clock;
use sd_unit_file::timestamp::{parse_timestamp, Parsed};
use sd_verified::civil::Tm;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;

/// Thu 2026-01-15 04:00:00 UTC: 05:00 in Berlin, 13:00 in Tokyo, 23:00 of
/// the day before in New York.
const BASE: u64 = 1_768_449_600_000_000;

/// A directory with one zone file, `local`.
struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("sd-oxide-local-zone-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Dir(dir)
    }

    fn file(&self) -> Vec<u8> {
        self.0.join("local").as_os_str().as_bytes().to_vec()
    }

    /// Another file under the same name, as `timedatectl set-timezone`
    /// leaves it.
    fn put(&self, zone: &str) {
        let new = self.0.join("new");
        std::fs::write(&new, std::fs::read(format!("/usr/share/zoneinfo/{zone}")).unwrap()).unwrap();
        std::fs::rename(&new, self.0.join("local")).unwrap();
    }

    fn remove(&self) {
        std::fs::remove_file(self.0.join("local")).unwrap();
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn spec(s: &str) -> CalendarSpec {
    // These expressions hold no `@TIMESTAMP`, so parsing needs no live zone.
    from_string(s.as_bytes(), &LocalZone::utc(), &mut sd_verified::tz::tz_new()).unwrap()
}

#[test]
fn next_elapse_follows_the_file() {
    let dir = Dir::new("calendar");
    let (noon, berlin_noon) = (spec("*-*-* 12:00:00"), spec("*-*-* 12:00:00 Europe/Berlin"));
    dir.put("Europe/Berlin");
    let mut clock = Clock::with_default_file(None, None, &dir.file());
    let next = |spec: &CalendarSpec, clock: &mut Clock| calendar_spec_next_usec(spec, BASE, clock);

    // Thu 12:00 in Berlin
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_474_800_000_000));

    // The search starts from the fields localtime_r() gives, and those are
    // of the old zone: 05:00. The first mktime() after it sees the new
    // one, where the noon after that is Thu 12:00 in Tokyo, which is over.
    dir.put("Asia/Tokyo");
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_446_000_000_000));
    // Fri 12:00 in Tokyo
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_532_400_000_000));

    // With a tzset() after the change, which is what upstream's manager
    // does when it is told of one, the first answer is right: Thu 12:00 in
    // New York.
    dir.put("America/New_York");
    clock.tzset();
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_496_400_000_000));

    // An expression that names its zone does not see the file, but the
    // tzset() that puts TZ back does.
    dir.put("Asia/Tokyo");
    assert_eq!(next(&berlin_noon, &mut clock), Next::At(1_768_474_800_000_000));
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_532_400_000_000));

    // Without the file local time is UTC, after the fields of 13:00 in
    // Tokyo: Fri 12:00, then Thu 12:00.
    dir.remove();
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_564_800_000_000));
    assert_eq!(next(&noon, &mut clock), Next::At(1_768_478_400_000_000));
}

#[test]
fn a_zone_that_tz_names_stays_as_it_was_read() {
    let dir = Dir::new("named");
    let noon = spec("*-*-* 12:00:00");
    dir.put("Europe/Berlin");
    let mut clock = Clock::new(Some(b"local"), Some(dir.0.as_os_str().as_bytes()));
    for zone in ["Asia/Tokyo", "America/New_York"] {
        assert_eq!(calendar_spec_next_usec(&noon, BASE, &mut clock), Next::At(1_768_474_800_000_000));
        dir.put(zone);
    }
    assert_eq!(calendar_spec_next_usec(&noon, BASE, &mut clock), Next::At(1_768_474_800_000_000));
}

#[test]
fn localtime_waits_for_mktime() {
    let dir = Dir::new("calls");
    dir.put("Europe/Berlin");
    let mut clock = Clock::with_default_file(None, None, &dir.file());
    let secs = (BASE / 1_000_000) as i64;
    let hour = |clock: &mut Clock| clock.localtime(secs).unwrap().tm.hour;
    assert_eq!(hour(&mut clock), 5);
    dir.put("Asia/Tokyo");
    assert_eq!(hour(&mut clock), 5);
    let tm = Tm { year: 126, mon: 0, mday: 15, hour: 13, min: 0, sec: 0, wday: 0, isdst: -1 };
    // timegm() does not look either.
    assert_eq!(clock.timegm(&tm).unwrap().0, secs + 9 * 3600);
    assert_eq!(hour(&mut clock), 5);
    assert_eq!(clock.mktime(&tm).unwrap().0, secs);
    assert_eq!(hour(&mut clock), 13);
}

#[test]
fn a_timestamp_is_read_in_the_new_zone() {
    let dir = Dir::new("timestamp");
    dir.put("Europe/Berlin");
    let mut clock = Clock::with_default_file(None, None, &dir.file());
    // parse_timestamp() starts with tzset().
    assert_eq!(parse_timestamp(b"2026-01-15 05:00", BASE, &mut clock), Parsed::At(BASE));
    dir.put("Asia/Tokyo");
    assert_eq!(parse_timestamp(b"13:00", BASE, &mut clock), Parsed::At(BASE));
}
