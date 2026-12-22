# Properties of `tz`

The columns and the statuses are explained in [README.md](README.md).

`tz` is a port of glibc 2.39's time zone code (`time/tzfile.c`,
`tzset.c`, `offtime.c`, `mktime.c`). Verus proves that it does not panic
and that every loop ends, for any bytes of a zone file and any `TZ`
string. What it returns is compared with glibc
(`tests/tz_differential.rs`), not proved.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| `mktime()` of the fields `localtime_r()` returned for a time, asked with the `tm_isdst` it returned, gives that time back | code only | | `tz::mktime`, `tz::localtime` | wanted | - |
| In a zone without leap seconds, `gmtime_r()` and `timegm()` are those of `civil` | code only | | `tz::gmtime`, `tz::timegm` | wanted | - |
| The fields `localtime_r()` returns are the fields of UTC at the time plus the offset it reports | code only | | `tz::localtime` | wanted | - |
| A zone file is read to what tzfile(5) says its bytes mean, and a file that is cut short or whose counts do not fit its size is refused | tzfile(5) | | `tz::tzfile_read` | wanted | - |
