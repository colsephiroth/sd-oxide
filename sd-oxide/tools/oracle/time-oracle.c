/* SPDX-License-Identifier: LGPL-2.1-or-later */
/*
 * Oracle for sd-oxide's time spans and timestamps: runs format_timespan(),
 * parse_time(), format_timestamp_style(), format_timestamp_relative_full()
 * and parse_timestamp() from a systemd v263 build on cases read from stdin.
 * Build it with tools/oracle/build-time-oracle.sh. The time zone is the one
 * of its environment (TZ, TZDIR), until a Z line changes it.
 *
 * Input, one case per line, fields separated by one space. STRING is the
 * bytes in hex, "-" for the empty string.
 *     S USEC ACCURACY        format_timespan(), FORMAT_TIMESPAN_MAX bytes
 *     P UNIT STRING          parse_time()
 *     F STYLE SIZE USEC      format_timestamp_style() into SIZE bytes
 *     R SIGN IMPLICIT DELTA  format_timestamp_relative_full() of the
 *                            realtime clock's now() plus (SIGN "+") or
 *                            minus (SIGN "-") DELTA
 *     T STRING               parse_timestamp()
 *     N                      now(CLOCK_REALTIME)
 *     W                      get_timezones(): "ok" then each zone in hex
 *     C                      get_timezone()
 *     V                      get_timezone_prefer_env()
 *     E                      etc_localtime()
 *     Z STRING               setenv("TZ", STRING) and tzset(); "!" for
 *                            unsetenv()
 *     L SECONDS              localtime_r()
 *     G SECONDS              gmtime_r()
 *     M YEAR MON MDAY HOUR MIN SEC ISDST    mktime() of these tm_ fields
 *     K YEAR MON MDAY HOUR MIN SEC ISDST    timegm()
 *
 * The last five are the C library's own functions, for the port of glibc
 * in sd_verified::tz. They print the fields of the struct tm in the order
 * year, mon, mday, hour, min, sec, wday, yday, isdst, gmtoff, the name of
 * the zone and tzname[0] and tzname[1] as they are after the call, names
 * in hex. M and K print the time first.
 *
 * Output, one line per case: "ok TEXT" or "ok NUMBER", "null" where the
 * function returned NULL, "err ERRNO" (the positive number) where it failed.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "alloc-util.h"
#include "log.h"
#include "strv.h"
#include "time-util.h"

static char *unhex(const char *s) {
        size_t n = strcmp(s, "-") == 0 ? 0 : strlen(s) / 2;
        char *out = calloc(n + 1, 1);
        if (!out)
                exit(EXIT_FAILURE);
        for (size_t i = 0; i < n; i++) {
                unsigned v;
                if (sscanf(s + 2 * i, "%2x", &v) != 1)
                        exit(EXIT_FAILURE);
                out[i] = (char) v;
        }
        return out;
}

static void put_hex(const char *s) {
        if (!s || !*s) {
                printf(" %s", s ? "-" : "~");
                return;
        }
        putchar(' ');
        for (; *s; s++)
                printf("%02x", (unsigned char) *s);
}

static void put_tm(const struct tm *tm) {
        printf(" %d %d %d %d %d %d %d %d %d %ld", tm->tm_year, tm->tm_mon, tm->tm_mday, tm->tm_hour,
               tm->tm_min, tm->tm_sec, tm->tm_wday, tm->tm_yday, tm->tm_isdst, tm->tm_gmtoff);
        put_hex(tm->tm_zone);
        put_hex(tzname[0]);
        put_hex(tzname[1]);
        putchar('\n');
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;

        log_set_max_level(LOG_NULL);

        while (getline(&line, &cap, stdin) > 0) {
                static char hex[65536];
                unsigned long long a, b;
                unsigned style, size, implicit;
                char sign[2];
                long long t;
                int f[7];
                usec_t u;
                int r;

                line[strcspn(line, "\n")] = 0;

                if (sscanf(line, "S %llu %llu", &a, &b) == 2) {
                        char buf[FORMAT_TIMESPAN_MAX];
                        printf("ok %s\n", format_timespan(buf, sizeof buf, a, b));

                } else if (sscanf(line, "P %llu %65535s", &a, hex) == 2) {
                        char *s = unhex(hex);
                        r = parse_time(s, &u, a);
                        if (r < 0)
                                printf("err %i\n", -r);
                        else
                                printf("ok %llu\n", (unsigned long long) u);
                        free(s);

                } else if (sscanf(line, "F %u %u %llu", &style, &size, &a) == 3) {
                        char buf[256];
                        if (style >= _TIMESTAMP_STYLE_MAX || size < 1 || size > sizeof buf)
                                return EXIT_FAILURE;
                        const char *p = format_timestamp_style(buf, size, a, style);
                        if (p)
                                printf("ok %s\n", p);
                        else
                                printf("null\n");

                } else if (sscanf(line, "R %1s %u %llu", sign, &implicit, &a) == 3) {
                        char buf[FORMAT_TIMESTAMP_RELATIVE_MAX];
                        usec_t n = now(CLOCK_REALTIME);
                        const char *p = format_timestamp_relative_full(
                                        buf, sizeof buf, sign[0] == '-' ? n - a : n + a, CLOCK_REALTIME, implicit);
                        if (p)
                                printf("ok %s\n", p);
                        else
                                printf("null\n");

                } else if (sscanf(line, "T %65535s", hex) == 1) {
                        char *s = unhex(hex);
                        r = parse_timestamp(s, &u);
                        if (r < 0)
                                printf("err %i\n", -r);
                        else
                                printf("ok %llu\n", (unsigned long long) u);
                        free(s);

                } else if (sscanf(line, "Z %65535s", hex) == 1) {
                        if (strcmp(hex, "!") == 0)
                                unsetenv("TZ");
                        else {
                                char *s = unhex(hex);
                                setenv("TZ", s, 1);
                                free(s);
                        }
                        tzset();
                        printf("ok");
                        put_hex(tzname[0]);
                        put_hex(tzname[1]);
                        putchar('\n');

                } else if (sscanf(line, "%1[LG] %lld", sign, &t) == 2) {
                        struct tm tm = {};
                        time_t tt = (time_t) t;
                        if (sign[0] == 'L' ? localtime_r(&tt, &tm) : gmtime_r(&tt, &tm)) {
                                printf("ok");
                                put_tm(&tm);
                        } else
                                printf("null\n");

                } else if (sscanf(line, "%1[MK] %d %d %d %d %d %d %d", sign, &f[0], &f[1], &f[2], &f[3], &f[4], &f[5], &f[6]) == 8) {
                        struct tm tm = {
                                .tm_year = f[0], .tm_mon = f[1], .tm_mday = f[2], .tm_hour = f[3],
                                .tm_min = f[4], .tm_sec = f[5], .tm_isdst = f[6], .tm_wday = -7,
                        };
                        time_t tt = sign[0] == 'M' ? mktime(&tm) : timegm(&tm);
                        /* mktime() sets tm_wday where it succeeds. */
                        if (tm.tm_wday == -7)
                                printf("err %d\n", tm.tm_isdst);
                        else {
                                printf("ok %lld", (long long) tt);
                                put_tm(&tm);
                        }

                } else if (strcmp(line, "W") == 0) {
                        /* get_timezones(): the sorted, de-duplicated zone
                         * names, each in hex after "ok", or "err ERRNO". */
                        _cleanup_strv_free_ char **l = NULL;
                        r = get_timezones(&l);
                        if (r < 0)
                                printf("err %i\n", -r);
                        else {
                                printf("ok");
                                STRV_FOREACH(z, l)
                                        put_hex(*z);
                                putchar('\n');
                        }

                } else if (strcmp(line, "C") == 0) {
                        /* get_timezone() */
                        _cleanup_free_ char *tz = NULL;
                        r = get_timezone(&tz);
                        if (r < 0)
                                printf("err %i\n", -r);
                        else {
                                printf("ok");
                                put_hex(tz);
                                putchar('\n');
                        }

                } else if (strcmp(line, "V") == 0) {
                        /* get_timezone_prefer_env() */
                        _cleanup_free_ char *tz = NULL;
                        r = get_timezone_prefer_env(&tz);
                        if (r < 0)
                                printf("err %i\n", -r);
                        else {
                                printf("ok");
                                put_hex(tz);
                                putchar('\n');
                        }

                } else if (strcmp(line, "E") == 0) {
                        /* etc_localtime() */
                        printf("ok");
                        put_hex(etc_localtime());
                        putchar('\n');

                } else if (strcmp(line, "N") == 0)
                        printf("ok %llu\n", (unsigned long long) now(CLOCK_REALTIME));
                else
                        return EXIT_FAILURE;
        }
        free(line);
        return EXIT_SUCCESS;
}
