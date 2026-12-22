/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* What systemd v263 answers, for the differential test of the JSON text
 * layer (crates/sd-verified/src/json.rs): this program is linked against
 * the libsystemd-shared of a v263 build and prints what sd_json_parse()
 * and sd_json_variant_format() return for each command read from standard
 * input, one line a command. The test computes the same lines from the
 * Rust and compares.
 *
 *   parse FLAGS STRING
 *
 * FLAGS are the sd_json_parse_flags_t as a decimal number. STRING is
 * bytes in hex after an "x", or "-" for NULL. The answer is the return
 * value and what is left in reterr_line and reterr_column, which are set
 * to 4242 before the call; then, for a value, what
 * sd_json_variant_format() returns for each set of flags below, with the
 * text in hex. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sd-json.h"

#include "log.h"
#include "log-assert-critical.h"

static int unhex(char c) {
        if (c >= '0' && c <= '9')
                return c - '0';
        if (c >= 'a' && c <= 'f')
                return c - 'a' + 10;
        return -1;
}

/* "x" and hex digits: the bytes, NUL-terminated; "-": NULL. */
static char* arg_bytes(const char *a) {
        size_t n;
        char *out;

        if (!a || a[0] != 'x')
                return NULL;
        n = strlen(a + 1) / 2;
        out = malloc(n + 1);
        if (!out)
                exit(3);
        for (size_t i = 0; i < n; i++)
                out[i] = (char) (unhex(a[1 + 2*i]) << 4 | unhex(a[2 + 2*i]));
        out[n] = 0;
        return out;
}

static const sd_json_format_flags_t format_flags[] = {
        0,
        SD_JSON_FORMAT_NEWLINE,
        SD_JSON_FORMAT_PRETTY,
        SD_JSON_FORMAT_SSE,
        SD_JSON_FORMAT_SEQ,
        SD_JSON_FORMAT_PRETTY|SD_JSON_FORMAT_NEWLINE|SD_JSON_FORMAT_SSE|SD_JSON_FORMAT_SEQ,
        SD_JSON_FORMAT_OFF|SD_JSON_FORMAT_PRETTY,
};

static void do_parse(const char *flags, const char *a) {
        char *s = arg_bytes(a);
        unsigned line = 4242, column = 4242;
        sd_json_variant *v = NULL;
        int r;

        r = sd_json_parse(s, (sd_json_parse_flags_t) strtoul(flags, NULL, 10), &v, &line, &column);
        printf("parse r=%d line=%u col=%u", r, line, column);
        if (r >= 0)
                for (size_t i = 0; i < sizeof(format_flags) / sizeof(format_flags[0]); i++) {
                        char *t = NULL;
                        int k;

                        k = sd_json_variant_format(v, format_flags[i], &t);
                        printf(" %u=%d:", (unsigned) format_flags[i], k);
                        for (int j = 0; j < k; j++)
                                printf("%02x", (unsigned char) t[j]);
                        free(t);
                }
        putchar('\n');
        sd_json_variant_unref(v);
        free(s);
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;
        ssize_t n;

        /* A developer build aborts where assert_return() fails; the error
         * it returns in a release build is what is compared. */
        log_set_assert_return_is_critical(false);
        log_set_max_level(LOG_CRIT);

        while ((n = getline(&line, &cap, stdin)) >= 0) {
                char *cmd, *a, *b, *save = NULL;

                if (n > 0 && line[n-1] == '\n')
                        line[n-1] = 0;
                cmd = strtok_r(line, " ", &save);
                if (!cmd)
                        continue;
                a = strtok_r(NULL, " ", &save);
                b = strtok_r(NULL, " ", &save);
                if (strcmp(cmd, "parse") == 0 && a)
                        do_parse(a, b);
                else {
                        fprintf(stderr, "unknown command %s\n", cmd);
                        return 2;
                }
        }
        free(line);
        return 0;
}
