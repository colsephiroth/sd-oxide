/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* What systemd v263 answers, for the differential tests of the sd-bus
 * message layer: this program is linked against the libsystemd-shared of a
 * v263 build, which has sd-bus's internal functions too, and prints what
 * they return for each command read from standard input, one line a
 * command. The tests compute the same lines from the Rust and compare.
 *
 * Arguments are bytes in hex after an "x", or "-" for NULL.
 *
 *   sig STRING     signature_is_single() without and with dict entries,
 *                  signature_is_pair(), signature_is_valid() without and
 *                  with, signature_element_length() and its length
 *   name STRING    object_path_is_valid(), interface_name_is_valid(),
 *                  service_name_is_valid(), member_name_is_valid(), and
 *                  the four sd_bus_*_is_valid()
 *   type N         bus_type_is_valid(), _is_basic(), _is_trivial(),
 *                  _is_container(), _get_alignment(), _get_size() of the
 *                  character with that number
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sd-bus.h"

#include "bus-internal.h"
#include "bus-signature.h"
#include "bus-type.h"
#include "log.h"
#include "log-assert-critical.h"

static int unhex(char c) {
        if (c >= '0' && c <= '9')
                return c - '0';
        if (c >= 'a' && c <= 'f')
                return c - 'a' + 10;
        return -1;
}

/* "x" and hex digits: the bytes, NUL-terminated, and their number; "-": NULL. */
static char* arg_bytes(const char *a, size_t *ret_len) {
        size_t n;
        char *out;

        if (!a || a[0] != 'x') {
                if (ret_len)
                        *ret_len = 0;
                return NULL;
        }
        a++;
        n = strlen(a) / 2;
        out = malloc(n + 1);
        if (!out)
                abort();
        for (size_t i = 0; i < n; i++)
                out[i] = (char) (unhex(a[2*i]) * 16 + unhex(a[2*i+1]));
        out[n] = 0;
        if (ret_len)
                *ret_len = n;
        return out;
}

static void do_sig(const char *a) {
        char *s = arg_bytes(a, NULL);
        size_t l = 4242;
        int r;

        r = signature_element_length(s, &l);
        printf("sig single=%d,%d pair=%d valid=%d,%d len=%d:%zu\n",
               signature_is_single(s, false), signature_is_single(s, true),
               signature_is_pair(s),
               signature_is_valid(s, false), signature_is_valid(s, true),
               r, l);
        free(s);
}

static void do_name(const char *a) {
        char *s = arg_bytes(a, NULL);

        printf("name path=%d iface=%d service=%d member=%d pub=%d,%d,%d,%d\n",
               object_path_is_valid(s), interface_name_is_valid(s), service_name_is_valid(s), member_name_is_valid(s),
               sd_bus_object_path_is_valid(s), sd_bus_interface_name_is_valid(s),
               sd_bus_service_name_is_valid(s), sd_bus_member_name_is_valid(s));
        free(s);
}

static void do_type(const char *a) {
        char c = (char) atoi(a);

        printf("type %d %d %d %d %d %d\n",
               bus_type_is_valid(c), bus_type_is_basic(c), bus_type_is_trivial(c), bus_type_is_container(c),
               bus_type_get_alignment(c), bus_type_get_size(c));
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
                char *cmd, *a, *save = NULL;

                if (n > 0 && line[n-1] == '\n')
                        line[n-1] = 0;
                cmd = strtok_r(line, " ", &save);
                if (!cmd)
                        continue;
                a = strtok_r(NULL, " ", &save);
                if (strcmp(cmd, "sig") == 0)
                        do_sig(a);
                else if (strcmp(cmd, "name") == 0)
                        do_name(a);
                else if (strcmp(cmd, "type") == 0)
                        do_type(a ?: "0");
                else {
                        fprintf(stderr, "unknown command %s\n", cmd);
                        return 2;
                }
        }
        free(line);
        return 0;
}
