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
 *   parse BLOB N C a message of these bytes that came with N file
 *                  descriptors, C 1 if control data was truncated, through
 *                  bus_message_from_malloc(): the error, or the header as
 *                  parsed and then everything the reader gives, in five
 *                  passes: every value from where parsing left the read
 *                  position; again after a rewind; sd_bus_message_skip()
 *                  value by value; one skip with the whole signature; and
 *                  each container entered without naming it, rewound,
 *                  skipped through and left. After each pass the read
 *                  position, the open containers and
 *                  sd_bus_message_at_end()
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sd-bus.h"

#include <fcntl.h>
#include <unistd.h>

#include "bus-internal.h"
#include "bus-message.h"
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

static sd_bus *bus;

static void put_hex(const void *p, size_t n) {
        const uint8_t *b = p;

        if (!p) {
                putchar('-');
                return;
        }
        putchar('x');
        for (size_t i = 0; i < n; i++)
                printf("%02x", b[i]);
}

static void put_str(const char *label, const char *s) {
        printf(" %s=", label);
        put_hex(s, s ? strlen(s) : 0);
}

static void put_state(sd_bus_message *m) {
        printf(" r=%zu n=%zu e=%d,%d", m->rindex, m->n_containers,
               sd_bus_message_at_end(m, false), sd_bus_message_at_end(m, true));
}

/* Every value from the read position to the end of the container, or to
 * the first error. */
static int dump(sd_bus_message *m, const int *fds, size_t n_fds) {
        for (;;) {
                const char *contents = NULL;
                char t = 0;
                int r;

                r = sd_bus_message_peek_type(m, &t, &contents);
                if (r < 0) {
                        printf(" !P%d", r);
                        return r;
                }
                if (r == 0)
                        return 0;

                if (bus_type_is_container(t)) {
                        printf(" %c", t);
                        put_hex(contents, contents ? strlen(contents) : 0);
                        putchar('[');
                        r = sd_bus_message_enter_container(m, t, contents);
                        if (r <= 0) {
                                printf(" !E%d", r);
                                return r < 0 ? r : -1;
                        }
                        r = dump(m, fds, n_fds);
                        if (r < 0)
                                return r;
                        r = sd_bus_message_exit_container(m);
                        if (r < 0) {
                                printf(" !X%d", r);
                                return r;
                        }
                        printf(" ]");
                } else {
                        union {
                                uint8_t u8;
                                uint16_t u16;
                                uint32_t u32;
                                uint64_t u64;
                                int i;
                                const char *s;
                        } v = {};

                        r = sd_bus_message_read_basic(m, t, &v);
                        if (r <= 0) {
                                printf(" !B%d", r);
                                return r < 0 ? r : -1;
                        }
                        printf(" %c:", t);
                        switch (t) {
                        case 'y':
                                printf("%u", v.u8);
                                break;
                        case 'b':
                                printf("%d", v.i);
                                break;
                        case 'n':
                        case 'q':
                                printf("%u", v.u16);
                                break;
                        case 'i':
                        case 'u':
                                printf("%u", v.u32);
                                break;
                        case 'h': {
                                size_t j;

                                /* Which of the descriptors it is. */
                                for (j = 0; j < n_fds; j++)
                                        if (fds[j] == v.i)
                                                break;
                                printf("%zu", j);
                                break;
                        }
                        case 'x':
                        case 't':
                        case 'd':
                                printf("%llx", (unsigned long long) v.u64);
                                break;
                        default:
                                put_hex(v.s, strlen(v.s));
                        }
                }
        }
}

static void do_parse(const char *a, const char *b, const char *c) {
        size_t size, n_fds = b ? (size_t) atoi(b) : 0;
        bool ctrunc = c && atoi(c) != 0;
        void *buffer = arg_bytes(a, &size);
        int *fds = NULL, *seen = NULL, r;
        sd_bus_message *m = NULL;

        if (n_fds > 0) {
                fds = calloc(n_fds, sizeof(int));
                seen = calloc(n_fds, sizeof(int));
                if (!fds || !seen)
                        abort();
                for (size_t i = 0; i < n_fds; i++) {
                        fds[i] = seen[i] = open("/dev/null", O_RDONLY|O_CLOEXEC);
                        if (fds[i] < 0)
                                abort();
                }
        }

        r = bus_message_from_malloc(bus, buffer, size, fds, n_fds, ctrunc, NULL, &m);
        if (r < 0) {
                printf("E%d\n", r);
                for (size_t i = 0; i < n_fds; i++)
                        close(fds[i]);
                free(fds);
                free(seen);
                free(buffer);
                return;
        }
        /* The message owns the buffer and the descriptors now. */

        printf("ok k=%u f=%u v=%u e=%c serial=%u reply=%llu",
               m->header->type, m->header->flags, m->header->version, m->header->endian,
               BUS_MESSAGE_BSWAP32(m, m->header->serial), (unsigned long long) m->reply_cookie);
        put_str("path", m->path);
        put_str("iface", m->interface);
        put_str("member", m->member);
        put_str("errname", m->error.name);
        put_str("dest", m->destination);
        put_str("sender", m->sender);
        put_str("errmsg", m->error.message);
        put_str("sig", m->root_container.signature);
        printf(" fields=%zu body=%zu", (size_t) m->fields_size, (size_t) m->user_body_size);
        put_state(m);

        printf(" |");
        (void) dump(m, seen, n_fds);
        put_state(m);

        printf(" | rw=%d", sd_bus_message_rewind(m, true));
        (void) dump(m, seen, n_fds);
        put_state(m);

        printf(" | rw=%d", sd_bus_message_rewind(m, true));
        for (unsigned k = 0; k < 1000; k++) {
                r = sd_bus_message_skip(m, NULL);
                printf(" s%d", r);
                if (r <= 0)
                        break;
        }
        put_state(m);

        printf(" | rw=%d", sd_bus_message_rewind(m, true));
        printf(" S%d", sd_bus_message_skip(m, sd_bus_message_get_signature(m, true)));
        put_state(m);

        printf(" | rw=%d", sd_bus_message_rewind(m, true));
        for (unsigned k = 0; k < 1000; k++) {
                const char *contents = NULL;
                char t = 0;

                r = sd_bus_message_peek_type(m, &t, &contents);
                if (r <= 0) {
                        printf(" p%d", r);
                        break;
                }
                if (!bus_type_is_container(t)) {
                        r = sd_bus_message_skip(m, NULL);
                        printf(" s%d", r);
                        if (r <= 0)
                                break;
                        continue;
                }
                r = sd_bus_message_enter_container(m, 0, NULL);
                printf(" a%d", r);
                if (r <= 0)
                        break;
                r = sd_bus_message_skip(m, NULL);
                printf(" s%d:%zu", r, m->rindex);
                r = sd_bus_message_rewind(m, false);
                printf(" w%d:%zu", r, m->rindex);
                for (unsigned j = 0; j < 1000; j++) {
                        r = sd_bus_message_skip(m, NULL);
                        if (r <= 0) {
                                printf(" s%u:%d", j, r);
                                break;
                        }
                }
                r = sd_bus_message_exit_container(m);
                printf(" x%d", r);
                if (r < 0)
                        break;
        }
        put_state(m);
        putchar('\n');

        sd_bus_message_unref(m);
        free(seen);
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;
        ssize_t n;

        /* A developer build aborts where assert_return() fails; the error
         * it returns in a release build is what is compared. */
        log_set_assert_return_is_critical(false);
        log_set_max_level(LOG_CRIT);
        if (sd_bus_new(&bus) < 0)
                return 3;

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
                else if (strcmp(cmd, "parse") == 0) {
                        char *b = strtok_r(NULL, " ", &save), *c = strtok_r(NULL, " ", &save);

                        do_parse(a, b, c);
                } else {
                        fprintf(stderr, "unknown command %s\n", cmd);
                        return 2;
                }
        }
        free(line);
        return 0;
}
