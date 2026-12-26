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
#include "alloc-util.h"
#include "log.h"
#include "log-assert-critical.h"
#include "macro.h"
#include "string-util.h"
#include "strv.h"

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

/* Builds a message from a sequence of operations and prints the bytes.
 *
 *   build OP OP OP ...
 *
 * Each OP is one whitespace-free token, "verb:payload", the payload a
 * comma-separated list in which a string is "x" and hex digits or "-" for
 * NULL. The output is the return code of each op, then, once the message
 * is sealed, the wire bytes (header, fields padded to 8, body):
 *
 *   r0 r1 ... | x<hex>      all ops succeeded and the message is sealed
 *   r0 ... rk | E           an op failed (rk < 0) or nothing was sealed
 *
 * Ops:
 *   call:PATH,IFACE,MEMBER,DEST     sd_bus_message_new_method_call
 *   signal:PATH,IFACE,MEMBER,DEST   sd_bus_message_new_signal_to
 *   return:COOKIE                   sd_bus_message_new_method_return
 *   error:COOKIE,NAME,MSG           sd_bus_message_new_method_error
 *   A<type>:VALUE                   sd_bus_message_append_basic; VALUE is
 *                                   decimal for a number, x<hex>/- for s,o,g
 *   O<type>:CONTENTS                sd_bus_message_open_container (a,v,r,e)
 *   X                               sd_bus_message_close_container
 *   arr:<type>,x<hex>               sd_bus_message_append_array
 *   strv:x<hex>,x<hex>,...          sd_bus_message_append_strv
 *   seal:COOKIE                     sd_bus_message_seal
 */

/* The i-th comma-separated field of s, as bytes (NUL-terminated) or NULL;
 * *ret_len its length. Returns false when there is no i-th field. */
static bool nth_field(const char *s, unsigned i, char **ret, size_t *ret_len) {
        const char *p = s;

        for (unsigned k = 0; k < i; k++) {
                p = strchr(p, ',');
                if (!p)
                        return false;
                p++;
        }
        const char *end = strchr(p, ',');
        size_t fl = end ? (size_t) (end - p) : strlen(p);
        char *tmp = strndup(p, fl);
        if (!tmp)
                abort();
        *ret = arg_bytes(tmp, ret_len);
        free(tmp);
        return true;
}

static int build_new(sd_bus_message **m, const char *verb, const char *payload) {
        _cleanup_free_ char *path = NULL, *iface = NULL, *member = NULL, *dest = NULL, *name = NULL, *msg = NULL;

        if (streq(verb, "call")) {
                nth_field(payload, 0, &path, NULL);
                nth_field(payload, 1, &iface, NULL);
                nth_field(payload, 2, &member, NULL);
                nth_field(payload, 3, &dest, NULL);
                return sd_bus_message_new_method_call(bus, m, dest, path, iface, member);
        }
        if (streq(verb, "signal")) {
                nth_field(payload, 0, &path, NULL);
                nth_field(payload, 1, &iface, NULL);
                nth_field(payload, 2, &member, NULL);
                nth_field(payload, 3, &dest, NULL);
                return sd_bus_message_new_signal_to(bus, m, dest, path, iface, member);
        }
        if (streq(verb, "return") || streq(verb, "error")) {
                _cleanup_(sd_bus_message_unrefp) sd_bus_message *call = NULL;
                uint64_t cookie = strtoull(payload, NULL, 10);
                int r = sd_bus_message_new_method_call(bus, &call, NULL, "/", NULL, "x");
                if (r < 0)
                        return r;
                r = sd_bus_message_seal(call, cookie, 0);
                if (r < 0)
                        return r;
                if (streq(verb, "return"))
                        return sd_bus_message_new_method_return(call, m);

                nth_field(payload, 1, &name, NULL);
                nth_field(payload, 2, &msg, NULL);
                sd_bus_error e = SD_BUS_ERROR_NULL;
                e.name = name;
                e.message = msg;
                return sd_bus_message_new_method_error(call, m, &e);
        }
        return -EINVAL;
}

static int build_op(sd_bus_message *m, const char *verb, const char *payload) {
        char t = verb[1];

        if (verb[0] == 'A') {
                if (t == 's' || t == 'o' || t == 'g') {
                        _cleanup_free_ char *s = NULL;
                        nth_field(payload, 0, &s, NULL);
                        return sd_bus_message_append_basic(m, t, s);
                }
                uint64_t u = strtoull(payload, NULL, 10);
                switch (t) {
                case 'y': { uint8_t v = (uint8_t) u; return sd_bus_message_append_basic(m, t, &v); }
                case 'b': { int v = (int) u; return sd_bus_message_append_basic(m, t, &v); }
                case 'n': { int16_t v = (int16_t) u; return sd_bus_message_append_basic(m, t, &v); }
                case 'q': { uint16_t v = (uint16_t) u; return sd_bus_message_append_basic(m, t, &v); }
                case 'i': { int32_t v = (int32_t) u; return sd_bus_message_append_basic(m, t, &v); }
                case 'u': { uint32_t v = (uint32_t) u; return sd_bus_message_append_basic(m, t, &v); }
                case 'x': { int64_t v = (int64_t) u; return sd_bus_message_append_basic(m, t, &v); }
                case 't': { uint64_t v = u; return sd_bus_message_append_basic(m, t, &v); }
                case 'd': { double v; memcpy(&v, &u, 8); return sd_bus_message_append_basic(m, t, &v); }
                default: return -EINVAL;
                }
        }
        if (verb[0] == 'O') {
                _cleanup_free_ char *c = NULL;
                nth_field(payload, 0, &c, NULL);
                return sd_bus_message_open_container(m, t, c ?: "");
        }
        if (streq(verb, "X"))
                return sd_bus_message_close_container(m);
        if (streq(verb, "arr")) {
                _cleanup_free_ char *tc = NULL, *data = NULL;
                size_t dl = 0;
                nth_field(payload, 0, &tc, NULL);
                nth_field(payload, 1, &data, &dl);
                if (!tc)
                        return -EINVAL;
                return sd_bus_message_append_array(m, tc[0], data, dl);
        }
        if (streq(verb, "strv")) {
                _cleanup_strv_free_ char **l = NULL;
                /* An empty payload is the empty list; "x" is one empty
                 * string. */
                if (payload[0] != 0)
                        for (unsigned i = 0;; i++) {
                                _cleanup_free_ char *s = NULL;
                                if (!nth_field(payload, i, &s, NULL))
                                        break;
                                if (strv_extend(&l, s ?: "") < 0)
                                        abort();
                        }
                return sd_bus_message_append_strv(m, l);
        }
        if (streq(verb, "seal")) {
                uint64_t cookie = strtoull(payload, NULL, 10);
                return sd_bus_message_seal(m, cookie, 0);
        }
        return -EINVAL;
}

static void put_blob(sd_bus_message *m) {
        BusMessageBodyPart *part;
        size_t i, fs = m->fields_size, pad;

        putchar('x');
        /* The 16-byte header. */
        const uint8_t *h = (const uint8_t*) m->header;
        for (i = 0; i < sizeof(BusMessageHeader); i++)
                printf("%02x", h[i]);
        /* The header fields and the padding up to the body. */
        const uint8_t *f = BUS_MESSAGE_FIELDS(m);
        for (i = 0; i < fs; i++)
                printf("%02x", f[i]);
        pad = ALIGN8(fs) - fs;
        for (i = 0; i < pad; i++)
                printf("00");
        /* The body parts. */
        MESSAGE_FOREACH_PART(part, i, m) {
                if (part->is_zero || !part->data)
                        for (size_t j = 0; j < part->size; j++)
                                printf("00");
                else {
                        const uint8_t *b = part->data;
                        for (size_t j = 0; j < part->size; j++)
                                printf("%02x", b[j]);
                }
        }
}

static void do_build(char *first, char *save) {
        _cleanup_(sd_bus_message_unrefp) sd_bus_message *m = NULL;
        char *tok;
        bool sealed = false, failed = false;
        unsigned op = 0;

        for (tok = first; tok; tok = strtok_r(NULL, " ", &save), op++) {
                char *colon = strchr(tok, ':');
                char verb[16] = {};
                const char *payload = "";

                if (colon) {
                        size_t vl = (size_t) (colon - tok);
                        if (vl >= sizeof(verb))
                                vl = sizeof(verb) - 1;
                        memcpy(verb, tok, vl);
                        payload = colon + 1;
                } else
                        strncpy(verb, tok, sizeof(verb) - 1);

                int r;
                if (!m)
                        r = build_new(&m, verb, payload);
                else
                        r = build_op(m, verb, payload);

                if (op > 0)
                        putchar(' ');
                printf("%d", r);
                if (r < 0) {
                        failed = true;
                        break;
                }
                if (streq(verb, "seal"))
                        sealed = true;
        }

        printf(" | ");
        if (sealed && !failed && m)
                put_blob(m);
        else
                putchar('E');
        putchar('\n');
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
        /* Fake a running connection so messages can be built offline, as
         * test-bus-marshal.c does. Neither touches the bytes on the wire. */
        bus->state = BUS_RUNNING;
        bus->can_fds = true;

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
                } else if (strcmp(cmd, "build") == 0) {
                        /* `a` is the first op token; `save` holds the rest. */
                        do_build(a, save);
                } else {
                        fprintf(stderr, "unknown command %s\n", cmd);
                        return 2;
                }
        }
        free(line);
        return 0;
}
