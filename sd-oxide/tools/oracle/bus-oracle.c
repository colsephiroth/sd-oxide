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
 *   read BLOB N C TYPES NC c... NV v...
 *                  a message of these bytes (as parse), rewound, then read
 *                  by the type string TYPES through sd_bus_message_read():
 *                  NC array counts c (decimal), each the number of elements
 *                  to read from an array, and NV variant signatures v (hex),
 *                  taken in the order the reader meets arrays and variants.
 *                  The va_list is built with libffi. Prints the return
 *                  code, the values read when it is 1, and the read
 *                  position, open containers and sd_bus_message_at_end().
 *   readarray BLOB N C T
 *                  the message read by sd_bus_message_read_array() of the
 *                  trivial type T (one byte): the code, the bytes and size,
 *                  and the state.
 *   readstrv BLOB N C
 *                  the message read by sd_bus_message_read_strv(): the code,
 *                  the strings, and the state.
 *   verify BLOB N C T CONTENTS
 *                  sd_bus_message_verify_type() of type T (one byte, or "-")
 *                  and CONTENTS (hex, or "-") at the read position.
 *   arg BLOB N C I K
 *                  bus_message_get_arg() (K=s) or bus_message_get_arg_strv()
 *                  (K=v) of the Ith argument: the code and the string(s).
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <ffi.h>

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

/* A message parsed from the command's first three arguments, with file
 * descriptors opened for it. Returns the message or NULL (and prints the
 * error), and the descriptors seen, which the caller frees. */
static sd_bus_message* read_message(const char *a, const char *b, const char *c, int **ret_seen, size_t *ret_n_fds) {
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
                *ret_seen = NULL;
                *ret_n_fds = 0;
                return NULL;
        }
        *ret_seen = seen;
        *ret_n_fds = n_fds;
        return m;
}

static void put_basic(char t, const void *slot, const int *seen, size_t n_fds) {
        union {
                uint8_t u8;
                uint16_t u16;
                uint32_t u32;
                uint64_t u64;
                int i;
                const char *s;
        } v;

        memcpy(&v, slot, sizeof(v));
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
                for (j = 0; j < n_fds; j++)
                        if (seen[j] == v.i)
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
                put_hex(v.s, v.s ? strlen(v.s) : 0);
        }
}

#define ARG_CAP 8192

typedef union {
        void *p;
        unsigned u;
} ArgVal;

typedef union {
        uint8_t u8;
        uint16_t u16;
        uint32_t u32;
        uint64_t u64;
        int i;
        const char *s;
} OutSlot;

typedef struct {
        ffi_type **atypes;
        ArgVal *argval;
        int nargs;
        OutSlot *outslot;
        char *out_types;
        int out_n;
        const unsigned *counts;
        size_t ncounts, ci;
        char **variants; /* NUL-terminated signatures */
        size_t nvariants, vi;
        int error;
} SimCtx;

/* Walks one struct-contents signature exactly as sd_bus_message_readv()
 * consumes its va_list, recording each argument's ffi type and value: a
 * void* to an output slot for each basic value, an unsigned count for each
 * array (before its elements), a char* for each variant (before its
 * contents). */
static void sim(SimCtx *s, const char *sig, size_t n) {
        size_t pos = 0;

        while (pos < n && !s->error) {
                char t = sig[pos];
                size_t k = 1;

                if (strchr("ybnqiuxtdsogh", t)) {
                        if (s->nargs >= ARG_CAP || s->out_n >= ARG_CAP) {
                                s->error = 1;
                                return;
                        }
                        int slot = s->out_n++;
                        s->out_types[slot] = t;
                        s->argval[s->nargs].p = &s->outslot[slot];
                        s->atypes[s->nargs] = &ffi_type_pointer;
                        s->nargs++;
                        k = 1;
                } else if (t == 'a') {
                        size_t el;
                        if (signature_element_length(sig + pos + 1, &el) < 0) {
                                s->error = 2;
                                return;
                        }
                        if (s->ci >= s->ncounts || s->nargs >= ARG_CAP) {
                                s->error = 3;
                                return;
                        }
                        unsigned cnt = s->counts[s->ci++];
                        s->argval[s->nargs].u = cnt;
                        s->atypes[s->nargs] = &ffi_type_uint;
                        s->nargs++;
                        for (unsigned e = 0; e < cnt && !s->error; e++)
                                sim(s, sig + pos + 1, el);
                        k = 1 + el;
                } else if (t == 'v') {
                        if (s->vi >= s->nvariants || s->nargs >= ARG_CAP) {
                                s->error = 4;
                                return;
                        }
                        char *vs = s->variants[s->vi++];
                        s->argval[s->nargs].p = vs;
                        s->atypes[s->nargs] = &ffi_type_pointer;
                        s->nargs++;
                        sim(s, vs, strlen(vs));
                        k = 1;
                } else if (t == '(' || t == '{') {
                        if (signature_element_length(sig + pos, &k) < 0 || k < 2) {
                                s->error = 5;
                                return;
                        }
                        sim(s, sig + pos + 1, k - 2);
                } else {
                        s->error = 6;
                        return;
                }
                pos += k;
        }
}

static void do_read(char **save) {
        char *a = strtok_r(NULL, " ", save);
        char *b = strtok_r(NULL, " ", save);
        char *c = strtok_r(NULL, " ", save);
        char *types_a = strtok_r(NULL, " ", save);
        char *nc_a = strtok_r(NULL, " ", save);
        size_t types_len = 0;
        char *types = arg_bytes(types_a, &types_len);
        size_t ncounts = nc_a ? (size_t) atoi(nc_a) : 0;
        unsigned *counts = calloc(ncounts ? ncounts : 1, sizeof(unsigned));
        if (!counts)
                abort();
        for (size_t i = 0; i < ncounts; i++) {
                char *t = strtok_r(NULL, " ", save);
                counts[i] = t ? (unsigned) strtoul(t, NULL, 10) : 0;
        }
        char *nv_a = strtok_r(NULL, " ", save);
        size_t nvariants = nv_a ? (size_t) atoi(nv_a) : 0;
        char **variants = calloc(nvariants ? nvariants : 1, sizeof(char*));
        if (!variants)
                abort();
        for (size_t i = 0; i < nvariants; i++) {
                char *t = strtok_r(NULL, " ", save);
                variants[i] = arg_bytes(t, NULL);
                if (!variants[i])
                        variants[i] = calloc(1, 1);
        }

        int *seen = NULL;
        size_t n_fds = 0;
        sd_bus_message *m = read_message(a, b, c, &seen, &n_fds);
        if (!m)
                goto cleanup;

        (void) sd_bus_message_rewind(m, true);

        ffi_type **atypes = calloc(ARG_CAP, sizeof(ffi_type*));
        ArgVal *argval = calloc(ARG_CAP, sizeof(ArgVal));
        OutSlot *outslot = calloc(ARG_CAP, sizeof(OutSlot));
        char *out_types = calloc(ARG_CAP, 1);
        if (!atypes || !argval || !outslot || !out_types)
                abort();

        /* The two fixed arguments: the message and the type string. */
        sd_bus_message *marg = m;
        const char *targ = types ?: "";
        argval[0].p = marg;
        atypes[0] = &ffi_type_pointer;
        argval[1].p = (void*) targ;
        atypes[1] = &ffi_type_pointer;

        SimCtx s = {
                .atypes = atypes, .argval = argval, .nargs = 2,
                .outslot = outslot, .out_types = out_types, .out_n = 0,
                .counts = counts, .ncounts = ncounts, .ci = 0,
                .variants = variants, .nvariants = nvariants, .vi = 0,
                .error = 0,
        };
        sim(&s, targ, types_len);

        int rc;
        if (s.error) {
                /* The plan did not match the type string; say so loudly so
                 * a difference cannot hide. */
                printf("read sim-error=%d\n", s.error);
                sd_bus_message_unref(m);
                free(atypes); free(argval); free(outslot); free(out_types);
                goto cleanup;
        }

        void **avalues = calloc(s.nargs, sizeof(void*));
        if (!avalues)
                abort();
        for (int i = 0; i < s.nargs; i++)
                avalues[i] = &argval[i];

        ffi_cif cif;
        if (ffi_prep_cif_var(&cif, FFI_DEFAULT_ABI, 2, s.nargs, &ffi_type_sint, atypes) != FFI_OK) {
                printf("read ffi-error\n");
                free(avalues);
                sd_bus_message_unref(m);
                free(atypes); free(argval); free(outslot); free(out_types);
                goto cleanup;
        }
        ffi_call(&cif, FFI_FN(sd_bus_message_read), &rc, avalues);

        printf("read r=%d", rc);
        if (rc == 1)
                for (int i = 0; i < s.out_n; i++)
                        put_basic(out_types[i], &outslot[i], seen, n_fds);
        put_state(m);
        putchar('\n');

        free(avalues);
        sd_bus_message_unref(m);
        free(atypes); free(argval); free(outslot); free(out_types);

cleanup:
        free(seen);
        free(types);
        free(counts);
        for (size_t i = 0; i < nvariants; i++)
                free(variants[i]);
        free(variants);
}

static void do_readarray(char **save) {
        char *a = strtok_r(NULL, " ", save);
        char *b = strtok_r(NULL, " ", save);
        char *c = strtok_r(NULL, " ", save);
        char *t_a = strtok_r(NULL, " ", save);
        char type = t_a ? t_a[0] : 0;
        int *seen = NULL;
        size_t n_fds = 0;
        sd_bus_message *m = read_message(a, b, c, &seen, &n_fds);
        if (!m)
                return;
        (void) sd_bus_message_rewind(m, true);
        const void *ptr = NULL;
        size_t sz = 0;
        int r = sd_bus_message_read_array(m, type, &ptr, &sz);
        printf("readarray r=%d", r);
        if (r == 1) {
                printf(" sz=%zu ", sz);
                put_hex(sz ? ptr : NULL, sz);
        }
        put_state(m);
        putchar('\n');
        sd_bus_message_unref(m);
        free(seen);
}

static void do_readstrv(char **save) {
        char *a = strtok_r(NULL, " ", save);
        char *b = strtok_r(NULL, " ", save);
        char *c = strtok_r(NULL, " ", save);
        int *seen = NULL;
        size_t n_fds = 0;
        sd_bus_message *m = read_message(a, b, c, &seen, &n_fds);
        if (!m)
                return;
        (void) sd_bus_message_rewind(m, true);
        char **strv = NULL;
        int r = sd_bus_message_read_strv(m, &strv);
        printf("readstrv r=%d", r);
        if (r == 1 && strv)
                for (char **p = strv; *p; p++) {
                        putchar(' ');
                        put_hex(*p, strlen(*p));
                }
        put_state(m);
        putchar('\n');
        if (strv)
                for (char **p = strv; *p; p++)
                        free(*p);
        free(strv);
        sd_bus_message_unref(m);
        free(seen);
}

static void do_verify(char **save) {
        char *a = strtok_r(NULL, " ", save);
        char *b = strtok_r(NULL, " ", save);
        char *c = strtok_r(NULL, " ", save);
        char *t_a = strtok_r(NULL, " ", save);
        char *co_a = strtok_r(NULL, " ", save);
        char type = (t_a && strcmp(t_a, "-") != 0) ? t_a[0] : 0;
        char *contents = (co_a && strcmp(co_a, "-") != 0) ? arg_bytes(co_a, NULL) : NULL;
        int *seen = NULL;
        size_t n_fds = 0;
        sd_bus_message *m = read_message(a, b, c, &seen, &n_fds);
        if (!m) {
                free(contents);
                return;
        }
        (void) sd_bus_message_rewind(m, true);
        int r = sd_bus_message_verify_type(m, type, contents);
        printf("verify r=%d\n", r);
        sd_bus_message_unref(m);
        free(seen);
        free(contents);
}

static void do_arg(char **save) {
        char *a = strtok_r(NULL, " ", save);
        char *b = strtok_r(NULL, " ", save);
        char *c = strtok_r(NULL, " ", save);
        char *i_a = strtok_r(NULL, " ", save);
        char *k_a = strtok_r(NULL, " ", save);
        unsigned i = i_a ? (unsigned) strtoul(i_a, NULL, 10) : 0;
        char kind = k_a ? k_a[0] : 's';
        int *seen = NULL;
        size_t n_fds = 0;
        sd_bus_message *m = read_message(a, b, c, &seen, &n_fds);
        if (!m)
                return;
        if (kind == 'v') {
                char **strv = NULL;
                int r = bus_message_get_arg_strv(m, i, &strv);
                printf("arg r=%d", r);
                if (r >= 0 && strv)
                        for (char **p = strv; *p; p++) {
                                putchar(' ');
                                put_hex(*p, strlen(*p));
                        }
                putchar('\n');
                if (strv)
                        for (char **p = strv; *p; p++)
                                free(*p);
                free(strv);
        } else {
                const char *str = NULL;
                int r = bus_message_get_arg(m, i, &str);
                printf("arg r=%d", r);
                if (r >= 0) {
                        putchar(' ');
                        put_hex(str, str ? strlen(str) : 0);
                }
                putchar('\n');
        }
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
                /* The reading commands take their arguments from save
                 * themselves. */
                if (strcmp(cmd, "read") == 0) {
                        do_read(&save);
                        continue;
                } else if (strcmp(cmd, "readarray") == 0) {
                        do_readarray(&save);
                        continue;
                } else if (strcmp(cmd, "readstrv") == 0) {
                        do_readstrv(&save);
                        continue;
                } else if (strcmp(cmd, "verify") == 0) {
                        do_verify(&save);
                        continue;
                } else if (strcmp(cmd, "arg") == 0) {
                        do_arg(&save);
                        continue;
                }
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
