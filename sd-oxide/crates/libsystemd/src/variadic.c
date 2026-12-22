/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* The three functions of sd-daemon that take a printf() format and variable
 * arguments. They are C because the formatting is libc's vasprintf() either
 * way, and a Rust definition (possible in newer compilers than the 1.85
 * the tree names as its minimum) would be an unsafe function around the
 * same call. Each formats with vasprintf(), as
 * systemd v263's src/libsystemd/sd-daemon/sd-daemon.c does, and hands the
 * string to the Rust function under all of the notify calls. Compiled by
 * tools/build-libsystemd.sh into libsystemd.so.0, and by systemd's build
 * with -Dsd-oxide=true in place of the three in sd-daemon.c. */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/types.h>

/* crates/libsystemd/src/sd_daemon.rs. A NULL state is -EINVAL there, as in
 * upstream's pid_notify_with_fds_internal(); it drops $NOTIFY_SOCKET if
 * asked to. */
int sd_oxide_pid_notify(pid_t pid, int unset_environment, const char *state, const int *fds, size_t n_fds);

#define _public_ __attribute__((visibility("default")))

/* The prototypes of sd-daemon.h, which this file does not need otherwise. */
int sd_notifyf(int unset_environment, const char *format, ...) __attribute__((format(printf, 2, 3)));
int sd_pid_notifyf(pid_t pid, int unset_environment, const char *format, ...) __attribute__((format(printf, 3, 4)));
int sd_pid_notifyf_with_fds(pid_t pid, int unset_environment, const int *fds, size_t n_fds, const char *format, ...) __attribute__((format(printf, 5, 6)));

static int notifyv(pid_t pid, int unset_environment, const int *fds, size_t n_fds, const char *format, va_list ap) {
        char *p = NULL;
        int r;

        if (format && vasprintf(&p, format, ap) < 0) {
                if (unset_environment && unsetenv("NOTIFY_SOCKET") != 0)
                        abort();
                return -ENOMEM;
        }

        r = sd_oxide_pid_notify(pid, unset_environment, p, fds, n_fds);
        free(p);
        return r;
}

_public_ int sd_pid_notifyf(pid_t pid, int unset_environment, const char *format, ...) {
        va_list ap;
        int r;

        va_start(ap, format);
        r = notifyv(pid, unset_environment, NULL, 0, format, ap);
        va_end(ap);
        return r;
}

_public_ int sd_notifyf(int unset_environment, const char *format, ...) {
        va_list ap;
        int r;

        va_start(ap, format);
        r = notifyv(0, unset_environment, NULL, 0, format, ap);
        va_end(ap);
        return r;
}

_public_ int sd_pid_notifyf_with_fds(pid_t pid, int unset_environment, const int *fds, size_t n_fds, const char *format, ...) {
        va_list ap;
        int r;

        va_start(ap, format);
        r = notifyv(pid, unset_environment, fds, n_fds, format, ap);
        va_end(ap);
        return r;
}

/* The six variadic sending functions of sd-journal. As with the three above,
 * the formatting is the C library's vsnprintf()/vasprintf() and the wire
 * format is in Rust: crates/libsystemd/src/sd_journal_send.rs, through
 * sd_journal_sendv(). Mirrors src/libsystemd/sd-journal/journal-send.c of
 * systemd v263. Used in place of those with -Dsd-oxide=true. */

#include <string.h>
#include <sys/uio.h>
#include <printf.h>
#include <wchar.h>

#define LINE_MAX_ 2048
#define LONG_LINE_MAX_ (1U * 1024U * 1024U)

int sd_journal_sendv(const struct iovec *iov, int n);

int sd_journal_print(int priority, const char *format, ...) __attribute__((format(printf, 2, 3)));
int sd_journal_printv(int priority, const char *format, va_list ap);
int sd_journal_send(const char *format, ...) __attribute__((format(printf, 1, 2)));
int sd_journal_print_with_location(int priority, const char *file, const char *line, const char *func, const char *format, ...) __attribute__((format(printf, 5, 6)));
int sd_journal_printv_with_location(int priority, const char *file, const char *line, const char *func, const char *format, va_list ap);
int sd_journal_send_with_location(const char *file, const char *line, const char *func, const char *format, ...) __attribute__((format(printf, 4, 5)));

/* delete_trailing_chars(s, WHITESPACE): strip trailing " \t\n\r" in place. */
static void strip_trailing_ws(char *s) {
        char *c = s;
        for (char *p = s; *p; p++)
                if (!strchr(" \t\n\r", *p))
                        c = p + 1;
        *c = 0;
}

/* CODE_FUNC= + func, as ALLOCA_CODE_FUNC() builds it. Caller frees. */
static char *code_func(const char *func) {
        size_t fl = strlen(func) + 1;
        char *f = malloc(fl + 10);
        if (!f)
                return NULL;
        memcpy(f, "CODE_FUNC=", 10);
        memcpy(f + 10, func, fl);
        return f;
}

static int printv_loc(int priority, const char *file, const char *line, const char *func, const char *format, va_list ap) {
        char p[2 + 10 + 1];
        char sbuf[LINE_MAX_ + 8] = "MESSAGE=";
        char *buffer = sbuf, *heap = NULL, *f = NULL;
        struct iovec iov[5];
        int len, n, r;
        va_list aq;

        if (priority < 0 || priority > 7 || !format)
                return -EINVAL;

        snprintf(p, sizeof(p), "PRIORITY=%i", priority & 7);

        va_copy(aq, ap);
        len = vsnprintf(buffer + 8, LINE_MAX_, format, aq);
        va_end(aq);
        if (len < 0)
                return -EINVAL;
        if (len >= (int) LONG_LINE_MAX_ - 8)
                return -ENOBUFS;
        if (len >= LINE_MAX_) {
                heap = malloc(len + 9);
                if (!heap)
                        return -ENOMEM;
                buffer = heap;
                memcpy(buffer, "MESSAGE=", 8);
                vsnprintf(buffer + 8, len + 1, format, ap);
        }

        strip_trailing_ws(buffer);
        if (buffer[8] == 0) {
                free(heap);
                return 0;
        }

        iov[0] = (struct iovec){ buffer, strlen(buffer) };
        iov[1] = (struct iovec){ p, strlen(p) };
        n = 2;
        if (func) {
                f = code_func(func);
                if (!f) {
                        free(heap);
                        return -ENOMEM;
                }
                iov[2] = (struct iovec){ (char *) file, strlen(file) };
                iov[3] = (struct iovec){ (char *) line, strlen(line) };
                iov[4] = (struct iovec){ f, strlen(f) };
                n = 5;
        }

        r = sd_journal_sendv(iov, n);
        free(f);
        free(heap);
        return r;
}

_public_ int sd_journal_printv(int priority, const char *format, va_list ap) {
        return printv_loc(priority, NULL, NULL, NULL, format, ap);
}

_public_ int sd_journal_print(int priority, const char *format, ...) {
        va_list ap;
        int r;
        va_start(ap, format);
        r = sd_journal_printv(priority, format, ap);
        va_end(ap);
        return r;
}

_public_ int sd_journal_printv_with_location(int priority, const char *file, const char *line, const char *func, const char *format, va_list ap) {
        if (!func)
                return -EINVAL;
        return printv_loc(priority, file, line, func, format, ap);
}

_public_ int sd_journal_print_with_location(int priority, const char *file, const char *line, const char *func, const char *format, ...) {
        va_list ap;
        int r;
        va_start(ap, format);
        r = sd_journal_printv_with_location(priority, file, line, func, format, ap);
        va_end(ap);
        return r;
}

/* VA_FORMAT_ADVANCE() of src/basic/stdio-util.h: step ap past the arguments
 * that `format` consumes, so the next va_arg() reads the next format. */
#define VA_FMT_ADVANCE(format, ap)                                      \
        do {                                                            \
                int _argtypes[128];                                     \
                size_t _i, _k;                                          \
                _k = parse_printf_format((format), 128, _argtypes);     \
                if (_k > 128)                                           \
                        _k = 128;                                       \
                for (_i = 0; _i < _k; _i++) {                           \
                        if (_argtypes[_i] & PA_FLAG_PTR) {              \
                                (void) va_arg(ap, void *);              \
                                continue;                               \
                        }                                               \
                        switch (_argtypes[_i]) {                        \
                        case PA_INT:                                    \
                        case PA_INT | PA_FLAG_SHORT:                    \
                        case PA_CHAR:                                   \
                                (void) va_arg(ap, int);                 \
                                break;                                  \
                        case PA_INT | PA_FLAG_LONG:                     \
                                (void) va_arg(ap, long int);            \
                                break;                                  \
                        case PA_INT | PA_FLAG_LONG_LONG:                \
                                (void) va_arg(ap, long long int);       \
                                break;                                  \
                        case PA_WCHAR:                                  \
                                (void) va_arg(ap, wint_t);              \
                                break;                                  \
                        case PA_WSTRING:                                \
                        case PA_STRING:                                 \
                        case PA_POINTER:                                \
                                (void) va_arg(ap, void *);              \
                                break;                                  \
                        case PA_FLOAT:                                  \
                        case PA_DOUBLE:                                 \
                                (void) va_arg(ap, double);              \
                                break;                                  \
                        case PA_DOUBLE | PA_FLAG_LONG_DOUBLE:           \
                                (void) va_arg(ap, long double);         \
                                break;                                  \
                        default:                                        \
                                break;                                  \
                        }                                               \
                }                                                       \
        } while (0)

/* fill_iovec_sprintf(): vasprintf() each format, strip trailing whitespace,
 * collect into iov[extra..]. extra leading slots are zeroed for the caller. */
static int send_fields(const char *format, va_list ap, size_t extra, struct iovec **ret_iov, size_t *ret_n) {
        struct iovec *iov = NULL;
        size_t n = 0, allocated = 0;

        if (extra > 0) {
                iov = calloc(extra, sizeof(struct iovec));
                if (!iov)
                        return -ENOMEM;
                n = extra;
                allocated = extra;
        }

        while (format) {
                char *buffer = NULL;
                va_list aq;
                va_copy(aq, ap);
                if (vasprintf(&buffer, format, aq) < 0) {
                        va_end(aq);
                        for (size_t i = extra; i < n; i++)
                                free(iov[i].iov_base);
                        free(iov);
                        return -ENOMEM;
                }
                va_end(aq);
                VA_FMT_ADVANCE(format, ap);
                format = va_arg(ap, char *);
                strip_trailing_ws(buffer);
                if (n >= allocated) {
                        size_t m = allocated == 0 ? 4 : allocated * 2;
                        struct iovec *t = realloc(iov, m * sizeof(struct iovec));
                        if (!t) {
                                free(buffer);
                                for (size_t i = extra; i < n; i++)
                                        free(iov[i].iov_base);
                                free(iov);
                                return -ENOMEM;
                        }
                        iov = t;
                        allocated = m;
                }
                iov[n++] = (struct iovec){ buffer, strlen(buffer) };
        }

        *ret_iov = iov;
        *ret_n = n;
        return 0;
}

static void send_fields_free(struct iovec *iov, size_t n, size_t extra) {
        for (size_t i = extra; i < n; i++)
                free(iov[i].iov_base);
        free(iov);
}

_public_ int sd_journal_send(const char *format, ...) {
        struct iovec *iov = NULL;
        size_t n = 0;
        va_list ap;
        int r;
        va_start(ap, format);
        r = send_fields(format, ap, 0, &iov, &n);
        va_end(ap);
        if (r < 0)
                return r;
        r = sd_journal_sendv(iov, (int) n);
        send_fields_free(iov, n, 0);
        return r;
}

_public_ int sd_journal_send_with_location(const char *file, const char *line, const char *func, const char *format, ...) {
        struct iovec *iov = NULL;
        size_t n = 0;
        va_list ap;
        char *f;
        int r;

        if (!func)
                return -EINVAL;

        va_start(ap, format);
        r = send_fields(format, ap, 3, &iov, &n);
        va_end(ap);
        if (r < 0)
                return r;

        f = code_func(func);
        if (!f) {
                send_fields_free(iov, n, 3);
                return -ENOMEM;
        }
        iov[0] = (struct iovec){ (char *) file, strlen(file) };
        iov[1] = (struct iovec){ (char *) line, strlen(line) };
        iov[2] = (struct iovec){ f, strlen(f) };

        r = sd_journal_sendv(iov, (int) n);
        free(f);
        send_fields_free(iov, n, 3);
        return r;
}
