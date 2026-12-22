/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* The functions of the library that take a printf() format and variable
 * arguments: three of sd-daemon and, below them, six of sd-journal.
 * They are C because the formatting is libc's vasprintf() either
 * way, and a Rust definition (possible in newer compilers than the 1.85
 * the tree names as its minimum) would be an unsafe function around the
 * same call. Those of sd-daemon format with vasprintf(), as
 * systemd v263's src/libsystemd/sd-daemon/sd-daemon.c does, and hand the
 * string to the Rust function under all of the notify calls. Compiled by
 * tools/build-libsystemd.sh into libsystemd.so.0, and by systemd's build
 * with -Dsd-oxide=true in place of the ones in sd-daemon.c and
 * journal-send.c. */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <alloca.h>
#include <errno.h>
#include <printf.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <wchar.h>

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

/* The six printf-style sending functions of sd-journal, as in
 * src/libsystemd/sd-journal/journal-send.c of systemd v263. The formatting is
 * the C library's; the fields go to sd_journal_sendv() of
 * crates/libsystemd/src/sd_journal_send.rs. As upstream, the print functions
 * take what memory they need from the stack, so that they work when there is
 * no other, and the send functions allocate. */

#define LINE_MAX_ 2048
#define LONG_LINE_MAX_ (1U * 1024U * 1024U)

int sd_journal_sendv(const struct iovec *iov, int n);

int sd_journal_print(int priority, const char *format, ...) __attribute__((format(printf, 2, 3)));
int sd_journal_printv(int priority, const char *format, va_list ap) __attribute__((format(printf, 2, 0)));
int sd_journal_send(const char *format, ...) __attribute__((format(printf, 1, 0)));
int sd_journal_print_with_location(int priority, const char *file, const char *line, const char *func, const char *format, ...) __attribute__((format(printf, 5, 6)));
int sd_journal_printv_with_location(int priority, const char *file, const char *line, const char *func, const char *format, va_list ap) __attribute__((format(printf, 5, 0)));
int sd_journal_send_with_location(const char *file, const char *line, const char *func, const char *format, ...) __attribute__((format(printf, 4, 0)));

/* IOVEC_MAKE_STRING(): NULL gives an entry that sd_journal_sendv() refuses. */
static struct iovec string_iovec(const char *s) {
        return (struct iovec) { .iov_base = (char*) s, .iov_len = s ? strlen(s) : 0 };
}

/* delete_trailing_chars(s, WHITESPACE) */
static void strip_trailing_whitespace(char *s) {
        size_t n = strlen(s);

        while (n > 0 && strchr(" \t\n\r", s[n - 1]))
                n--;
        s[n] = 0;
}

/* newa(): ends the process above ALLOCA_MAX */
#define STACK(size)                                                     \
        ({                                                              \
                size_t _size = (size);                                  \
                if (_size > 4U * 1024U * 1024U)                         \
                        abort();                                        \
                alloca(_size);                                          \
        })

/* ALLOCA_CODE_FUNC() */
#define CODE_FUNC(func)                                                 \
        ({                                                              \
                const char *_func = (func) ?: "";                       \
                size_t _n = strlen(_func) + 1;                          \
                char *_f = STACK(_n + 10);                              \
                memcpy(_f, "CODE_FUNC=", 10);                           \
                memcpy(_f + 10, _func, _n);                             \
                _f;                                                     \
        })

/* sd_journal_printv(), and with `location` sd_journal_printv_with_location(). */
__attribute__((format(printf, 6, 0)))
static int journal_printv(int priority, bool location, const char *file, const char *line, const char *func, const char *format, va_list ap) {
        char p[] = "PRIORITY=0";
        char sbuf[LINE_MAX_ + 8] = "MESSAGE=";
        char *buffer = sbuf;
        struct iovec iov[5];
        int len, n = 0;
        va_list aq;

        if (priority < 0 || priority > 7 || !format)
                return -EINVAL;

        p[9] += priority;

        /* Without room for all of it, or if a conversion fails, this leaves
         * what it wrote until then. */
        va_copy(aq, ap);
        len = vsnprintf(buffer + 8, LINE_MAX_, format, aq);
        va_end(aq);

        if (len >= (int) LONG_LINE_MAX_ - 8)
                return -ENOBUFS;

        if (len >= LINE_MAX_) {
                buffer = STACK(len + 9);
                memcpy(buffer, "MESSAGE=", 8);
                if (vsnprintf(buffer + 8, len + 1, format, ap) != len)
                        abort(); /* upstream: assert_se() */
        }

        strip_trailing_whitespace(buffer);

        /* Suppress empty lines */
        if (buffer[8] == 0)
                return 0;

        iov[n++] = string_iovec(buffer);
        iov[n++] = string_iovec(p);
        if (location) {
                const char *f = CODE_FUNC(func);

                iov[n++] = string_iovec(file);
                iov[n++] = string_iovec(line);
                iov[n++] = string_iovec(f);
        }

        return sd_journal_sendv(iov, n);
}

_public_ int sd_journal_printv(int priority, const char *format, va_list ap) {
        return journal_printv(priority, false, NULL, NULL, NULL, format, ap);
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
        return journal_printv(priority, true, file, line, func, format, ap);
}

_public_ int sd_journal_print_with_location(int priority, const char *file, const char *line, const char *func, const char *format, ...) {
        va_list ap;
        int r;

        va_start(ap, format);
        r = sd_journal_printv_with_location(priority, file, line, func, format, ap);
        va_end(ap);
        return r;
}

/* VA_FORMAT_ADVANCE() of src/basic/stdio-util.h: moves `ap` past the arguments
 * of `format`, so that the next va_arg() is the format after them. Like
 * upstream it ends the process where it cannot know how far that is. */
#define VA_FORMAT_ADVANCE_(format, ap)                                  \
        do {                                                            \
                int _types[128];                                        \
                size_t _n = parse_printf_format((format), 128, _types); \
                if (_n >= 128)                                          \
                        abort();                                        \
                for (size_t _i = 0; _i < _n; _i++) {                    \
                        if (_types[_i] & PA_FLAG_PTR) {                 \
                                (void) va_arg(ap, void*);               \
                                continue;                               \
                        }                                               \
                        switch (_types[_i]) {                           \
                        case PA_INT:                                    \
                        case PA_INT|PA_FLAG_SHORT:                      \
                        case PA_CHAR:                                   \
                                (void) va_arg(ap, int);                 \
                                break;                                  \
                        case PA_INT|PA_FLAG_LONG:                       \
                                (void) va_arg(ap, long);                \
                                break;                                  \
                        case PA_INT|PA_FLAG_LONG_LONG:                  \
                                (void) va_arg(ap, long long);           \
                                break;                                  \
                        case PA_WCHAR:                                  \
                                (void) va_arg(ap, wint_t);              \
                                break;                                  \
                        case PA_WSTRING:                                \
                        case PA_STRING:                                 \
                        case PA_POINTER:                                \
                                (void) va_arg(ap, void*);               \
                                break;                                  \
                        case PA_FLOAT:                                  \
                        case PA_DOUBLE:                                 \
                                (void) va_arg(ap, double);              \
                                break;                                  \
                        case PA_DOUBLE|PA_FLAG_LONG_DOUBLE:             \
                                (void) va_arg(ap, long double);         \
                                break;                                  \
                        default:                                        \
                                abort();                                \
                        }                                               \
                }                                                       \
        } while (false)

static void free_fields(struct iovec *iov, size_t extra, size_t n) {
        for (size_t i = extra; i < n; i++)
                free(iov[i].iov_base);
        free(iov);
}

/* fill_iovec_sprintf(): the formatted strings, after `extra` empty entries for
 * the caller to fill. Free the result with free_fields(). */
__attribute__((format(printf, 1, 0)))
static int format_fields(const char *format, va_list ap, size_t extra, struct iovec **ret_iov, size_t *ret_n) {
        size_t n = extra, room = extra;
        struct iovec *iov = NULL;

        if (extra > 0) {
                iov = calloc(extra, sizeof(struct iovec));
                if (!iov)
                        return -ENOMEM;
        }

        while (format) {
                char *s = NULL;
                va_list aq;
                int r;

                va_copy(aq, ap);
                r = vasprintf(&s, format, aq);
                va_end(aq);
                if (r < 0) {
                        free_fields(iov, extra, n);
                        return -ENOMEM;
                }

                VA_FORMAT_ADVANCE_(format, ap);
                format = va_arg(ap, char*);

                if (n == room) {
                        struct iovec *t = reallocarray(iov, room * 2 + 8, sizeof(struct iovec));
                        if (!t) {
                                free(s);
                                free_fields(iov, extra, n);
                                return -ENOMEM;
                        }
                        iov = t;
                        room = room * 2 + 8;
                }

                strip_trailing_whitespace(s);
                iov[n++] = string_iovec(s);
        }

        *ret_iov = iov;
        *ret_n = n;
        return 0;
}

/* format_fields() with PROTECT_ERRNO. A %m in a later format sees the errno
 * the caller had, unless an allocation fails. */
__attribute__((format(printf, 1, 0)))
static int fill_fields(const char *format, va_list ap, size_t extra, struct iovec **ret_iov, size_t *ret_n) {
        int e = errno, r;

        r = format_fields(format, ap, extra, ret_iov, ret_n);
        if (e >= 0)
                errno = e;
        return r;
}

_public_ int sd_journal_send(const char *format, ...) {
        struct iovec *iov;
        va_list ap;
        size_t n;
        int r;

        va_start(ap, format);
        r = fill_fields(format, ap, 0, &iov, &n);
        va_end(ap);
        if (r < 0)
                return r;

        r = sd_journal_sendv(iov, n);
        free_fields(iov, 0, n);
        return r;
}

_public_ int sd_journal_send_with_location(const char *file, const char *line, const char *func, const char *format, ...) {
        const char *f;
        struct iovec *iov;
        va_list ap;
        size_t n;
        int r;

        va_start(ap, format);
        r = fill_fields(format, ap, 3, &iov, &n);
        va_end(ap);
        if (r < 0)
                return r;

        f = CODE_FUNC(func);
        iov[0] = string_iovec(file);
        iov[1] = string_iovec(line);
        iov[2] = string_iovec(f);

        r = sd_journal_sendv(iov, n);
        free_fields(iov, 3, n);
        return r;
}
