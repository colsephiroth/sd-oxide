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
