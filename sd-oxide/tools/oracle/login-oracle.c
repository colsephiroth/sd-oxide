/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* The oracle for crates/libsystemd/src/login.rs: calls the sd-login
 * functions of systemd v263's libsystemd.so.0 that read the files logind
 * and machined keep under /run/systemd, as told on stdin, and prints what
 * they return, a line for each command.
 *
 * The library has the paths /run/systemd and /proc compiled in. This
 * program defines fopen64(), opendir(), open64(), openat64() and
 * readlinkat() itself, which the dynamic linker then uses for the library's
 * calls too, and they put the directory of the last "root" command in the
 * place of a leading /run/systemd, and its directory "proc" in the place
 * of a leading /proc. So the library reads a tree the test made, without
 * privileges, and nothing of the host's /run or /proc is read or written.
 * Any other path is refused with EXDEV, so that a call that would look
 * elsewhere shows.
 *
 * Commands, words separated by one space. STR is "-" for NULL, "=" for the
 * empty string, else the bytes in hex. OUT is a string of the letters of
 * the result pointers to pass, "-" for none; each function lists its own.
 *
 *     root STR                            library
 *     uid_get_state UID OUT(s)            uid_get_display UID OUT(s)
 *     uid_get_login_time UID OUT(t)       uid_is_on_seat UID ACTIVE SEAT
 *     uid_get_sessions UID ACTIVE OUT(l)  uid_get_seats UID ACTIVE OUT(l)
 *     session_is_active S                 session_is_remote S
 *     session_get_string FIELD S OUT(s)   FIELD: state username seat tty
 *                                         service type class desktop
 *                                         display remote_user remote_host
 *     session_get_uid S OUT(u)            session_get_start_time S OUT(t)
 *     session_get_vt S OUT(n)             session_get_leader S OUT(p)
 *     session_get_extra_device_access S OUT(l)
 *     seat_get_active SEAT OUT(s,u)       seat_get_sessions SEAT OUT(l,u,n)
 *     seat_can_tty SEAT                   seat_can_graphical SEAT
 *     seat_can_multi_session SEAT
 *     get_seats OUT(l)  get_sessions OUT(l)  get_uids OUT(u)
 *     get_machine_names OUT(l)
 *     machine_get_class M OUT(s)          machine_get_ifindices M OUT(i)
 *     pid_get_string FIELD PID OUT(s)     FIELD: session unit user_unit
 *                                         machine_name slice user_slice
 *                                         cgroup unit_cgroup
 *                                         user_unit_cgroup
 *     pid_get_owner_uid PID OUT(u)
 *
 * The answer is the return value, then for a call that did not fail each
 * result that was asked for: "s=" and a STR, "l=" and the STRs with commas
 * between ("l=-" for a NULL list, "l=" for an empty one), "u=", "t=", "n=",
 * "p=" a number, "U=" and "i=" numbers with commas. Lists whose order is
 * that of a directory are sorted. "library" answers with the path of the
 * file the sd-login functions called here are in.
 *
 * Build: tools/oracle/build-login-oracle.sh BUILD_DIR OUTPUT */

#define _GNU_SOURCE
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <unistd.h>

#include "sd-login.h"

static char root[4096];

/* The path under the test's root, or NULL with errno set: /run/systemd is
 * the root itself, /proc its directory "proc". */
static const char* redirect(const char *path, char buf[static 8192]) {
        static const char run[] = "/run/systemd", proc[] = "/proc";
        size_t n = sizeof(run) - 1, m = sizeof(proc) - 1;
        const char *sub, *rest;

        if (root[0] != 0 && strncmp(path, run, n) == 0 && (path[n] == '/' || path[n] == 0)) {
                sub = "";
                rest = path + n;
        } else if (root[0] != 0 && strncmp(path, proc, m) == 0 && (path[m] == '/' || path[m] == 0)) {
                sub = proc;
                rest = path + m;
        } else {
                errno = EXDEV;
                return NULL;
        }
        if ((size_t) snprintf(buf, 8192, "%s%s%s", root, sub, rest) >= 8192) {
                errno = ENAMETOOLONG;
                return NULL;
        }
        return buf;
}

FILE* fopen64(const char *path, const char *mode) {
        static FILE* (*real)(const char*, const char*);
        char buf[8192];

        if (!real)
                real = dlsym(RTLD_NEXT, "fopen64");
        path = redirect(path, buf);
        return path ? real(path, mode) : NULL;
}

DIR* opendir(const char *path) {
        static DIR* (*real)(const char*);
        char buf[8192];

        if (!real)
                real = dlsym(RTLD_NEXT, "opendir");
        path = redirect(path, buf);
        return path ? real(path) : NULL;
}

int open64(const char *path, int flags, ...) {
        static int (*real)(const char*, int, ...);
        char buf[8192];
        va_list ap;
        mode_t mode;

        if (!real)
                real = dlsym(RTLD_NEXT, "open64");
        va_start(ap, flags);
        mode = va_arg(ap, mode_t);
        va_end(ap);
        path = redirect(path, buf);
        return path ? real(path, flags, mode) : -1;
}

int openat64(int fd, const char *path, int flags, ...) {
        static int (*real)(int, const char*, int, ...);
        char buf[8192];
        va_list ap;
        mode_t mode;

        if (!real)
                real = dlsym(RTLD_NEXT, "openat64");
        va_start(ap, flags);
        mode = va_arg(ap, mode_t);
        va_end(ap);
        if (path[0] == '/') {
                path = redirect(path, buf);
                if (!path)
                        return -1;
        }
        return real(fd, path, flags, mode);
}

ssize_t readlinkat(int fd, const char *path, char *target, size_t size) {
        static ssize_t (*real)(int, const char*, char*, size_t);
        char buf[8192];

        if (!real)
                real = dlsym(RTLD_NEXT, "readlinkat");
        if (path[0] == '/') {
                path = redirect(path, buf);
                if (!path)
                        return -1;
        }
        return real(fd, path, target, size);
}

ssize_t readlink(const char *path, char *target, size_t size) {
        static ssize_t (*real)(const char*, char*, size_t);
        char buf[8192];

        if (!real)
                real = dlsym(RTLD_NEXT, "readlink");
        path = redirect(path, buf);
        return path ? real(path, target, size) : -1;
}

static char* unhex(const char *s) {
        size_t n;
        char *r;

        if (!s || strcmp(s, "-") == 0)
                return NULL;
        if (strcmp(s, "=") == 0)
                return strdup("");
        n = strlen(s) / 2;
        r = malloc(n + 1);
        if (!r)
                exit(2);
        for (size_t i = 0; i < n; i++) {
                unsigned v;
                sscanf(s + 2 * i, "%2x", &v);
                r[i] = (char) v;
        }
        r[n] = 0;
        return r;
}

static void print_str(const char *s) {
        if (!s)
                printf("-");
        else if (!*s)
                printf("=");
        else
                for (; *s; s++)
                        printf("%02x", (unsigned char) *s);
}

static int compare(const void *a, const void *b) {
        return strcmp(*(char* const*) a, *(char* const*) b);
}

static int compare_uid(const void *a, const void *b) {
        uid_t x = *(const uid_t*) a, y = *(const uid_t*) b;
        return x < y ? -1 : x > y;
}

/* Prints and frees a list. */
static void print_list(char **l, bool sort) {
        size_t n = 0;

        printf(" l=");
        if (!l) {
                printf("-");
                return;
        }
        while (l[n])
                n++;
        if (sort)
                qsort(l, n, sizeof(char*), compare);
        for (size_t i = 0; i < n; i++) {
                if (i > 0)
                        printf(",");
                print_str(l[i]);
                free(l[i]);
        }
        free(l);
}

static bool want(const char *out, char c) {
        return out && strchr(out, c);
}

static int get_string(const char *field, const char *s, char **ret) {
        static const struct {
                const char *name;
                int (*f)(const char*, char**);
        } table[] = {
                { "state", sd_session_get_state },
                { "username", sd_session_get_username },
                { "seat", sd_session_get_seat },
                { "tty", sd_session_get_tty },
                { "service", sd_session_get_service },
                { "type", sd_session_get_type },
                { "class", sd_session_get_class },
                { "desktop", sd_session_get_desktop },
                { "display", sd_session_get_display },
                { "remote_user", sd_session_get_remote_user },
                { "remote_host", sd_session_get_remote_host },
        };

        for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++)
                if (strcmp(field, table[i].name) == 0)
                        return table[i].f(s, ret);
        exit(2);
}

static int pid_get_string(const char *field, pid_t pid, char **ret) {
        static const struct {
                const char *name;
                int (*f)(pid_t, char**);
        } table[] = {
                { "session", sd_pid_get_session },
                { "unit", sd_pid_get_unit },
                { "user_unit", sd_pid_get_user_unit },
                { "machine_name", sd_pid_get_machine_name },
                { "slice", sd_pid_get_slice },
                { "user_slice", sd_pid_get_user_slice },
                { "cgroup", sd_pid_get_cgroup },
                { "unit_cgroup", sd_pid_get_unit_cgroup },
                { "user_unit_cgroup", sd_pid_get_user_unit_cgroup },
        };

        for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++)
                if (strcmp(field, table[i].name) == 0)
                        return table[i].f(pid, ret);
        exit(2);
}

int main(void) {
        char line[65536];

        while (fgets(line, sizeof(line), stdin)) {
                char *w[8] = {}, *p = line;
                size_t n = 0;
                int r;

                line[strcspn(line, "\n")] = 0;
                while (n < 8 && (w[n] = strsep(&p, " ")))
                        n++;
                if (n == 0)
                        return 2;
                const char *cmd = w[0];

#define UID(i) ((uid_t) strtoul(w[i], NULL, 10))
#define INT(i) ((int) strtol(w[i], NULL, 10))

                if (strcmp(cmd, "root") == 0) {
                        char *d = unhex(w[1]);
                        snprintf(root, sizeof(root), "%s", d ?: "");
                        free(d);
                        printf("0");

                } else if (strcmp(cmd, "library") == 0) {
                        Dl_info info;
                        void *f = dlsym(RTLD_DEFAULT, "sd_seat_get_sessions");
                        if (!f || dladdr(f, &info) == 0 || !info.dli_fname)
                                return 2;
                        printf("%s", info.dli_fname);

                } else if (strcmp(cmd, "pid_get_string") == 0) {
                        char *v = NULL;
                        r = pid_get_string(w[1], (pid_t) INT(2), want(w[3], 's') ? &v : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[3], 's')) {
                                printf(" s=");
                                print_str(v);
                        }
                        free(v);

                } else if (strcmp(cmd, "pid_get_owner_uid") == 0) {
                        uid_t u = 0;
                        r = sd_pid_get_owner_uid((pid_t) INT(1), want(w[2], 'u') ? &u : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'u'))
                                printf(" u=%u", (unsigned) u);

                } else if (strcmp(cmd, "uid_get_state") == 0 || strcmp(cmd, "uid_get_display") == 0) {
                        char *s = NULL;
                        r = (cmd[8] == 's' ? sd_uid_get_state : sd_uid_get_display)(UID(1), want(w[2], 's') ? &s : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 's')) {
                                printf(" s=");
                                print_str(s);
                        }
                        free(s);

                } else if (strcmp(cmd, "uid_get_login_time") == 0) {
                        uint64_t t = 0;
                        r = sd_uid_get_login_time(UID(1), want(w[2], 't') ? &t : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 't'))
                                printf(" t=%llu", (unsigned long long) t);

                } else if (strcmp(cmd, "uid_is_on_seat") == 0) {
                        char *seat = unhex(w[3]);
                        printf("%d", sd_uid_is_on_seat(UID(1), INT(2), seat));
                        free(seat);

                } else if (strcmp(cmd, "uid_get_sessions") == 0 || strcmp(cmd, "uid_get_seats") == 0) {
                        char **l = NULL;
                        r = (cmd[9] == 'e' && cmd[10] == 's' ? sd_uid_get_sessions : sd_uid_get_seats)(UID(1), INT(2), want(w[3], 'l') ? &l : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[3], 'l'))
                                print_list(l, false);

                } else if (strcmp(cmd, "session_is_active") == 0 || strcmp(cmd, "session_is_remote") == 0) {
                        char *s = unhex(w[1]);
                        printf("%d", (cmd[11] == 'a' ? sd_session_is_active : sd_session_is_remote)(s));
                        free(s);

                } else if (strcmp(cmd, "session_get_string") == 0) {
                        char *s = unhex(w[2]), *v = NULL;
                        r = get_string(w[1], s, want(w[3], 's') ? &v : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[3], 's')) {
                                printf(" s=");
                                print_str(v);
                        }
                        free(s);
                        free(v);

                } else if (strcmp(cmd, "session_get_uid") == 0) {
                        char *s = unhex(w[1]);
                        uid_t u = 0;
                        r = sd_session_get_uid(s, want(w[2], 'u') ? &u : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'u'))
                                printf(" u=%u", (unsigned) u);
                        free(s);

                } else if (strcmp(cmd, "session_get_start_time") == 0) {
                        char *s = unhex(w[1]);
                        uint64_t t = 0;
                        r = sd_session_get_start_time(s, want(w[2], 't') ? &t : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 't'))
                                printf(" t=%llu", (unsigned long long) t);
                        free(s);

                } else if (strcmp(cmd, "session_get_vt") == 0) {
                        char *s = unhex(w[1]);
                        unsigned v = 0;
                        r = sd_session_get_vt(s, want(w[2], 'n') ? &v : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'n'))
                                printf(" n=%u", v);
                        free(s);

                } else if (strcmp(cmd, "session_get_leader") == 0) {
                        char *s = unhex(w[1]);
                        pid_t pid = 0;
                        r = sd_session_get_leader(s, want(w[2], 'p') ? &pid : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'p'))
                                printf(" p=%lld", (long long) pid);
                        free(s);

                } else if (strcmp(cmd, "session_get_extra_device_access") == 0) {
                        char *s = unhex(w[1]), **l = NULL;
                        r = sd_session_get_extra_device_access(s, want(w[2], 'l') ? &l : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'l'))
                                print_list(l, false);
                        free(s);

                } else if (strcmp(cmd, "seat_get_active") == 0) {
                        char *seat = unhex(w[1]), *s = NULL;
                        uid_t u = 0;
                        r = sd_seat_get_active(seat, want(w[2], 's') ? &s : NULL, want(w[2], 'u') ? &u : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 's')) {
                                printf(" s=");
                                print_str(s);
                        }
                        if (r >= 0 && want(w[2], 'u'))
                                printf(" u=%u", (unsigned) u);
                        free(seat);
                        free(s);

                } else if (strcmp(cmd, "seat_get_sessions") == 0) {
                        char *seat = unhex(w[1]), **l = NULL;
                        uid_t *uids = NULL;
                        unsigned n_uids = 0;
                        r = sd_seat_get_sessions(seat, want(w[2], 'l') ? &l : NULL, want(w[2], 'u') ? &uids : NULL, want(w[2], 'n') ? &n_uids : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'l'))
                                print_list(l, false);
                        if (r >= 0 && want(w[2], 'u')) {
                                printf(" U=");
                                if (!uids)
                                        printf("-");
                                for (int i = 0; uids && i < r; i++)
                                        printf("%s%u", i > 0 ? "," : "", (unsigned) uids[i]);
                        }
                        if (r >= 0 && want(w[2], 'n'))
                                printf(" n=%u", n_uids);
                        free(seat);
                        free(uids);

                } else if (strcmp(cmd, "seat_can_tty") == 0 || strcmp(cmd, "seat_can_graphical") == 0 ||
                           strcmp(cmd, "seat_can_multi_session") == 0) {
                        char *seat = unhex(w[1]);
                        printf("%d", (cmd[9] == 't' ? sd_seat_can_tty : cmd[9] == 'g' ? sd_seat_can_graphical : sd_seat_can_multi_session)(seat));
                        free(seat);

                } else if (strcmp(cmd, "get_seats") == 0 || strcmp(cmd, "get_sessions") == 0 ||
                           strcmp(cmd, "get_machine_names") == 0) {
                        char **l = NULL;
                        r = (cmd[4] == 'm' ? sd_get_machine_names : cmd[6] == 'a' ? sd_get_seats : sd_get_sessions)(want(w[1], 'l') ? &l : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[1], 'l'))
                                print_list(l, true);

                } else if (strcmp(cmd, "get_uids") == 0) {
                        uid_t *uids = NULL;
                        r = sd_get_uids(want(w[1], 'u') ? &uids : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[1], 'u')) {
                                printf(" U=");
                                if (!uids)
                                        printf("-");
                                else
                                        qsort(uids, (size_t) r, sizeof(uid_t), compare_uid);
                                for (int i = 0; uids && i < r; i++)
                                        printf("%s%u", i > 0 ? "," : "", (unsigned) uids[i]);
                        }
                        free(uids);

                } else if (strcmp(cmd, "machine_get_class") == 0) {
                        char *m = unhex(w[1]), *s = NULL;
                        r = sd_machine_get_class(m, want(w[2], 's') ? &s : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 's')) {
                                printf(" s=");
                                print_str(s);
                        }
                        free(m);
                        free(s);

                } else if (strcmp(cmd, "machine_get_ifindices") == 0) {
                        char *m = unhex(w[1]);
                        int *ifs = NULL;
                        r = sd_machine_get_ifindices(m, want(w[2], 'i') ? &ifs : NULL);
                        printf("%d", r);
                        if (r >= 0 && want(w[2], 'i')) {
                                printf(" i=");
                                if (!ifs)
                                        printf("-");
                                for (int i = 0; ifs && i < r; i++)
                                        printf("%s%d", i > 0 ? "," : "", ifs[i]);
                        }
                        free(m);
                        free(ifs);

                } else
                        return 2;

                printf("\n");
                fflush(stdout);
        }

        return 0;
}
