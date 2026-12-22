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
 *     kernel PEERPIDFD INFO AGAIN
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
 *     pidfd_get_string FIELD KIND N OUT(s)   pidfd_get_owner_uid KIND N OUT(u)
 *     peer_get_string FIELD KIND N OUT(s)    peer_get_owner_uid KIND N OUT(u)
 *
 *     monitor CATEGORY DIR                CATEGORY "-" for NULL; DIR a
 *                                         directory of the root to make
 *                                         an event in, "-" for none
 *     monitor_null
 *
 * "monitor" prints what sd_login_monitor_new() returns and then, if that
 * is no error: "fd=" and whether the descriptor is open, close-on-exec,
 * non-blocking and an inotify one (4 digits); "events=" and "timeout="
 * (the return value and the timeout); "quiet=" whether poll() finds
 * nothing to read; after a file was moved into DIR, "woken=" whether
 * poll() finds something, "flush=" the return value and "flushed="
 * whether nothing is left; the same after the file was deleted
 * ("deleted=") and after a hundred more files came and went ("many=");
 * "unref=" whether NULL came back and the descriptor is closed.
 * "monitor_null" prints what each function returns for a NULL monitor or
 * result pointer, and for a monitor that is no descriptor.
 *
 * The four before these make the descriptor themselves. For a pidfd, KIND
 * is "child" (a child that waits), "self", "zombie" (a child that has
 * exited), "dead" (one that was reaped as well), "pipe" and "sock" (no pidfd),
 * "closed" (no descriptor) or a negative number. For a socket it is
 * "child" (the connection a child made to this process, the child
 * waiting), "zombie" and "dead" (the same after the child's exit), "pair"
 * and "dgram" (a socketpair, whose peer is this process), "unconnected",
 * "inet", "pipe", "closed" or a negative number. While the function runs,
 * /proc/PID of the process the descriptor names is the directory N of
 * the root's "proc", since the tree cannot know the PID.
 *
 * "kernel" is what the kernel says from then on in place of what it would:
 * PEERPIDFD and INFO are the errno values with which
 * getsockopt(SO_PEERPIDFD) and ioctl(PIDFD_GET_INFO) fail, as they do on
 * kernels without them, or "-" to ask the kernel. AGAIN is what a function
 * finds when it asks for the second time which process its descriptor
 * names, after it has read the files: "other" for another process, "gone"
 * for one that was reaped, "foreign" for one of another pid namespace,
 * "-" for what the kernel says.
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
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <poll.h>
#include <signal.h>
#include <sys/inotify.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

#include "sd-login.h"

static char root[4096];

/* /proc/alias_pid is shown as /proc/alias_name of the root. */
static pid_t alias_pid;
static const char *alias_name;

/* The last "kernel" command: errno values or 0, and AGAIN or "". */
static int no_peerpidfd, no_info;
static char again[16];
/* The how manieth answer to which process the descriptor names is replaced by AGAIN, and how many there
 * were in this call. A function asks before it reads the files and after, but for a peer that is known by
 * SO_PEERCRED only after. */
static int ask_changed, asks;

static bool changes(void) {
        return again[0] && ++asks == ask_changed;
}

static void new_call(bool peer) {
        asks = 0;
        ask_changed = peer && no_peerpidfd ? 1 : 2;
}

/* A file like the fdinfo of a pidfd whose process has changed, open under the path in buf. */
static const char* changed_fdinfo(char buf[static 8192]) {
        static int fd = -1;

        if (fd >= 0)
                close(fd);
        fd = memfd_create("fdinfo", MFD_CLOEXEC);
        if (fd < 0 ||
            dprintf(fd, "pos:\t0\nflags:\t02000002\nPid:\t%d\n",
                    again[0] == 'o' ? INT32_MAX : again[0] == 'g' ? -1 : 0) < 0)
                exit(3);
        snprintf(buf, 8192, "/proc/self/fd/%d", fd);
        return buf;
}

int getsockopt(int fd, int level, int name, void *value, socklen_t *size) {
        static int (*real)(int, int, int, void*, socklen_t*);

        if (!real)
                real = dlsym(RTLD_NEXT, "getsockopt");
        if (level == SOL_SOCKET && name == 77 /* SO_PEERPIDFD */ && no_peerpidfd) {
                errno = no_peerpidfd;
                return -1;
        }
        int r = real(fd, level, name, value, size);
        /* A kernel that has none itself: the pid is asked for once, too. */
        if (r < 0 && level == SOL_SOCKET && name == 77 && errno == ENOPROTOOPT && ask_changed == 2)
                ask_changed = 1;
        return r;
}

int ioctl(int fd, unsigned long request, ...) {
        static int (*real)(int, unsigned long, ...);
        va_list ap;
        void *arg;
        int r;

        if (!real)
                real = dlsym(RTLD_NEXT, "ioctl");
        va_start(ap, request);
        arg = va_arg(ap, void*);
        va_end(ap);
        if (request != 0xc058ff0bUL /* PIDFD_GET_INFO */)
                return real(fd, request, arg);
        if (no_info) {
                errno = no_info;
                return -1;
        }
        r = real(fd, request, arg);
        if (r >= 0 && changes()) {
                if (again[0] != 'o') {
                        errno = ESRCH;
                        return -1;
                }
                /* struct pidfd_info has the pid after two 64-bit fields. */
                ((uint32_t*) arg)[4] = INT32_MAX;
        }
        return r;
}

/* The path under the test's root, or NULL with errno set: /run/systemd is
 * the root itself, /proc its directory "proc". */
static const char* redirect(const char *path, char buf[static 8192]) {
        static const char run[] = "/run/systemd", proc[] = "/proc";
        size_t n = sizeof(run) - 1, m = sizeof(proc) - 1;
        const char *sub, *rest;

        if (root[0] != 0 && strncmp(path, run, n) == 0 && (path[n] == '/' || path[n] == 0)) {
                sub = "";
                rest = path + n;
        } else if (strncmp(path, "/proc/self/fdinfo/", 18) == 0) {
                /* What the kernel says about a descriptor of this process is no part of a tree. */
                return changes() ? changed_fdinfo(buf) : path;
        } else if (root[0] != 0 && strncmp(path, proc, m) == 0 && (path[m] == '/' || path[m] == 0)) {
                char own[32];
                int k = snprintf(own, sizeof(own), "/%d", (int) alias_pid);

                sub = proc;
                rest = path + m;
                if (alias_pid > 0 && strncmp(rest, own, k) == 0 && (rest[k] == '/' || rest[k] == 0)) {
                        if ((size_t) snprintf(buf, 8192, "%s%s/%s%s", root, sub, alias_name, rest + k) >= 8192) {
                                errno = ENAMETOOLONG;
                                return NULL;
                        }
                        return buf;
                }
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

int inotify_add_watch(int fd, const char *path, uint32_t mask) {
        static int (*real)(int, const char*, uint32_t);
        char buf[8192];

        if (!real)
                real = dlsym(RTLD_NEXT, "inotify_add_watch");
        path = redirect(path, buf);
        return path ? real(fd, path, mask) : -1;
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

static int fd_get_string(bool peer, const char *field, int fd, char **ret) {
        static const struct {
                const char *name;
                int (*pidfd)(int, char**);
                int (*peer)(int, char**);
        } table[] = {
                { "session", sd_pidfd_get_session, sd_peer_get_session },
                { "unit", sd_pidfd_get_unit, sd_peer_get_unit },
                { "user_unit", sd_pidfd_get_user_unit, sd_peer_get_user_unit },
                { "machine_name", sd_pidfd_get_machine_name, sd_peer_get_machine_name },
                { "slice", sd_pidfd_get_slice, sd_peer_get_slice },
                { "user_slice", sd_pidfd_get_user_slice, sd_peer_get_user_slice },
                { "cgroup", sd_pidfd_get_cgroup, sd_peer_get_cgroup },
                { "unit_cgroup", sd_pidfd_get_unit_cgroup, sd_peer_get_unit_cgroup },
                { "user_unit_cgroup", sd_pidfd_get_user_unit_cgroup, sd_peer_get_user_unit_cgroup },
        };

        for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++)
                if (strcmp(field, table[i].name) == 0)
                        return (peer ? table[i].peer : table[i].pidfd)(fd, ret);
        exit(2);
}

static void die(const char *what) {
        perror(what);
        exit(3);
}

/* A child that connects to `address` if there is one and then, if `stay`, waits to be killed. */
static pid_t child(bool stay, const struct sockaddr_un *address, socklen_t size) {
        pid_t pid = fork();

        if (pid < 0)
                die("fork");
        if (pid == 0) {
                if (address) {
                        int c = socket(AF_UNIX, SOCK_STREAM|SOCK_CLOEXEC, 0);
                        if (c < 0 || connect(c, (const struct sockaddr*) address, size) < 0)
                                _exit(1);
                }
                while (stay)
                        pause();
                _exit(0);
        }
        if (!stay) {
                /* Until it is a zombie, which is not reaped here. */
                siginfo_t info;
                if (waitid(P_PID, pid, &info, WEXITED|WNOWAIT) < 0)
                        die("waitid");
        }
        return pid;
}

static void reap(pid_t pid) {
        if (waitpid(pid, NULL, 0) < 0)
                die("waitpid");
}

/* The descriptor of KIND. *ret_pid is the process it names, if any, and *ret_child a child to kill and
 * reap afterwards. */
static int make_fd(bool peer, const char *kind, pid_t *ret_pid, pid_t *ret_child) {
        int fd, pair[2];

        *ret_pid = *ret_child = 0;
        if (kind[0] == '-')
                return atoi(kind);
        if (strcmp(kind, "closed") == 0) {
                fd = dup(0);
                if (fd < 0)
                        die("dup");
                close(fd);
                return fd;
        }
        if (strcmp(kind, "pipe") == 0) {
                if (pipe2(pair, O_CLOEXEC) < 0)
                        die("pipe2");
                close(pair[1]);
                return pair[0];
        }
        if (strcmp(kind, "unconnected") == 0 || strcmp(kind, "inet") == 0 || (!peer && strcmp(kind, "sock") == 0)) {
                fd = socket(kind[0] == 'i' ? AF_INET : AF_UNIX, (kind[0] == 'i' ? SOCK_DGRAM : SOCK_STREAM)|SOCK_CLOEXEC, 0);
                if (fd < 0)
                        die("socket");
                return fd;
        }
        if (strcmp(kind, "pair") == 0 || strcmp(kind, "dgram") == 0) {
                if (socketpair(AF_UNIX, (kind[0] == 'd' ? SOCK_DGRAM : SOCK_STREAM)|SOCK_CLOEXEC, 0, pair) < 0)
                        die("socketpair");
                close(pair[1]);
                *ret_pid = getpid();
                return pair[0];
        }
        if (!peer && strcmp(kind, "self") == 0) {
                *ret_pid = getpid();
                fd = (int) syscall(SYS_pidfd_open, getpid(), 0);
                if (fd < 0)
                        die("pidfd_open");
                return fd;
        }

        bool stay = strcmp(kind, "child") == 0, dead = strcmp(kind, "dead") == 0;
        if (!stay && !dead && strcmp(kind, "zombie") != 0)
                exit(2);
        if (!peer) {
                pid_t pid = child(stay, NULL, 0);
                fd = (int) syscall(SYS_pidfd_open, pid, 0);
                if (fd < 0)
                        die("pidfd_open");
                if (dead)
                        reap(pid);
                else {
                        *ret_pid = pid;
                        *ret_child = pid;
                }
                return fd;
        }

        /* A socket with a name in the abstract namespace that only this process uses. */
        static unsigned counter;
        struct sockaddr_un address = { .sun_family = AF_UNIX };
        int len = snprintf(address.sun_path + 1, sizeof(address.sun_path) - 1, "sd-oxide-login-oracle-%d-%u", (int) getpid(), counter++);
        socklen_t size = (socklen_t) (offsetof(struct sockaddr_un, sun_path) + 1 + len);
        int listener = socket(AF_UNIX, SOCK_STREAM|SOCK_CLOEXEC, 0);
        if (listener < 0 || bind(listener, (struct sockaddr*) &address, size) < 0 || listen(listener, 1) < 0)
                die("listen");
        pid_t pid = child(stay, &address, size);
        fd = accept4(listener, NULL, NULL, SOCK_CLOEXEC);
        if (fd < 0)
                die("accept4");
        close(listener);
        if (dead)
                reap(pid);
        else {
                *ret_pid = pid;
                *ret_child = pid;
        }
        return fd;
}

static void drop_fd(const char *kind, int fd, pid_t pid) {
        if (kind[0] != '-' && strcmp(kind, "closed") != 0)
                close(fd);
        if (pid > 0) {
                kill(pid, SIGKILL);
                reap(pid);
        }
        alias_pid = 0;
}

static int readable(int fd) {
        struct pollfd p = { .fd = fd, .events = POLLIN };
        return poll(&p, 1, 0) > 0 && (p.revents & POLLIN);
}

static int make_file(const char *path) {
        int f = (int) syscall(SYS_openat, AT_FDCWD, path, O_WRONLY|O_CREAT|O_CLOEXEC, 0600);
        if (f < 0)
                return 0;
        close(f);
        return 1;
}

static void monitor(const char *category, const char *dir) {
        sd_login_monitor *m = (sd_login_monitor*) (unsigned long) 0xdeadbeef;
        uint64_t timeout = 7;
        int r, fd, e, t;

        r = sd_login_monitor_new(strcmp(category, "-") == 0 ? NULL : category, &m);
        printf("%d", r);
        if (r < 0) {
                /* Nothing was written. */
                printf(" m=%d", m == (sd_login_monitor*) (unsigned long) 0xdeadbeef);
                return;
        }

        fd = sd_login_monitor_get_fd(m);
        int flags = fcntl(fd, F_GETFD), status = fcntl(fd, F_GETFL);
        char link[64], target[64] = "";
        snprintf(link, sizeof(link), "/proc/self/fd/%d", fd);
        ssize_t n = syscall(SYS_readlinkat, AT_FDCWD, link, target, sizeof(target) - 1);
        printf(" fd=%d%d%d%d", flags >= 0, flags >= 0 && (flags & FD_CLOEXEC), status >= 0 && (status & O_NONBLOCK),
               n > 0 && strncmp(target, "anon_inode:inotify", 18) == 0);

        e = sd_login_monitor_get_events(m);
        t = sd_login_monitor_get_timeout(m, &timeout);
        printf(" events=%d timeout=%d,%llu quiet=%d", e, t, (unsigned long long) timeout, !readable(fd));

        if (strcmp(dir, "-") != 0) {
                char a[8192], b[8192];
                snprintf(a, sizeof(a), "%s/.sd-oxide-monitor", root);
                snprintf(b, sizeof(b), "%s/%s/sd-oxide-monitor~", root, dir);

                /* A file moved in, then deleted, each looked at by itself. */
                int moved = make_file(a) && rename(a, b) >= 0;
                printf(" moved=%d woken=%d", moved, readable(fd));
                r = sd_login_monitor_flush(m);
                printf(" flush=%d flushed=%d", r, !readable(fd));
                unlink(moved ? b : a);
                printf(" deleted=%d", readable(fd));
                r = sd_login_monitor_flush(m);
                printf(" flush=%d flushed=%d", r, !readable(fd));

                /* More events than one read() of the flush takes. */
                for (int i = 0; i < 100 && moved; i++) {
                        if (make_file(a) && rename(a, b) >= 0)
                                unlink(b);
                        else
                                unlink(a);
                }
                printf(" many=%d", readable(fd));
        }

        r = sd_login_monitor_flush(m);
        printf(" flush=%d flushed=%d", r, !readable(fd));
        r = sd_login_monitor_flush(m);
        printf(" again=%d", r);

        m = sd_login_monitor_unref(m);
        printf(" unref=%d%d", m == NULL, fcntl(fd, F_GETFD) < 0 && errno == EBADF);
}

static void monitor_null(void) {
        sd_login_monitor *m = (sd_login_monitor*) (unsigned long) 0xdeadbeef;
        uint64_t timeout = 7;

        printf("%d", sd_login_monitor_new("seat", NULL));
        printf(" %d", sd_login_monitor_new(NULL, NULL));
        printf(" %d", sd_login_monitor_new("x", NULL));
        printf(" %d", sd_login_monitor_flush(NULL));
        printf(" %d", sd_login_monitor_get_fd(NULL));
        printf(" %d", sd_login_monitor_get_events(NULL));
        printf(" %d,%llu", sd_login_monitor_get_timeout(NULL, &timeout), (unsigned long long) timeout);
        printf(" %d", sd_login_monitor_get_timeout(m, NULL));
        printf(" %d", sd_login_monitor_get_timeout(NULL, NULL));
        printf(" %d", sd_login_monitor_unref(NULL) == NULL);
        /* A monitor that is no descriptor of this process: 1000000 is above any limit on them. */
        m = (sd_login_monitor*) (unsigned long) 1000001;
        printf(" %d %d %d", sd_login_monitor_get_fd(m), sd_login_monitor_flush(m), sd_login_monitor_get_events(m));
        printf(" %d", sd_login_monitor_unref(m) == NULL);
        /* The pointer's low 32 bits are the descriptor plus one. */
        m = (sd_login_monitor*) 0x100000005UL;
        printf(" %d", sd_login_monitor_get_fd(m));
        m = (sd_login_monitor*) 0xffffffffUL;
        printf(" %d %d", sd_login_monitor_get_fd(m), sd_login_monitor_flush(m));
        printf(" %d", sd_login_monitor_unref(m) == NULL);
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

                } else if (strcmp(cmd, "kernel") == 0) {
                        no_peerpidfd = w[1][0] == '-' ? 0 : INT(1);
                        no_info = w[2][0] == '-' ? 0 : INT(2);
                        snprintf(again, sizeof(again), "%s", w[3][0] == '-' ? "" : w[3]);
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

                } else if (strcmp(cmd, "monitor") == 0) {
                        monitor(w[1], w[2]);

                } else if (strcmp(cmd, "monitor_null") == 0) {
                        monitor_null();

                } else if (strcmp(cmd, "pidfd_get_string") == 0 || strcmp(cmd, "peer_get_string") == 0) {
                        char *v = NULL;
                        pid_t forked;
                        int fd = make_fd(cmd[1] == 'e', w[2], &alias_pid, &forked);
                        alias_name = w[3];
                        new_call(cmd[1] == 'e');
                        r = fd_get_string(cmd[1] == 'e', w[1], fd, want(w[4], 's') ? &v : NULL);
                        drop_fd(w[2], fd, forked);
                        printf("%d", r);
                        if (r >= 0 && want(w[4], 's')) {
                                printf(" s=");
                                print_str(v);
                        }
                        free(v);

                } else if (strcmp(cmd, "pidfd_get_owner_uid") == 0 || strcmp(cmd, "peer_get_owner_uid") == 0) {
                        uid_t u = 0;
                        pid_t forked;
                        int fd = make_fd(cmd[1] == 'e', w[1], &alias_pid, &forked);
                        alias_name = w[2];
                        new_call(cmd[1] == 'e');
                        r = (cmd[1] == 'e' ? sd_peer_get_owner_uid : sd_pidfd_get_owner_uid)(fd, want(w[3], 'u') ? &u : NULL);
                        drop_fd(w[1], fd, forked);
                        printf("%d", r);
                        if (r >= 0 && want(w[3], 'u'))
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
