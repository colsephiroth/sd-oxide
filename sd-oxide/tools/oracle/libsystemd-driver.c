/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* Calls the sd-daemon and sd-id128 functions of whichever libsystemd.so.0
 * the dynamic linker finds, as told on stdin, and prints what they return.
 * The differential tests of crates/libsystemd run it twice over the same
 * script, once with v263's library and once with the Rust one in
 * LD_LIBRARY_PATH, and compare the output. It uses no other symbol of
 * libsystemd, so it links against the partial Rust library.
 *
 * One command per line, words separated by spaces; a command is the name of
 * the function to call, or one of the helpers below. A string argument is
 * "-" for NULL or "x" followed by its bytes in hex. For each command the
 * program prints "> " and the command, then the results. Results never
 * hold a pid, a port or an inode number: those differ between two runs, so
 * they are printed relative to this process ("self", "parent").
 *
 *   setenv NAME STR | unsetenv NAME | getenv NAME
 *   setenv_pid NAME DELTA FORM      the pid plus DELTA; FORM d x o sp plus nl
 *   setenv_pidfdid NAME DELTA       the inode id of our own pidfd plus DELTA
 *   fd SLOT KIND ...                make a descriptor and move it to SLOT:
 *       null | zero | file PATH | dir PATH | fifo PATH | pipe | pidfd
 *       unix TYPE ADDR LISTEN       ADDR "-" unbound, else a path or, with a
 *                                   leading NUL byte, an abstract name
 *       inet FAMILY TYPE LISTEN     bound to the loopback address, any port
 *       mq NAME | receiver TYPE ADDR   (receiver: with SO_PASSCRED)
 *   close SLOT | cloexec SLOT 0|1
 *   barrier_peer SLOT               fork a child that receives on SLOT and
 *                                   closes the descriptors it gets
 *   drain SLOT                      print what arrived on a receiver
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <mqueue.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sched.h>
#include <poll.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

#include "sd-daemon.h"
#include "sd-id128.h"

#define MAX_WORDS 64
#define MAX_SLOT 256

static char *words[MAX_WORDS];
static int n_words;

static void die(const char *what) {
        fprintf(stderr, "libsystemd-driver: %s: %s\n", what, strerror(errno));
        exit(2);
}

static const char *word(int i) {
        if (i >= n_words) {
                fprintf(stderr, "libsystemd-driver: %s: argument %d missing\n", words[0], i);
                exit(2);
        }
        return words[i];
}

static long num(int i) {
        return strtol(word(i), NULL, 0);
}

static int nibble(char c) {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return c - 'a' + 10;
        if (c >= 'A' && c <= 'F') return c - 'A' + 10;
        return -1;
}

/* "-" is NULL, "x6162" is "ab". The result is NUL-terminated beyond *len. */
static char *str(int i, size_t *len) {
        const char *a = word(i);
        size_t n;
        char *r;

        if (len)
                *len = 0;
        if (strcmp(a, "-") == 0)
                return NULL;
        if (a[0] != 'x' || strlen(a + 1) % 2 != 0) {
                fprintf(stderr, "libsystemd-driver: bad string argument %s\n", a);
                exit(2);
        }
        n = strlen(a + 1) / 2;
        r = calloc(n + 2, 1);
        for (size_t k = 0; k < n; k++) {
                int hi = nibble(a[1 + 2 * k]), lo = nibble(a[2 + 2 * k]);
                if (hi < 0 || lo < 0) {
                        fprintf(stderr, "libsystemd-driver: bad hex in %s\n", a);
                        exit(2);
                }
                r[k] = (char) ((hi << 4) | lo);
        }
        if (len)
                *len = n;
        return r;
}

static void hex(const void *p, size_t n) {
        const unsigned char *b = p;
        putchar('x');
        for (size_t k = 0; k < n; k++)
                printf("%02x", b[k]);
}

static sd_id128_t id_arg(int i) {
        sd_id128_t id = {};
        size_t n;
        char *s = str(i, &n);

        if (!s || n != 16) {
                fprintf(stderr, "libsystemd-driver: bad id argument\n");
                exit(2);
        }
        memcpy(id.bytes, s, 16);
        free(s);
        return id;
}

/* Our own pid, our parent's or a literal one. */
static pid_t pid_arg(int i) {
        const char *a = word(i);
        if (strcmp(a, "self") == 0)
                return getpid();
        if (strcmp(a, "parent") == 0)
                return getppid();
        return (pid_t) strtol(a, NULL, 0);
}

static void env_state(const char *const *names) {
        for (; *names; names++)
                printf(" %s=%s", *names, getenv(*names) ? "set" : "unset");
}

static uint64_t own_pidfd_id(void) {
        uint64_t id = 0;
        int fd = (int) syscall(SYS_pidfd_open, getpid(), 0);
        if (fd >= 0) {
                if (sd_pidfd_get_inode_id(fd, &id) < 0)
                        id = 0;
                close(fd);
        }
        return id;
}

static void move_to(int fd, int slot) {
        if (fd < 0)
                die(words[2]);
        if (fd != slot) {
                if (dup2(fd, slot) < 0)
                        die("dup2");
                close(fd);
        }
}

static socklen_t unix_addr(struct sockaddr_un *un, const char *a, size_t n) {
        *un = (struct sockaddr_un) { .sun_family = AF_UNIX };
        if (n > sizeof(un->sun_path) - 1)
                n = sizeof(un->sun_path) - 1;
        memcpy(un->sun_path, a, n);
        /* a path is bound with its NUL, an abstract name without */
        return (socklen_t) (offsetof(struct sockaddr_un, sun_path) + n + (a[0] ? 1 : 0));
}

static int sock_type(const char *t) {
        if (strcmp(t, "stream") == 0)
                return SOCK_STREAM;
        if (strcmp(t, "dgram") == 0)
                return SOCK_DGRAM;
        if (strcmp(t, "seqpacket") == 0)
                return SOCK_SEQPACKET;
        return atoi(t);
}

static void cmd_fd(void) {
        int slot = (int) num(1), fd = -1;
        const char *kind = word(2);

        if (slot < 3 || slot >= MAX_SLOT) {
                fprintf(stderr, "libsystemd-driver: bad slot\n");
                exit(2);
        }
        if (strcmp(kind, "null") == 0)
                fd = open("/dev/null", O_RDWR);
        else if (strcmp(kind, "zero") == 0)
                fd = open("/dev/zero", O_RDONLY);
        else if (strcmp(kind, "file") == 0)
                fd = open(word(3), O_RDWR|O_CREAT, 0600);
        else if (strcmp(kind, "dir") == 0)
                fd = open(word(3), O_RDONLY|O_DIRECTORY);
        else if (strcmp(kind, "fifo") == 0) {
                if (mkfifo(word(3), 0600) < 0 && errno != EEXIST)
                        die("mkfifo");
                fd = open(word(3), O_RDWR|O_NONBLOCK);
        } else if (strcmp(kind, "pipe") == 0) {
                int p[2];
                if (pipe(p) < 0)
                        die("pipe");
                close(p[1]);
                fd = p[0];
        } else if (strcmp(kind, "pidfd") == 0)
                fd = (int) syscall(SYS_pidfd_open, getpid(), 0);
        else if (strcmp(kind, "unix") == 0 || strcmp(kind, "receiver") == 0) {
                bool receiver = kind[0] == 'r';
                int type = sock_type(word(3));
                size_t n;
                char *a = str(4, &n);

                fd = socket(AF_UNIX, type, 0);
                if (fd < 0)
                        die("socket");
                if (a) {
                        struct sockaddr_un un;
                        socklen_t l = unix_addr(&un, a, n);
                        if (a[0])
                                unlink(a);
                        if (bind(fd, (struct sockaddr*) &un, l) < 0)
                                die("bind");
                }
                if (receiver) {
                        int one = 1;
                        if (setsockopt(fd, SOL_SOCKET, SO_PASSCRED, &one, sizeof(one)) < 0)
                                die("SO_PASSCRED");
                        if (type != SOCK_DGRAM && listen(fd, 16) < 0)
                                die("listen");
                } else if (num(5) && listen(fd, 16) < 0)
                        die("listen");
                free(a);
        } else if (strcmp(kind, "inet") == 0) {
                int family = (int) num(3), type = sock_type(word(4));
                fd = socket(family, type, 0);
                if (fd < 0)
                        die("socket");
                if (family == AF_INET) {
                        struct sockaddr_in in = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
                        if (bind(fd, (struct sockaddr*) &in, sizeof(in)) < 0)
                                die("bind");
                } else {
                        struct sockaddr_in6 in6 = { .sin6_family = AF_INET6, .sin6_addr = IN6ADDR_LOOPBACK_INIT };
                        if (bind(fd, (struct sockaddr*) &in6, sizeof(in6)) < 0)
                                die("bind");
                }
                if (num(5) && listen(fd, 16) < 0)
                        die("listen");
        } else if (strcmp(kind, "mq") == 0) {
                struct mq_attr attr = { .mq_maxmsg = 1, .mq_msgsize = 8 };
                fd = mq_open(word(3), O_CREAT|O_RDWR, 0600, &attr);
                if (fd < 0) {
                        /* no message queues here: say so, both runs will */
                        printf("  mq_open: %s\n", strerror(errno));
                        return;
                }
        } else {
                fprintf(stderr, "libsystemd-driver: unknown kind %s\n", kind);
                exit(2);
        }
        move_to(fd, slot);
}

/* Which slot a received descriptor is a copy of. */
static int slot_of(int fd) {
        struct stat a, b;

        if (fstat(fd, &a) < 0)
                return -1;
        for (int s = 3; s < MAX_SLOT; s++)
                if (s != fd && fstat(s, &b) >= 0 && a.st_dev == b.st_dev && a.st_ino == b.st_ino && a.st_mode == b.st_mode)
                        return s;
        return -1;
}

static void print_message(const struct msghdr *mh, const char *data, ssize_t n) {
        printf("  message ");
        hex(data, (size_t) n);
        if (mh->msg_flags & MSG_CTRUNC)
                printf(" ctrunc");
        for (struct cmsghdr *c = CMSG_FIRSTHDR(mh); c; c = CMSG_NXTHDR((struct msghdr*) mh, c)) {
                if (c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_RIGHTS) {
                        size_t k = (c->cmsg_len - CMSG_LEN(0)) / sizeof(int);
                        int *fds = (int*) CMSG_DATA(c);
                        printf(" fds=%zu[", k);
                        for (size_t j = 0; j < k; j++) {
                                printf("%s%d", j ? "," : "", slot_of(fds[j]));
                                close(fds[j]);
                        }
                        printf("]");
                } else if (c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_CREDENTIALS) {
                        struct ucred u;
                        memcpy(&u, CMSG_DATA(c), sizeof(u));
                        printf(" pid=%s uid=%s gid=%s",
                               u.pid == getpid() ? "self" : u.pid == getppid() ? "parent" : "other",
                               u.uid == getuid() ? "self" : "other",
                               u.gid == getgid() ? "self" : "other");
                } else
                        printf(" cmsg=%d/%d", c->cmsg_level, c->cmsg_type);
        }
        printf("\n");
}

static void receive_all(int fd, bool until_eof) {
        for (;;) {
                static char data[256 * 1024];
                union {
                        struct cmsghdr h;
                        char buf[CMSG_SPACE(sizeof(int) * 300) + CMSG_SPACE(sizeof(struct ucred))];
                } control;
                struct iovec iov = { data, sizeof(data) };
                struct msghdr mh = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = &control, .msg_controllen = sizeof(control) };
                ssize_t n = recvmsg(fd, &mh, until_eof ? MSG_CMSG_CLOEXEC : MSG_DONTWAIT|MSG_CMSG_CLOEXEC);

                if (n < 0) {
                        if (errno != EAGAIN)
                                printf("  recvmsg: %s\n", strerror(errno));
                        return;
                }
                if (n == 0 && until_eof) {
                        printf("  eof\n");
                        return;
                }
                print_message(&mh, data, n);
        }
}

static void cmd_drain(void) {
        int fd = (int) num(1), type = 0;
        socklen_t l = sizeof(type);

        getsockopt(fd, SOL_SOCKET, SO_TYPE, &type, &l);
        if (type == SOCK_DGRAM) {
                receive_all(fd, false);
                return;
        }
        fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
        for (;;) {
                int one = 1, c = accept4(fd, NULL, NULL, SOCK_NONBLOCK|SOCK_CLOEXEC);
                if (c < 0)
                        return;
                printf("  connection\n");
                setsockopt(c, SOL_SOCKET, SO_PASSCRED, &one, sizeof(one));
                fcntl(c, F_SETFL, fcntl(c, F_GETFL) & ~O_NONBLOCK);
                receive_all(c, true);
                close(c);
        }
}

#define MAX_PEERS 16
static pid_t peers[MAX_PEERS];
static int n_peers;

/* The peers hold the receiving sockets: they are gone, and with them the
 * addresses, before this process is, so the next run can bind them. */
static void reap_peers(void) {
        for (int k = 0; k < n_peers; k++) {
                kill(peers[k], SIGKILL);
                waitpid(peers[k], NULL, 0);
        }
}

static void cmd_barrier_peer(void) {
        int fd = (int) num(1);
        pid_t parent = getpid(), p = fork();

        if (p < 0)
                die("fork");
        if (p > 0) {
                if (n_peers < MAX_PEERS)
                        peers[n_peers++] = p;
                return;
        }
        prctl(PR_SET_PDEATHSIG, SIGKILL);
        if (getppid() != parent)
                _exit(0);
        /* whoever reads our output must not wait for this process */
        close(STDIN_FILENO);
        close(STDOUT_FILENO);
        close(STDERR_FILENO);
        for (;;) {
                char data[4096];
                union {
                        struct cmsghdr h;
                        char buf[CMSG_SPACE(sizeof(int) * 16) + CMSG_SPACE(sizeof(struct ucred))];
                } control;
                struct iovec iov = { data, sizeof(data) };
                struct msghdr mh = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = &control, .msg_controllen = sizeof(control) };

                if (recvmsg(fd, &mh, MSG_CMSG_CLOEXEC) < 0)
                        _exit(0);
                for (struct cmsghdr *c = CMSG_FIRSTHDR(&mh); c; c = CMSG_NXTHDR(&mh, c))
                        if (c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_RIGHTS)
                                for (size_t j = 0; j < (c->cmsg_len - CMSG_LEN(0)) / sizeof(int); j++)
                                        close(((int*) CMSG_DATA(c))[j]);
        }
}

/* "null:N" is a NULL array with the count N, "many:N" N copies of
 * descriptor 0, else a comma separated list. */
static int *fds_arg(int i, size_t *n) {
        const char *a = word(i);
        int *fds;

        if (strncmp(a, "null:", 5) == 0) {
                *n = strtoul(a + 5, NULL, 0);
                return NULL;
        }
        if (strncmp(a, "many:", 5) == 0) {
                *n = strtoul(a + 5, NULL, 0);
                return calloc(*n + 1, sizeof(int));
        }
        fds = calloc(strlen(a) + 1, sizeof(int));
        *n = 0;
        for (const char *p = a; *p; ) {
                char *e;
                fds[(*n)++] = (int) strtol(p, &e, 0);
                p = *e ? e + 1 : e;
        }
        return fds;
}

static const char *const listen_env[] = { "LISTEN_PID", "LISTEN_PIDFDID", "LISTEN_FDS", "LISTEN_FDNAMES", NULL };
static const char *const notify_env[] = { "NOTIFY_SOCKET", NULL };
static const char *const watchdog_env[] = { "WATCHDOG_USEC", "WATCHDOG_PID", NULL };

static void print_id(int r, sd_id128_t id, bool with) {
        printf("  r=%d", r);
        if (with) {
                printf(" id=");
                hex(id.bytes, 16);
        }
        printf("\n");
}

/* The address of a socket, changed as MODE says, and the length to pass. */
static struct sockaddr *sockaddr_arg(int fd, const char *mode, const char *len, unsigned *ret_len) {
        static union {
                struct sockaddr sa;
                struct sockaddr_in in;
                struct sockaddr_in6 in6;
                struct sockaddr_storage st;
        } u;
        socklen_t l = sizeof(u);

        memset(&u, 0, sizeof(u));
        if (strcmp(mode, "null") == 0) {
                *ret_len = (unsigned) strtoul(len, NULL, 0);
                return NULL;
        }
        if (strcmp(mode, "fam4") == 0) {
                u.sa.sa_family = AF_INET;
                l = sizeof(u.in);
        } else if (strcmp(mode, "fam6") == 0) {
                u.sa.sa_family = AF_INET6;
                l = sizeof(u.in6);
        } else if (strcmp(mode, "famunix") == 0) {
                u.sa.sa_family = AF_UNIX;
                l = sizeof(struct sockaddr_un);
        } else {
                if (getsockname(fd, &u.sa, &l) < 0)
                        l = sizeof(u);
                if (strcmp(mode, "port0") == 0)
                        u.in.sin_port = 0;
                else if (strcmp(mode, "port+1") == 0)
                        u.in.sin_port = htons((uint16_t) (ntohs(u.in.sin_port) + 1));
                else if (strcmp(mode, "addr") == 0) {
                        if (u.sa.sa_family == AF_INET6)
                                u.in6.sin6_addr.s6_addr[15] ^= 1;
                        else
                                u.in.sin_addr.s_addr ^= htonl(1);
                } else if (strcmp(mode, "flow") == 0)
                        u.in6.sin6_flowinfo = htonl(5);
                else if (strcmp(mode, "scope") == 0)
                        u.in6.sin6_scope_id = 7;
        }
        *ret_len = strcmp(len, "full") == 0 ? (unsigned) l : (unsigned) strtoul(len, NULL, 0);
        return &u.sa;
}

static uint16_t port_of(int fd) {
        union {
                struct sockaddr sa;
                struct sockaddr_in in;
                struct sockaddr_in6 in6;
        } u = {};
        socklen_t l = sizeof(u);

        if (getsockname(fd, &u.sa, &l) < 0)
                return 0;
        return ntohs(u.sa.sa_family == AF_INET6 ? u.in6.sin6_port : u.in.sin_port);
}

/* sd-journal sending. Declared here so the driver needs no sd-journal.h. */
int sd_journal_sendv(const struct iovec *iov, int n);
int sd_journal_sendv_with_location(const char *file, const char *line, const char *func, const struct iovec *iov, int n);
int sd_journal_print(int priority, const char *format, ...);
int sd_journal_print_with_location(int priority, const char *file, const char *line, const char *func, const char *format, ...);
int sd_journal_send(const char *format, ...);
int sd_journal_send_with_location(const char *file, const char *line, const char *func, const char *format, ...);
int sd_journal_perror(const char *message);
int sd_journal_perror_with_location(const char *file, const char *line, const char *func, const char *message);
int sd_journal_stream_fd(const char *identifier, int priority, int level_prefix);
int sd_journal_stream_fd_with_namespace(const char *name_space, const char *identifier, int priority, int level_prefix);

#define JOURNAL_SOCKET "/run/systemd/journal/socket"
#define JOURNAL_STDOUT "/run/systemd/journal/stdout"

static int journal_dgram_fd = -1;
static int journal_ready = 0;   /* 0 untried, 1 ready, -1 unsupported here */

/* A private mount namespace with a fresh tmpfs /run, so a socket can be
 * bound at the fixed journal path without touching the host (which has no
 * journald here anyway). Needs CAP_SYS_ADMIN; where that is unavailable the
 * journal commands report "unsupported" and the test skips. Done once. */
static int journal_setup(void) {
        struct sockaddr_un sa = { .sun_family = AF_UNIX };
        int big = 8 * 1024 * 1024;

        if (journal_ready != 0)
                return journal_ready;
        journal_ready = -1;

        if (unshare(CLONE_NEWNS) != 0)
                return -1;
        /* Keep our tmpfs from propagating to the host's mount tree. */
        (void) mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL);
        if (mount("tmpfs", "/run", "tmpfs", 0, NULL) != 0)
                return -1;
        if ((mkdir("/run/systemd", 0755) != 0 && errno != EEXIST) ||
            (mkdir("/run/systemd/journal", 0755) != 0 && errno != EEXIST))
                return -1;

        journal_dgram_fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
        if (journal_dgram_fd < 0)
                return -1;
        strncpy(sa.sun_path, JOURNAL_SOCKET, sizeof(sa.sun_path) - 1);
        if (bind(journal_dgram_fd, (struct sockaddr *) &sa, sizeof sa) != 0)
                return -1;
        setsockopt(journal_dgram_fd, SOL_SOCKET, SO_RCVBUFFORCE, &big, sizeof big);
        setsockopt(journal_dgram_fd, SOL_SOCKET, SO_RCVBUF, &big, sizeof big);
        journal_ready = 1;
        return 1;
}

/* Everything the journal socket received: each datagram's payload, and for
 * each descriptor passed with it its seals and its whole content. */
static void journal_drain(void) {
        for (;;) {
                static char data[1024 * 1024];
                union {
                        struct cmsghdr h;
                        char buf[CMSG_SPACE(sizeof(int) * 8)];
                } control;
                struct iovec iov = { data, sizeof data };
                struct msghdr mh = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = &control, .msg_controllen = sizeof control };
                ssize_t n = recvmsg(journal_dgram_fd, &mh, MSG_DONTWAIT | MSG_CMSG_CLOEXEC);
                if (n < 0) {
                        if (errno != EAGAIN)
                                printf("  recv: %s\n", strerror(errno));
                        return;
                }
                printf("  msg ");
                hex(data, (size_t) n);
                for (struct cmsghdr *cm = CMSG_FIRSTHDR(&mh); cm; cm = CMSG_NXTHDR(&mh, cm)) {
                        if (cm->cmsg_level != SOL_SOCKET || cm->cmsg_type != SCM_RIGHTS)
                                continue;
                        int cnt = (int) ((cm->cmsg_len - CMSG_LEN(0)) / sizeof(int));
                        int fds[8];
                        memcpy(fds, CMSG_DATA(cm), (size_t) cnt * sizeof(int));
                        for (int i = 0; i < cnt; i++) {
                                static char fbuf[1024 * 1024];
                                int seals = fcntl(fds[i], F_GET_SEALS);
                                ssize_t fn = pread(fds[i], fbuf, sizeof fbuf, 0);
                                printf(" fd(seals=%x content=", seals);
                                if (fn >= 0)
                                        hex(fbuf, (size_t) fn);
                                else
                                        printf("err");
                                printf(")");
                                close(fds[i]);
                        }
                }
                printf("\n");
        }
}

static void run(void) {
        const char *c = words[0];
        size_t n;
        char *s;
        int r;

#define IS(name) (strcmp(c, name) == 0)
        if (IS("setenv")) {
                s = str(2, NULL);
                if (setenv(word(1), s ?: "", 1) < 0)
                        die("setenv");
                free(s);
        } else if (IS("unsetenv"))
                unsetenv(word(1));
        else if (IS("getenv")) {
                const char *e = getenv(word(1));
                printf("  ");
                if (e)
                        hex(e, strlen(e));
                else
                        printf("-");
                printf("\n");
        } else if (IS("setenv_pid")) {
                char buf[64];
                long v = (long) getpid() + num(2);
                const char *form = word(3);
                snprintf(buf, sizeof(buf),
                         strcmp(form, "x") == 0 ? "0x%lx" : strcmp(form, "o") == 0 ? "0o%lo" : strcmp(form, "sp") == 0 ? " %ld" :
                         strcmp(form, "plus") == 0 ? "+%ld" : strcmp(form, "nl") == 0 ? "%ld\n" : strcmp(form, "zero") == 0 ? "0%ld" : "%ld", v);
                setenv(word(1), buf, 1);
        } else if (IS("setenv_pidfdid")) {
                char buf[64];
                snprintf(buf, sizeof(buf), "%llu", (unsigned long long) own_pidfd_id() + (unsigned long long) num(2));
                setenv(word(1), buf, 1);
        } else if (IS("fd"))
                cmd_fd();
        else if (IS("close"))
                close((int) num(1));
        else if (IS("cloexec")) {
                int fd = (int) num(1), f = fcntl(fd, F_GETFD);
                if (f >= 0)
                        fcntl(fd, F_SETFD, num(2) ? f | FD_CLOEXEC : f & ~FD_CLOEXEC);
        } else if (IS("unlink_mq"))
                mq_unlink(word(1));
        else if (IS("barrier_peer"))
                cmd_barrier_peer();
        else if (IS("drain"))
                cmd_drain();

        else if (IS("sd_id128_to_string")) {
                char buf[SD_ID128_STRING_MAX + 1];
                memset(buf, 'Z', sizeof(buf));
                char *p = sd_id128_to_string(id_arg(1), num(2) ? buf : NULL);
                printf("  %s", !p ? "NULL" : p == buf ? "buf" : "other");
                if (p)
                        printf(" %.40s guard=%c", buf, buf[SD_ID128_STRING_MAX]);
                printf("\n");
        } else if (IS("sd_id128_to_uuid_string")) {
                char buf[SD_ID128_UUID_STRING_MAX + 1];
                memset(buf, 'Z', sizeof(buf));
                char *p = sd_id128_to_uuid_string(id_arg(1), num(2) ? buf : NULL);
                printf("  %s", !p ? "NULL" : p == buf ? "buf" : "other");
                if (p)
                        printf(" %.40s guard=%c", buf, buf[SD_ID128_UUID_STRING_MAX]);
                printf("\n");
        } else if (IS("sd_id128_from_string")) {
                sd_id128_t id;
                memset(&id, 0xee, sizeof(id));
                s = str(1, NULL);
                r = sd_id128_from_string(s, num(2) ? &id : NULL);
                print_id(r, id, true);
                free(s);
        } else if (IS("sd_id128_string_equal")) {
                s = str(1, NULL);
                printf("  r=%d\n", sd_id128_string_equal(s, id_arg(2)));
                free(s);
        } else if (IS("sd_id128_get_app_specific")) {
                sd_id128_t id;
                memset(&id, 0xee, sizeof(id));
                r = sd_id128_get_app_specific(id_arg(1), id_arg(2), num(3) ? &id : NULL);
                print_id(r, id, true);
        } else if (IS("sd_id128_get_machine") || IS("sd_id128_get_boot") || IS("sd_id128_get_invocation")) {
                sd_id128_t id, again;
                memset(&id, 0xee, sizeof(id));
                r = IS("sd_id128_get_machine") ? sd_id128_get_machine(num(1) ? &id : NULL) :
                    IS("sd_id128_get_boot") ? sd_id128_get_boot(num(1) ? &id : NULL) :
                                              sd_id128_get_invocation(num(1) ? &id : NULL);
                /* the boot id differs from boot to boot but not between the two runs */
                print_id(r, id, true);
                memset(&again, 0xee, sizeof(again));
                r = IS("sd_id128_get_machine") ? sd_id128_get_machine(&again) :
                    IS("sd_id128_get_boot") ? sd_id128_get_boot(&again) : sd_id128_get_invocation(&again);
                print_id(r, again, true);
        } else if (IS("sd_id128_get_machine_app_specific") || IS("sd_id128_get_boot_app_specific") || IS("sd_id128_get_invocation_app_specific")) {
                sd_id128_t id;
                memset(&id, 0xee, sizeof(id));
                r = IS("sd_id128_get_machine_app_specific") ? sd_id128_get_machine_app_specific(id_arg(1), num(2) ? &id : NULL) :
                    IS("sd_id128_get_boot_app_specific") ? sd_id128_get_boot_app_specific(id_arg(1), num(2) ? &id : NULL) :
                                                           sd_id128_get_invocation_app_specific(id_arg(1), num(2) ? &id : NULL);
                print_id(r, id, true);
        } else if (IS("sd_id128_randomize")) {
                sd_id128_t a = {}, b = {};
                r = sd_id128_randomize(num(1) ? &a : NULL);
                int r2 = sd_id128_randomize(num(1) ? &b : NULL);
                /* random: only what must hold of any result is printed */
                printf("  r=%d r=%d version=%d variant=%d differ=%d\n", r, r2,
                       a.bytes[6] >> 4, a.bytes[8] >> 6, !sd_id128_equal(a, b));

        } else if (IS("sd_listen_fds")) {
                r = sd_listen_fds((int) num(1));
                printf("  r=%d cloexec=", r);
                for (int fd = SD_LISTEN_FDS_START; fd < SD_LISTEN_FDS_START + (r > 24 ? 24 : r); fd++) {
                        int f = fcntl(fd, F_GETFD);
                        putchar(f < 0 ? '?' : f & FD_CLOEXEC ? '1' : '0');
                }
                env_state(listen_env);
                printf("\n");
        } else if (IS("sd_listen_fds_with_names")) {
                char **names = (char**) 0x1;
                r = sd_listen_fds_with_names((int) num(1), num(2) ? &names : NULL);
                printf("  r=%d names=", r);
                if (names == (char**) 0x1)
                        printf("untouched");
                else if (!names)
                        printf("NULL");
                else {
                        for (char **i = names; *i; i++) {
                                hex(*i, strlen(*i));
                                putchar(',');
                                free(*i);
                        }
                        free(names);
                }
                env_state(listen_env);
                printf("\n");
        } else if (IS("sd_watchdog_enabled")) {
                uint64_t usec = 0xeeeeeeeeeeeeeeeeULL;
                r = sd_watchdog_enabled((int) num(1), num(2) ? &usec : NULL);
                printf("  r=%d usec=%llu", r, (unsigned long long) usec);
                env_state(watchdog_env);
                printf("\n");
        } else if (IS("sd_booted"))
                printf("  r=%d\n", sd_booted());
        else if (IS("sd_pidfd_get_inode_id")) {
                uint64_t id = 0;
                struct stat st = {};
                int fd = (int) num(1);
                r = sd_pidfd_get_inode_id(fd, num(2) ? &id : NULL);
                if (fd >= 0)
                        fstat(fd, &st);
                printf("  r=%d is_ino=%d\n", r, r >= 0 && num(2) && id == (uint64_t) st.st_ino);

        } else if (IS("sd_is_fifo") || IS("sd_is_special") || IS("sd_is_mq")) {
                s = str(2, NULL);
                r = IS("sd_is_fifo") ? sd_is_fifo((int) num(1), s) : IS("sd_is_special") ? sd_is_special((int) num(1), s) : sd_is_mq((int) num(1), s);
                printf("  r=%d\n", r);
                free(s);
        } else if (IS("sd_is_socket"))
                printf("  r=%d\n", sd_is_socket((int) num(1), (int) num(2), sock_type(word(3)), (int) num(4)));
        else if (IS("sd_is_socket_inet")) {
                int fd = (int) num(1);
                const char *p = word(5);
                uint16_t port = strcmp(p, "self") == 0 ? port_of(fd) : strcmp(p, "self+1") == 0 ? (uint16_t) (port_of(fd) + 1) : (uint16_t) strtoul(p, NULL, 0);
                printf("  r=%d\n", sd_is_socket_inet(fd, (int) num(2), sock_type(word(3)), (int) num(4), port));
        } else if (IS("sd_is_socket_sockaddr")) {
                unsigned len;
                int fd = (int) num(1);
                struct sockaddr *sa = sockaddr_arg(fd, word(3), word(4), &len);
                printf("  r=%d\n", sd_is_socket_sockaddr(fd, sock_type(word(2)), sa, len, (int) num(5)));
        } else if (IS("sd_is_socket_unix")) {
                s = str(4, &n);
                const char *l = word(5);
                size_t length = strcmp(l, "full") == 0 ? n : strtoul(l, NULL, 0);
                printf("  r=%d\n", sd_is_socket_unix((int) num(1), sock_type(word(2)), (int) num(3), s, length));
                free(s);

        } else if (IS("sd_notify")) {
                s = str(2, NULL);
                r = sd_notify((int) num(1), s);
                printf("  r=%d", r);
                env_state(notify_env);
                printf("\n");
                free(s);
        } else if (IS("sd_pid_notify")) {
                s = str(3, NULL);
                r = sd_pid_notify(pid_arg(1), (int) num(2), s);
                printf("  r=%d", r);
                env_state(notify_env);
                printf("\n");
                free(s);
        } else if (IS("sd_pid_notify_with_fds")) {
                int *fds = fds_arg(4, &n);
                s = str(3, NULL);
                r = sd_pid_notify_with_fds(pid_arg(1), (int) num(2), s, fds, (unsigned) n);
                printf("  r=%d", r);
                env_state(notify_env);
                printf("\n");
                free(s);
                free(fds);
        } else if (IS("sd_notifyf") || IS("sd_pid_notifyf") || IS("sd_pid_notifyf_with_fds")) {
                /* FORMAT is "null", "s" for "%s" or "mix" for several conversions */
                int k = IS("sd_notifyf") ? 1 : 2;
                pid_t pid = k == 2 ? pid_arg(1) : 0;
                int unset = (int) num(k), *fds = NULL;
                const char *form;

                n = 0;
                if (IS("sd_pid_notifyf_with_fds"))
                        fds = fds_arg(++k, &n);
                form = word(k + 1);
                s = str(k + 2, NULL);
#define FORMATTED(call, ...)                                                                                                   \
        (strcmp(form, "null") == 0 ? call(__VA_ARGS__, NULL) :                                                                 \
         strcmp(form, "s") == 0 ? call(__VA_ARGS__, "%s", s) : call(__VA_ARGS__, "STATUS=%s %d%% done\nX=%05u%c", s, 42, 7u, '!'))
                r = IS("sd_notifyf") ? FORMATTED(sd_notifyf, unset) :
                    IS("sd_pid_notifyf") ? FORMATTED(sd_pid_notifyf, pid, unset) : FORMATTED(sd_pid_notifyf_with_fds, pid, unset, fds, n);
                printf("  r=%d", r);
                env_state(notify_env);
                printf("\n");
                free(s);
                free(fds);
        } else if (IS("sd_notify_barrier")) {
                r = sd_notify_barrier((int) num(1), strtoull(word(2), NULL, 0));
                printf("  r=%d", r);
                env_state(notify_env);
                printf("\n");
        } else if (IS("sd_pid_notify_barrier")) {
                r = sd_pid_notify_barrier(pid_arg(1), (int) num(2), strtoull(word(3), NULL, 0));
                printf("  r=%d", r);
                env_state(notify_env);
                printf("\n");
        } else if (IS("journal_probe")) {
                printf("  %s\n", journal_setup() < 0 ? "unsupported" : "supported");
        } else if (IS("journal_sendv") || IS("journal_sendv_loc")) {
                int base = IS("journal_sendv_loc") ? 4 : 1;
                struct iovec iov[32];
                char *bufs[32];
                int cnt = 0;
                if (journal_setup() < 0) { printf("  unsupported\n"); return; }
                for (int k = base; k < n_words && cnt < 32; k++) {
                        size_t len;
                        bufs[cnt] = str(k, &len);
                        iov[cnt].iov_base = bufs[cnt];
                        iov[cnt].iov_len = bufs[cnt] ? len : 0;
                        cnt++;
                }
                if (base == 4) {
                        char *file = str(1, NULL), *line = str(2, NULL), *func = str(3, NULL);
                        r = sd_journal_sendv_with_location(file, line, func, iov, cnt);
                        free(file); free(line); free(func);
                } else
                        r = sd_journal_sendv(iov, cnt);
                printf("  r=%d\n", r);
                journal_drain();
                for (int k = 0; k < cnt; k++)
                        free(bufs[k]);
        } else if (IS("journal_print") || IS("journal_print_loc")) {
                int loc = IS("journal_print_loc");
                int prio = (int) num(1);
                char *file = loc ? str(2, NULL) : NULL;
                char *line = loc ? str(3, NULL) : NULL;
                char *func = loc ? str(4, NULL) : NULL;
                char *msg = str(loc ? 5 : 2, NULL);
                if (journal_setup() < 0) { printf("  unsupported\n"); return; }
                if (loc)
                        r = msg ? sd_journal_print_with_location(prio, file, line, func, "%s", msg)
                                : sd_journal_print_with_location(prio, file, line, func, NULL);
                else
                        r = msg ? sd_journal_print(prio, "%s", msg) : sd_journal_print(prio, NULL);
                printf("  r=%d\n", r);
                journal_drain();
                free(file); free(line); free(func); free(msg);
        } else if (IS("journal_send") || IS("journal_send_loc")) {
                int loc = IS("journal_send_loc");
                int base = loc ? 4 : 1;
                char *file = loc ? str(1, NULL) : NULL;
                char *line = loc ? str(2, NULL) : NULL;
                char *func = loc ? str(3, NULL) : NULL;
                char *f[6] = {0};
                int cnt = 0;
                if (journal_setup() < 0) { printf("  unsupported\n"); return; }
                for (int k = base; k < n_words && cnt < 6; k++) {
                        f[cnt] = str(k, NULL);
                        if (!f[cnt]) f[cnt] = calloc(1, 1);
                        cnt++;
                }
#define S0 "%s"
#define A(i) f[i]
                if (loc) {
                        switch (cnt) {
                        case 0: r = sd_journal_send_with_location(file, line, func, (char *) NULL); break;
                        case 1: r = sd_journal_send_with_location(file, line, func, S0, A(0), (char *) NULL); break;
                        case 2: r = sd_journal_send_with_location(file, line, func, S0, A(0), S0, A(1), (char *) NULL); break;
                        case 3: r = sd_journal_send_with_location(file, line, func, S0, A(0), S0, A(1), S0, A(2), (char *) NULL); break;
                        case 4: r = sd_journal_send_with_location(file, line, func, S0, A(0), S0, A(1), S0, A(2), S0, A(3), (char *) NULL); break;
                        case 5: r = sd_journal_send_with_location(file, line, func, S0, A(0), S0, A(1), S0, A(2), S0, A(3), S0, A(4), (char *) NULL); break;
                        default: r = sd_journal_send_with_location(file, line, func, S0, A(0), S0, A(1), S0, A(2), S0, A(3), S0, A(4), S0, A(5), (char *) NULL); break;
                        }
                } else {
                        switch (cnt) {
                        case 0: r = sd_journal_send((char *) NULL); break;
                        case 1: r = sd_journal_send(S0, A(0), (char *) NULL); break;
                        case 2: r = sd_journal_send(S0, A(0), S0, A(1), (char *) NULL); break;
                        case 3: r = sd_journal_send(S0, A(0), S0, A(1), S0, A(2), (char *) NULL); break;
                        case 4: r = sd_journal_send(S0, A(0), S0, A(1), S0, A(2), S0, A(3), (char *) NULL); break;
                        case 5: r = sd_journal_send(S0, A(0), S0, A(1), S0, A(2), S0, A(3), S0, A(4), (char *) NULL); break;
                        default: r = sd_journal_send(S0, A(0), S0, A(1), S0, A(2), S0, A(3), S0, A(4), S0, A(5), (char *) NULL); break;
                        }
                }
#undef S0
#undef A
                printf("  r=%d\n", r);
                journal_drain();
                free(file); free(line); free(func);
                for (int k = 0; k < cnt; k++)
                        free(f[k]);
        } else if (IS("journal_perror") || IS("journal_perror_loc")) {
                int loc = IS("journal_perror_loc");
                char *file = loc ? str(1, NULL) : NULL;
                char *line = loc ? str(2, NULL) : NULL;
                char *func = loc ? str(3, NULL) : NULL;
                int e = (int) num(loc ? 4 : 1);
                char *msg = str(loc ? 5 : 2, NULL);
                if (journal_setup() < 0) { printf("  unsupported\n"); return; }
                errno = e;
                if (loc)
                        r = sd_journal_perror_with_location(file, line, func, msg);
                else
                        r = sd_journal_perror(msg);
                printf("  r=%d\n", r);
                journal_drain();
                free(file); free(line); free(func); free(msg);
        } else if (IS("journal_stream") || IS("journal_stream_ns")) {
                int ns = IS("journal_stream_ns");
                char *name_space = ns ? str(1, NULL) : NULL;
                char *id = str(ns ? 2 : 1, NULL);
                int prio = (int) num(ns ? 3 : 2);
                int lvl = (int) num(ns ? 4 : 3);
                struct sockaddr_un sa = { .sun_family = AF_UNIX };
                int listener;
                if (journal_setup() < 0) { printf("  unsupported\n"); return; }
                strncpy(sa.sun_path, JOURNAL_STDOUT, sizeof(sa.sun_path) - 1);
                unlink(JOURNAL_STDOUT);
                listener = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
                if (listener < 0 || bind(listener, (struct sockaddr *) &sa, sizeof sa) != 0 || listen(listener, 4) != 0)
                        die("journal stdout listener");
                if (ns)
                        r = sd_journal_stream_fd_with_namespace(name_space, id, prio, lvl);
                else
                        r = sd_journal_stream_fd(id, prio, lvl);
                if (r < 0)
                        printf("  r=%d\n", r);
                else {
                        int c2 = accept4(listener, NULL, NULL, SOCK_CLOEXEC | SOCK_NONBLOCK);
                        printf("  ok hdr=");
                        if (c2 >= 0) {
                                char hbuf[512];
                                struct pollfd pfd = { .fd = c2, .events = POLLIN };
                                poll(&pfd, 1, 200);
                                ssize_t hn = read(c2, hbuf, sizeof hbuf);
                                if (hn > 0)
                                        hex(hbuf, (size_t) hn);
                                close(c2);
                        }
                        printf("\n");
                        close(r);
                }
                close(listener);
                unlink(JOURNAL_STDOUT);
                free(name_space); free(id);
        } else {
                fprintf(stderr, "libsystemd-driver: unknown command %s\n", c);
                exit(2);
        }
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;
        ssize_t l;

        signal(SIGPIPE, SIG_IGN);
        atexit(reap_peers);
        while ((l = getline(&line, &cap, stdin)) > 0) {
                if (line[l - 1] == '\n')
                        line[l - 1] = 0;
                if (!line[0] || line[0] == '#')
                        continue;
                printf("> %s\n", line);
                n_words = 0;
                for (char *w = strtok(line, " "); w && n_words < MAX_WORDS; w = strtok(NULL, " "))
                        words[n_words++] = w;
                if (n_words > 0)
                        run();
                fflush(stdout);
        }
        return 0;
}
