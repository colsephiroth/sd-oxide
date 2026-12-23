/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* Calls the sd-daemon and sd-id128 functions, and the sending ones of
 * sd-journal, of whichever libsystemd.so.0
 * the dynamic linker finds, as told on stdin, and prints what they return.
 * The differential tests of crates/libsystemd run it twice over the same
 * script, once with v263's library and once with the Rust one in
 * LD_LIBRARY_PATH, and compare the output. It uses no other symbol of
 * libsystemd, so it links against the partial Rust library.
 *
 * One command per line, words separated by spaces; a command is the name of
 * the function to call, or one of the helpers below. A string argument is
 * "-" for NULL or "x" followed by its bytes in hex; "+" joins parts, and a
 * part "r5x6162" is "ab" five times. For each command the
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
 *
 * The functions of sd-journal send to a fixed path. sendmsg(), connect(),
 * openat(), write() and writev() are defined here, in front of the C library's, and
 * lead what goes to /run/systemd/journal* to a directory of the test, so
 * neither a journald nor any privilege is needed. malloc() is as well, to
 * count the calls of functions that may run in a signal handler.
 *
 *   journal_dir PATH                the directory; opens the socket in it
 *   journal_away 0|1                1: nobody is there (ENOENT), 0: again
 *   journal_fail E...               the next sendmsg() to the journal fails
 *                                   with the first number, and so on; 0 not
 *   journal_nofile 0|1              1: the functions can open no descriptor
 *   journal_short N                 the header of the next stream is taken in
 *                                   parts, the first of N bytes
 *   journal_nomem 0|1               1: the functions get no memory
 *   progname STR                    program_invocation_short_name
 *   journal_sendv [LOCATION] -- STR...     LOCATION: file, line, func
 *   journal_sendv_many N STR TIMES  N copies of STR, called TIMES times
 *   journal_sendv_null N            a NULL array
 *   journal_print PRIO ERRNO [LOCATION] -- FORM ...
 *   journal_send ERRNO [LOCATION] -- FORM ...
 *   journal_perror ERRNO [LOCATION] -- STR
 *   journal_stream IDENTIFIER PRIO PREFIX
 *   journal_stream_ns NAMESPACE IDENTIFIER PRIO PREFIX
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <mqueue.h>
#include <netinet/in.h>
#include <poll.h>
#include <sched.h>
#include <sys/mount.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#include <wchar.h>

#include "sd-daemon.h"
#include "sd-id128.h"
#define SD_JOURNAL_SUPPRESS_LOCATION
#include "sd-journal.h"

#define MAX_WORDS 64
#define MAX_SLOT 256

/* Whether this is the command, `c`. */
#define IS(name) (strcmp(c, name) == 0)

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
        if (c >= '0' && c <= '9')
                return c - '0';
        if (c >= 'a' && c <= 'f')
                return c - 'a' + 10;
        fprintf(stderr, "libsystemd-driver: bad string argument\n");
        exit(2);
}

/* "-" is NULL, "x6162" is "ab", "x61+r3x62" is "abbb". The result is
 * NUL-terminated beyond *len. */
static char *str(int i, size_t *len) {
        const char *a = word(i);
        size_t n = 0;
        char *r = NULL;

        if (len)
                *len = 0;
        if (strcmp(a, "-") == 0)
                return NULL;
        for (;;) {
                size_t times = 1, k;

                if (*a == 'r')
                        times = strtoul(a + 1, (char**) &a, 10);
                if (*a != 'x')
                        nibble('?');
                k = strcspn(++a, "+");
                r = realloc(r, n + times * (k / 2) + 2);
                if (!r)
                        die("realloc");
                for (; times > 0; times--)
                        for (size_t j = 0; j + 1 < k; j += 2)
                                r[n++] = (char) (nibble(a[j]) << 4 | nibble(a[j + 1]));
                a += k;
                if (*a != '+')
                        break;
                a++;
        }
        r[n] = r[n + 1] = 0;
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

/* Put the compiled catalog database (the bytes of word(1), as "x<hex>")
 * where sd_journal_get_catalog_for_message_id() reads it, CATALOG_DATABASE
 * = /var/lib/systemd/catalog/database, without touching the real file
 * system: a private mount namespace with a fresh tmpfs over /var. Run once,
 * before the "catalog" commands. Works unprivileged (see enter_mount_ns). */
static void write_proc(const char *path, const char *s) {
        int fd = open(path, O_WRONLY);
        if (fd < 0)
                die(path);
        if (write(fd, s, strlen(s)) < 0)
                die(path);
        close(fd);
}

/* Enter a mount namespace. A plain one needs CAP_SYS_ADMIN; where there is
 * none (the gate runs unprivileged), take a user namespace first, which
 * grants CAP_SYS_ADMIN over the new mount namespace without any real
 * privilege. */
static void enter_mount_ns(void) {
        if (unshare(CLONE_NEWNS) == 0)
                return;
        if (errno != EPERM)
                die("unshare(CLONE_NEWNS)");

        uid_t uid = getuid();
        gid_t gid = getgid();
        if (unshare(CLONE_NEWUSER | CLONE_NEWNS) < 0)
                die("unshare(CLONE_NEWUSER|CLONE_NEWNS)");
        char buf[64];
        write_proc("/proc/self/setgroups", "deny");
        snprintf(buf, sizeof buf, "0 %u 1", (unsigned) uid);
        write_proc("/proc/self/uid_map", buf);
        snprintf(buf, sizeof buf, "0 %u 1", (unsigned) gid);
        write_proc("/proc/self/gid_map", buf);
}

static void cmd_catalog_db(void) {
        size_t n;
        char *db = str(1, &n);
        if (!db)
                die("catalog_db needs the database bytes");

        enter_mount_ns();
        if (mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL) < 0)
                die("mount / private");
        if (mount("tmpfs", "/var", "tmpfs", 0, NULL) < 0)
                die("mount tmpfs on /var");
        for (const char *d = "/var/lib"; d;
             d = strcmp(d, "/var/lib") == 0 ? "/var/lib/systemd"
               : strcmp(d, "/var/lib/systemd") == 0 ? "/var/lib/systemd/catalog"
               : NULL)
                if (mkdir(d, 0755) < 0 && errno != EEXIST)
                        die("mkdir catalog path");

        int fd = open("/var/lib/systemd/catalog/database", O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (fd < 0)
                die("open database");
        for (size_t off = 0; off < n;) {
                ssize_t w = write(fd, db + off, n - off);
                if (w < 0)
                        die("write database");
                off += (size_t) w;
        }
        close(fd);
        free(db);
}

/* The result of a catalog lookup: the return value, then the entry text in
 * hex on success or "-". */
static void cmd_catalog(void) {
        char *p = NULL;
        int r = sd_journal_get_catalog_for_message_id(id_arg(1), num(2) ? &p : NULL);
        printf("  %d ", r);
        if (r == 0 && p)
                hex(p, strlen(p));
        else
                printf("-");
        printf("\n");
        free(p);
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

/* The sending functions of sd-journal. */

#define JOURNAL "/run/systemd/journal"

static char *journal_dir;
static int journal_socket = -1;
static bool journal_away;
static int journal_fail[4];
static size_t journal_short;
static bool journal_nofile;
static bool journal_nomem;
static bool counting;
static unsigned allocations;

/* The C library's own, under the names it exports them for this. */
void *__libc_malloc(size_t n);
void *__libc_calloc(size_t n, size_t m);
void *__libc_realloc(void *p, size_t n);

/* Between before() and stop(): counts, and may say that there is none. */
static bool no_memory(void) {
        if (!counting)
                return false;
        allocations++;
        if (journal_nomem)
                errno = ENOMEM;
        return journal_nomem;
}

void *malloc(size_t n) {
        return no_memory() ? NULL : __libc_malloc(n);
}

void *calloc(size_t n, size_t m) {
        return no_memory() ? NULL : __libc_calloc(n, m);
}

void *realloc(void *p, size_t n) {
        return no_memory() ? NULL : __libc_realloc(p, n);
}

void *reallocarray(void *p, size_t n, size_t m) {
        size_t size;

        if (__builtin_mul_overflow(n, m, &size)) {
                errno = ENOMEM;
                return NULL;
        }
        return realloc(p, size);
}

/* The path in the test's directory for one of the journal's. */
static bool redirect(const char *path, char *ret, size_t size) {
        if (!journal_dir || strncmp(path, JOURNAL, strlen(JOURNAL)) != 0)
                return false;
        if ((size_t) snprintf(ret, size, "%s/%s%s", journal_dir, journal_away ? "away" : "j", path + strlen(JOURNAL)) >= size) {
                static const char m[] = "libsystemd-driver: path too long\n";
                (void) !write(2, m, sizeof m - 1);
                _exit(2);
        }
        return true;
}

/* Whether the address is one of the journal's, and if so the path in the
 * test's directory. It has to be as long as its path with the NUL, as
 * upstream's is. */
static bool redirect_address(const struct sockaddr *sa, socklen_t len, char *ret, size_t size) {
        const struct sockaddr_un *un = (const struct sockaddr_un*) sa;
        const size_t start = offsetof(struct sockaddr_un, sun_path);

        return sa && len > start && len <= sizeof *un && sa->sa_family == AF_UNIX && un->sun_path[0] == '/' &&
                strnlen(un->sun_path, len - start) + 1 + start == len &&
                redirect(un->sun_path, ret, size);
}

ssize_t sendmsg(int fd, const struct msghdr *m, int flags) {
        struct sockaddr_un un = { .sun_family = AF_UNIX };
        struct msghdr copy = *m;

        if (redirect_address(m->msg_name, m->msg_namelen, un.sun_path, sizeof un.sun_path)) {
                int e = journal_fail[0];

                memmove(journal_fail, journal_fail + 1, sizeof journal_fail - sizeof journal_fail[0]);
                journal_fail[3] = 0;
                if (e != 0) {
                        errno = e;
                        return -1;
                }
                copy.msg_name = &un;
                copy.msg_namelen = sizeof un;
        }
        return syscall(SYS_sendmsg, fd, &copy, flags);
}

int connect(int fd, const struct sockaddr *sa, socklen_t len) {
        struct sockaddr_un un = { .sun_family = AF_UNIX };
        char path[4096];
        int inode, r;

        if (!redirect_address(sa, len, path, sizeof path))
                return syscall(SYS_connect, fd, sa, len);

        /* The test's path may be too long for an address where the
         * journal's is not. */
        inode = syscall(SYS_openat, AT_FDCWD, path, O_PATH|O_CLOEXEC, 0);
        if (inode < 0)
                return -1;
        snprintf(un.sun_path, sizeof un.sun_path, "/proc/self/fd/%d", inode);
        r = syscall(SYS_connect, fd, &un, sizeof un);
        close(inode);
        return r;
}

static int open_at(int dir, const char *path, int flags, mode_t mode) {
        char other[4096];

        return syscall(SYS_openat, dir, redirect(path, other, sizeof other) ? other : path, flags, mode);
}

/* Every name the libraries may call it by. */
#define OPEN_MODE(flags)                                                \
        ({                                                              \
                mode_t _m = 0;                                          \
                if ((flags) & (O_CREAT|O_TMPFILE)) {                    \
                        va_list _ap;                                    \
                        va_start(_ap, flags);                           \
                        _m = va_arg(_ap, mode_t);                       \
                        va_end(_ap);                                    \
                }                                                       \
                _m;                                                     \
        })
int openat(int dir, const char *path, int flags, ...) { return open_at(dir, path, flags, OPEN_MODE(flags)); }
int openat64(int dir, const char *path, int flags, ...) { return open_at(dir, path, flags, OPEN_MODE(flags)); }
int open(const char *path, int flags, ...) { return open_at(AT_FDCWD, path, flags, OPEN_MODE(flags)); }
int open64(const char *path, int flags, ...) { return open_at(AT_FDCWD, path, flags, OPEN_MODE(flags)); }

/* Set for the header of a stream only. Upstream writes it with write(). */
static size_t short_write;

ssize_t write(int fd, const void *p, size_t n) {
        if (short_write > 0 && short_write < n)
                n = short_write;
        short_write = 0;
        return syscall(SYS_write, fd, p, n);
}

ssize_t writev(int fd, const struct iovec *iov, int n) {
        if (short_write > 0) {
                char bytes[64];
                size_t k = 0;

                /* As many bytes, from as many entries as it takes. */
                for (int i = 0; i < n; i++)
                        for (size_t j = 0; j < iov[i].iov_len && k < sizeof bytes; j++)
                                bytes[k++] = ((const char*) iov[i].iov_base)[j];
                return write(fd, bytes, k);
        }
        return syscall(SYS_writev, fd, iov, n);
}

/* Bytes in hex, or for many their number, a hash (FNV-1a) and both ends. */
static void content(const unsigned char *p, size_t n) {
        uint64_t h = 0xcbf29ce484222325;

        if (n <= 2048) {
                hex(p, n);
                return;
        }
        for (size_t k = 0; k < n; k++)
                h = (h ^ p[k]) * 0x100000001b3;
        printf("n=%zu h=%016llx ", n, (unsigned long long) h);
        hex(p, 64);
        printf("..");
        hex(p + n - 64, 64);
}

/* What arrived at the socket: every datagram, and of every descriptor with
 * it the seals and the content. */
static void journal_drain(void) {
        static unsigned char data[16 * 1024 * 1024 + 4096];

        for (;;) {
                union {
                        struct cmsghdr h;
                        char buf[CMSG_SPACE(sizeof(int) * 8)];
                } control;
                struct iovec iov = { data, sizeof data };
                struct msghdr mh = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = &control, .msg_controllen = sizeof control };
                ssize_t n = recvmsg(journal_socket, &mh, MSG_DONTWAIT|MSG_CMSG_CLOEXEC);

                if (n < 0) {
                        if (errno != EAGAIN)
                                die("recvmsg");
                        return;
                }
                printf("  message flags=%x ", mh.msg_flags & ~MSG_CMSG_CLOEXEC);
                content(data, n);
                for (struct cmsghdr *c = CMSG_FIRSTHDR(&mh); c; c = CMSG_NXTHDR(&mh, c)) {
                        size_t count = (c->cmsg_len - CMSG_LEN(0)) / sizeof(int);
                        int fds[8];

                        printf(" cmsg %d/%d", c->cmsg_level, c->cmsg_type);
                        if (c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS)
                                continue;
                        memcpy(fds, CMSG_DATA(c), count * sizeof(int));
                        for (size_t i = 0; i < count; i++) {
                                struct stat st;
                                void *p = NULL;
                                char link[64], name[64] = "";

                                if (fstat(fds[i], &st) < 0)
                                        die("fstat");
                                snprintf(link, sizeof link, "/proc/self/fd/%d", fds[i]);
                                (void) !readlink(link, name, sizeof name - 1);
                                printf(" fd %s mode=%o seals=%x at=%lld ", name, st.st_mode, fcntl(fds[i], F_GET_SEALS), (long long) lseek(fds[i], 0, SEEK_CUR));
                                if (st.st_size > 0) {
                                        p = mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fds[i], 0);
                                        if (p == MAP_FAILED)
                                                die("mmap");
                                }
                                content(p, st.st_size);
                                if (p)
                                        munmap(p, st.st_size);
                                close(fds[i]);
                        }
                }
                printf("\n");
        }
}

/* The three words of a location before "--", if they are there. */
static bool location(int *i, char *loc[3]) {
        bool has = strcmp(word(*i), "--") != 0;

        for (int k = 0; k < 3; k++)
                loc[k] = has ? str((*i)++, NULL) : NULL;
        if (strcmp(word((*i)++), "--") != 0) {
                fprintf(stderr, "libsystemd-driver: %s: -- expected\n", words[0]);
                exit(2);
        }
        return has;
}

/* A sending function is called between before() and after(), which prints
 * the result, errno, how often it allocated, where that is asked for, and
 * what arrived. */
static struct rlimit nofile;

static void before(int e) {
        if (getrlimit(RLIMIT_NOFILE, &nofile) < 0 ||
            (journal_nofile && setrlimit(RLIMIT_NOFILE, &(struct rlimit) { 0, nofile.rlim_max }) < 0))
                die("RLIMIT_NOFILE");
        allocations = 0;
        counting = true;
        errno = e;
}

/* The end of the call; returns errno. */
static int stop(void) {
        int e = errno;

        counting = false;
        short_write = 0;
        if (setrlimit(RLIMIT_NOFILE, &nofile) < 0)
                die("RLIMIT_NOFILE");
        return e;
}

static void after(int r, bool count) {
        int e = stop();

        printf("  r=%d errno=%d", r, e);
        if (count)
                printf(" allocations=%u", allocations);
        printf("\n");
        journal_drain();
}

/* The arguments of the formats: enough kinds for each case of
 * VA_FORMAT_ADVANCE(). */
#define FORMS(call)                                                                                     \
        switch (form) {                                                                                 \
        case 0: call("%s", s); break;                                                                   \
        case 1: call("MESSAGE=plain"); break;                                                           \
        case 2: call("MESSAGE=%m"); break;                                                              \
        case 3: call("A=%d%s", d, s); break;                                                            \
        case 4: call("A=%ld %lld %zu %jd %td", (long) d, (long long) d << 20, (size_t) d, (intmax_t) d, (ptrdiff_t) d); break; \
        case 5: call("A=%hhd %hd %c%c", d, d, 'x', 'y'); break;                                         \
        case 6: call("A=%f %g %.3Lf %a", d / 3.0, d * 1e10, (long double) d / 7, 0.5); break;           \
        case 7: call("A=%*d|%-*.*s|", d % 40, d, 12, 3, s); break;                                      \
        case 8: call("A=%p %%", (void*) (intptr_t) (d | 1)); break;                                     \
        case 9: call("A=%lc%ls", (wint_t) 'w', L"ide"); break;                                          \
        case 10: call("A=before %ls after", L"\u4e00"); break;                                          \
        case 11: call("A=%2$s %1$d", d, s); break;                                                      \
        case 12: call("%s\n \t\r\n", s); break;                                                         \
        case 13: call("A=%x %o %u %#lx %llu", d, d, d, (long) d, (unsigned long long) d); break;        \
        default: call("%s%s%s%s", s, s, s, s); break;                                                   \
        }

static void journal(void) {
        const char *c = words[0];
        char *loc[3];
        int r = 0, i;

        if (IS("journal_dir")) {
                struct sockaddr_un un = { .sun_family = AF_UNIX };
                char *path;

                journal_dir = str(1, NULL);
                if (asprintf(&path, "%s/j", journal_dir) < 0)
                        die("asprintf");
                if (mkdir(path, 0755) < 0 && errno != EEXIST)
                        die(path);
                if ((size_t) snprintf(un.sun_path, sizeof un.sun_path, "%s/socket", path) >= sizeof un.sun_path) {
                        errno = ENAMETOOLONG;
                        die(path);
                }
                unlink(un.sun_path);
                journal_socket = socket(AF_UNIX, SOCK_DGRAM|SOCK_CLOEXEC, 0);
                if (journal_socket < 0 || bind(journal_socket, (struct sockaddr*) &un, sizeof un) < 0)
                        die(un.sun_path);
                free(path);
        } else if (IS("journal_away"))
                journal_away = num(1);
        else if (IS("journal_fail"))
                for (i = 0; i < 4; i++)
                        journal_fail[i] = i + 1 < n_words ? num(i + 1) : 0;
        else if (IS("journal_nofile"))
                journal_nofile = num(1);
        else if (IS("journal_short"))
                journal_short = num(1);
        else if (IS("journal_nomem"))
                journal_nomem = num(1);
        else if (IS("progname"))
                program_invocation_short_name = str(1, NULL);
        else if (IS("journal_sendv")) {
                struct iovec iov[MAX_WORDS];
                bool has;
                int n = 0;

                i = 1;
                has = location(&i, loc);
                for (; i < n_words; i++, n++)
                        iov[n].iov_base = str(i, &iov[n].iov_len);
                before(77);
                if (has)
                        r = sd_journal_sendv_with_location(loc[0], loc[1], loc[2], iov, n);
                else
                        r = sd_journal_sendv(iov, n);
                after(r, true);
                while (n > 0)
                        free(iov[--n].iov_base);
        } else if (IS("journal_sendv_many")) {
                int n = num(1);
                struct iovec *iov = calloc(n + 1, sizeof *iov);
                size_t len;
                char *s = str(2, &len);

                for (i = 0; i < n; i++)
                        iov[i] = (struct iovec) { s, len };
                for (i = 0; i < num(3); i++) {
                        before(77);
                        r = sd_journal_sendv(iov, n);
                        after(r, true);
                        before(77);
                        r = sd_journal_sendv_with_location("CODE_FILE=f", "CODE_LINE=1", "f", iov, n);
                        after(r, true);
                }
                free(s);
                free(iov);
        } else if (IS("journal_sendv_null")) {
                before(77);
                r = sd_journal_sendv(NULL, num(1));
                after(r, true);
                before(77);
                r = sd_journal_sendv_with_location("CODE_FILE=f", "CODE_LINE=1", "f", NULL, num(1));
                after(r, true);
        } else if (IS("journal_print")) {
                int prio = num(1), e = num(2);
                bool has;

                i = 3;
                has = location(&i, loc);
                if (strcmp(word(i), "-") == 0) {
                        before(e);
                        r = has ? sd_journal_print_with_location(prio, loc[0], loc[1], loc[2], NULL) : sd_journal_print(prio, NULL);
                } else {
                        int form = num(i), d = num(i + 1);
                        char *s = str(i + 2, NULL);

                        before(e);
                        if (has) {
#define CALL(...) r = sd_journal_print_with_location(prio, loc[0], loc[1], loc[2], __VA_ARGS__)
                                FORMS(CALL)
#undef CALL
                        } else {
#define CALL(...) r = sd_journal_print(prio, __VA_ARGS__)
                                FORMS(CALL)
#undef CALL
                        }
                        free(s);
                }
                after(r, true);
        } else if (IS("journal_send")) {
                int e = num(1);
                bool has;

                i = 2;
                has = location(&i, loc);
                if (strcmp(word(i), "-") == 0) {
                        const char *none = NULL;

                        before(e);
                        r = has ? sd_journal_send_with_location(loc[0], loc[1], loc[2], none, NULL) : sd_journal_send(none, NULL);
                } else {
                        /* The form is in the middle: what comes after it is
                         * only found if its arguments are stepped over. */
                        int form = num(i), d = num(i + 1);
                        char *s = str(i + 2, NULL);

                        before(e);
                        if (has) {
#define CALL(...) r = sd_journal_send_with_location(loc[0], loc[1], loc[2], "FIRST=%d", 1, __VA_ARGS__, "N=%s%d", "last", 2, "E=%m", NULL)
                                FORMS(CALL)
#undef CALL
                        } else {
#define CALL(...) r = sd_journal_send(__VA_ARGS__, "N=%s%d", "last", 2, "E=%m", NULL)
                                FORMS(CALL)
#undef CALL
                        }
                        free(s);
                }
                after(r, false);
        } else if (IS("journal_perror")) {
                int e = num(1);
                bool has;
                char *s;

                i = 2;
                has = location(&i, loc);
                s = str(i, NULL);
                before(e);
                r = has ? sd_journal_perror_with_location(loc[0], loc[1], loc[2], s) : sd_journal_perror(s);
                after(r, true);
                free(s);
        } else if (IS("journal_stream") || IS("journal_stream_ns")) {
                bool ns = IS("journal_stream_ns");
                char *name = ns ? str(1, NULL) : NULL, *id = str(1 + ns, NULL), *path;
                int prio = num(2 + ns), prefix = num(3 + ns), dir, listener;
                struct sockaddr_un un = { .sun_family = AF_UNIX };

                /* Somebody listens where the function has to go. */
                if (asprintf(&path, "%s/j%s%s", journal_dir, name ? "." : "", name && !strchr(name, '/') ? name : "") < 0)
                        die("asprintf");
                if (mkdir(path, 0755) < 0 && errno != EEXIST && errno != ENAMETOOLONG)
                        die(path);
                dir = open(path, O_PATH|O_DIRECTORY|O_CLOEXEC);
                snprintf(un.sun_path, sizeof un.sun_path, "/proc/self/fd/%d/stdout", dir);
                unlink(un.sun_path);
                listener = socket(AF_UNIX, SOCK_STREAM|SOCK_CLOEXEC, 0);
                if (listener < 0 || (dir >= 0 && (bind(listener, (struct sockaddr*) &un, sizeof un) < 0 || listen(listener, 4) < 0)))
                        die(path);

                short_write = journal_short;
                journal_short = 0;
                before(77);
                if (ns)
                        r = sd_journal_stream_fd_with_namespace(name, id, prio, prefix);
                else
                        r = sd_journal_stream_fd(id, prio, prefix);
                stop();
                printf("  r=%d allocations=%u", r < 0 ? r : 0, allocations);
                if (r >= 0) {
                        static char data[64 * 1024];
                        int peer = accept4(listener, NULL, NULL, SOCK_CLOEXEC);
                        ssize_t n = 0, k;
                        char b;

                        if (peer < 0)
                                die("accept4");
                        printf(" fdflags=%d flags=%x reads=%zd", fcntl(r, F_GETFD), fcntl(r, F_GETFL), recv(r, &b, 1, MSG_DONTWAIT));
                        close(r);
                        while ((k = read(peer, data + n, sizeof data - n)) > 0)
                                n += k;
                        printf(" header ");
                        content((unsigned char*) data, n);
                        close(peer);
                }
                printf("\n");
                close(listener);
                unlink(un.sun_path);
                if (dir >= 0)
                        close(dir);
                free(path);
                free(name);
                free(id);
        } else {
                fprintf(stderr, "libsystemd-driver: unknown command %s\n", c);
                exit(2);
        }
        if (IS("journal_sendv") || IS("journal_print") || IS("journal_send") || IS("journal_perror"))
                for (i = 0; i < 3; i++)
                        free(loc[i]);
}

static void run(void) {
        const char *c = words[0];
        size_t n;
        char *s;
        int r;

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
        else if (IS("catalog_db"))
                cmd_catalog_db();
        else if (IS("sd_journal_get_catalog_for_message_id"))
                cmd_catalog();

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
        } else if (strncmp(c, "journal_", 8) == 0 || IS("progname"))
                journal();
        else {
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
