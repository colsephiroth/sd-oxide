/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The oracle of crates/libsystemd/tests/device_differential.rs: calls the
 * sd-device functions of the libsystemd.so.0 it is linked with, on the
 * devices of a directory that stands for "/".
 *
 * Reads commands from standard input, one per line, and answers each with
 * one line. Arguments are hex strings with an "x" in front.
 *
 *     root DIR                 the directory that stands for "/": its
 *                              "sys" is /sys, its "other" is /other
 *     dev PATH CALL...         sd_device_new_from_syspath(PATH), then the
 *                              calls in their order
 *
 * A call is one of: syspath devpath sysname sysnum subsystem drvsub devtype
 * devnum driver devname ifindex diskseq id; "attr:NAME" and
 * "attrsize:NAME" (sd_device_get_sysattr_value() and the one with the
 * size); "up" (sd_device_get_parent(): the calls after it are on the
 * parent, if there is one); "top" (back to the device itself);
 * "pws:SUBSYSTEM:DEVTYPE" (sd_device_get_parent_with_subsystem_devtype(),
 * DEVTYPE "-" for NULL; prints the syspath of what it found).
 *
 * The answer is "new=R" and for each call " CALL=R", with ":VALUE" in hex
 * after a result that is not negative ("null" for a NULL string).
 *
 * How the directory stands for "/": the library's calls of open64(),
 * openat64(), readlinkat(), statx() and the others below go through this
 * program's functions of those names, which put DIR in front of "/",
 * "/sys/..." and "/other/...". The library walks a path from an open "/"
 * down, so with "/" opened as DIR every step stays in DIR. Going up from
 * "/" itself would leave DIR; the test has no path that does. fstatfs64()
 * says "sysfs" for everything under DIR/sys.
 *
 * Build: tools/oracle/build-device-oracle.sh BUILD_DIR OUTPUT. */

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
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <sys/types.h>
#include <unistd.h>

#include "sd-device.h"

#define SYSFS_MAGIC 0x62656572

static char root[4096];

static bool under(const char *path, const char *dir) {
        size_t n = strlen(dir);
        return strncmp(path, dir, n) == 0 && (path[n] == '/' || path[n] == 0);
}

/* The file under the test's root that an absolute path names. Other paths
 * stay what they are. */
static const char* redirect(const char *path, char buf[static 8192]) {
        if (root[0] == 0 || path[0] != '/')
                return path;
        if (strcmp(path, "/") != 0 && !under(path, "/sys") && !under(path, "/other"))
                return path;
        if ((size_t) snprintf(buf, 8192, "%s%s", root, path) >= 8192) {
                errno = ENAMETOOLONG;
                return NULL;
        }
        return buf;
}

#define REAL(name) \
        static typeof(name) *real; \
        if (!real) \
                real = dlsym(RTLD_NEXT, #name)

int open64(const char *path, int flags, ...) {
        char buf[8192];
        va_list ap;
        mode_t mode;
        REAL(open64);
        va_start(ap, flags);
        mode = va_arg(ap, mode_t);
        va_end(ap);
        path = redirect(path, buf);
        return path ? real(path, flags, mode) : -1;
}

int openat64(int fd, const char *path, int flags, ...) {
        char buf[8192];
        va_list ap;
        mode_t mode;
        REAL(openat64);
        va_start(ap, flags);
        mode = va_arg(ap, mode_t);
        va_end(ap);
        path = redirect(path, buf);
        return path ? real(fd, path, flags, mode) : -1;
}

FILE* fopen64(const char *path, const char *mode) {
        char buf[8192];
        REAL(fopen64);
        path = redirect(path, buf);
        return path ? real(path, mode) : NULL;
}

DIR* opendir(const char *path) {
        char buf[8192];
        REAL(opendir);
        path = redirect(path, buf);
        return path ? real(path) : NULL;
}

ssize_t readlinkat(int fd, const char *path, char *target, size_t size) {
        char buf[8192];
        REAL(readlinkat);
        path = redirect(path, buf);
        return path ? real(fd, path, target, size) : -1;
}

ssize_t readlink(const char *path, char *target, size_t size) {
        char buf[8192];
        REAL(readlink);
        path = redirect(path, buf);
        return path ? real(path, target, size) : -1;
}

int faccessat(int fd, const char *path, int mode, int flags) {
        char buf[8192];
        REAL(faccessat);
        path = redirect(path, buf);
        return path ? real(fd, path, mode, flags) : -1;
}

int access(const char *path, int mode) {
        char buf[8192];
        REAL(access);
        path = redirect(path, buf);
        return path ? real(path, mode) : -1;
}

int statx(int fd, const char *restrict path, int flags, unsigned mask, struct statx *restrict stx) {
        char buf[8192];
        REAL(statx);
        path = redirect(path, buf);
        return path ? real(fd, path, flags, mask, stx) : -1;
}

int fstatat64(int fd, const char *restrict path, struct stat64 *restrict st, int flags) {
        char buf[8192];
        REAL(fstatat64);
        path = redirect(path, buf);
        return path ? real(fd, path, st, flags) : -1;
}

int stat64(const char *restrict path, struct stat64 *restrict st) {
        char buf[8192];
        REAL(stat64);
        path = redirect(path, buf);
        return path ? real(path, st) : -1;
}

int statfs64(const char *path, struct statfs64 *st) {
        char buf[8192];
        REAL(statfs64);
        path = redirect(path, buf);
        return path ? real(path, st) : -1;
}

/* Everything under the root's "sys" is sysfs. */
int fstatfs64(int fd, struct statfs64 *st) {
        char link[64], target[8192], sys[8192];
        ssize_t n;
        int r;
        REAL(fstatfs64);

        r = real(fd, st);
        if (r < 0 || root[0] == 0)
                return r;
        snprintf(link, sizeof(link), "/proc/self/fd/%d", fd);
        n = syscall(SYS_readlinkat, AT_FDCWD, link, target, sizeof(target) - 1);
        if (n < 0)
                return r;
        target[n] = 0;
        snprintf(sys, sizeof(sys), "%s/sys", root);
        if (under(target, sys))
                st->f_type = SYSFS_MAGIC;
        return r;
}

/* A hex string starts with an "x", so that the empty one is a word too. */
static char* unhex(const char *s) {
        size_t n;
        char *out;

        if (s[0] != 'x')
                exit(2);
        s++;
        n = strlen(s) / 2;
        out = malloc(n + 1);
        if (!out)
                exit(2);
        for (size_t i = 0; i < n; i++) {
                unsigned v;
                if (sscanf(s + 2 * i, "%2x", &v) != 1)
                        exit(2);
                out[i] = (char) v;
        }
        out[n] = 0;
        return out;
}

static void put_hex(const char *s, size_t n) {
        printf("x");
        for (size_t i = 0; i < n; i++)
                printf("%02x", (unsigned char) s[i]);
}

static void put_string(const char *call, int r, const char *s) {
        printf(" %s=%d", call, r);
        if (r < 0)
                return;
        printf(":");
        if (s)
                put_hex(s, strlen(s));
        else
                printf("null");
}

static void call(sd_device *top, sd_device **cur, char *what) {
        sd_device *d = *cur;
        const char *s = NULL;
        int r;

        if (strcmp(what, "syspath") == 0) {
                r = sd_device_get_syspath(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "devpath") == 0) {
                r = sd_device_get_devpath(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "sysname") == 0) {
                r = sd_device_get_sysname(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "sysnum") == 0) {
                r = sd_device_get_sysnum(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "subsystem") == 0) {
                r = sd_device_get_subsystem(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "drvsub") == 0) {
                r = sd_device_get_driver_subsystem(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "devtype") == 0) {
                r = sd_device_get_devtype(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "driver") == 0) {
                r = sd_device_get_driver(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "devname") == 0) {
                r = sd_device_get_devname(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "devnum") == 0) {
                dev_t devnum = 0;
                r = sd_device_get_devnum(d, &devnum);
                printf(" devnum=%d", r);
                if (r >= 0)
                        printf(":%u:%u", major(devnum), minor(devnum));
        } else if (strcmp(what, "ifindex") == 0) {
                int ifindex = 0;
                r = sd_device_get_ifindex(d, &ifindex);
                printf(" ifindex=%d", r);
                if (r >= 0)
                        printf(":%d", ifindex);
        } else if (strcmp(what, "diskseq") == 0) {
                uint64_t diskseq = 0;
                r = sd_device_get_diskseq(d, &diskseq);
                printf(" diskseq=%d", r);
                if (r >= 0)
                        printf(":%llu", (unsigned long long) diskseq);
        } else if (strcmp(what, "id") == 0) {
                r = sd_device_get_device_id(d, &s);
                put_string(what, r, s);
        } else if (strcmp(what, "up") == 0) {
                sd_device *parent = NULL;
                r = sd_device_get_parent(d, &parent);
                printf(" up=%d", r);
                if (r >= 0)
                        *cur = parent;
        } else if (strcmp(what, "top") == 0) {
                printf(" top");
                *cur = top;
        } else if (strncmp(what, "attr:", 5) == 0) {
                char *name = unhex(what + 5);
                r = sd_device_get_sysattr_value(d, name, &s);
                put_string("attr", r, s);
                free(name);
        } else if (strncmp(what, "attrsize:", 9) == 0) {
                char *name = unhex(what + 9);
                size_t size = 0;
                r = sd_device_get_sysattr_value_with_size(d, name, &s, &size);
                printf(" attrsize=%d", r);
                if (r >= 0) {
                        printf(":");
                        put_hex(s, size);
                }
                free(name);
        } else if (strncmp(what, "pws:", 4) == 0) {
                char *colon = strchr(what + 4, ':');
                char *subsystem, *devtype = NULL;
                sd_device *found = NULL;

                if (!colon)
                        exit(2);
                *colon = 0;
                subsystem = unhex(what + 4);
                if (strcmp(colon + 1, "-") != 0)
                        devtype = unhex(colon + 1);
                r = sd_device_get_parent_with_subsystem_devtype(d, subsystem, devtype, &found);
                if (r >= 0)
                        sd_device_get_syspath(found, &s);
                put_string("pws", r, s);
                free(subsystem);
                free(devtype);
        } else
                exit(2);
}

int main(void) {
        static char line[1 << 20];

        while (fgets(line, sizeof(line), stdin)) {
                char *save = NULL, *cmd, *arg;

                line[strcspn(line, "\n")] = 0;
                cmd = strtok_r(line, " ", &save);
                if (!cmd)
                        continue;
                arg = strtok_r(NULL, " ", &save);

                if (strcmp(cmd, "root") == 0 && arg) {
                        char *dir = unhex(arg);
                        snprintf(root, sizeof(root), "%s", dir);
                        free(dir);
                        printf("ok");
                } else if (strcmp(cmd, "dev") == 0 && arg) {
                        char *path = unhex(arg), *what;
                        sd_device *device = NULL, *cur;
                        int r;

                        r = sd_device_new_from_syspath(&device, path);
                        printf("new=%d", r);
                        cur = device;
                        while (r >= 0 && (what = strtok_r(NULL, " ", &save)))
                                call(device, &cur, what);
                        sd_device_unref(device);
                        free(path);
                } else
                        return 2;
                printf("\n");
                fflush(stdout);
        }
        return 0;
}
