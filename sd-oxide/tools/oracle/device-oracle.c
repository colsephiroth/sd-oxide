/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The oracle of crates/libsystemd/tests/device_differential.rs: calls the
 * sd-device functions of the libsystemd.so.0 it is linked with, on the
 * devices of a directory that stands for "/".
 *
 * Reads commands from standard input, one per line, and answers each with
 * one line. Arguments are hex strings with an "x" in front.
 *
 *     root DIR                 the directory that stands for "/": its
 *                              "sys" is /sys, its "run" is /run, its
 *                              "other" is /other
 *     dev PATH CALL...         sd_device_new_from_syspath(PATH), then the
 *                              calls in their order
 *     num b|c|x MAJOR MINOR CALL...   sd_device_new_from_devnum()
 *     ss SUBSYSTEM SYSNAME CALL...    sd_device_new_from_subsystem_sysname()
 *     id ID CALL...            sd_device_new_from_device_id()
 *
 * A call is one of: syspath devpath sysname sysnum subsystem drvsub devtype
 * devnum driver devname ifindex diskseq id; "attr:NAME" and
 * "attrsize:NAME" (sd_device_get_sysattr_value() and the one with the
 * size); "up" (sd_device_get_parent(): the calls after it are on the
 * parent, if there is one); "top" (back to the device itself);
 * "pws:SUBSYSTEM:DEVTYPE" (sd_device_get_parent_with_subsystem_devtype(),
 * DEVTYPE "-" for NULL; prints the syspath of what it found).
 *
 * And for what udev's database says: "prop:NAME"
 * (sd_device_get_property_value()); "props" (every property, with
 * sd_device_get_property_first() and _next()); "pfirst" and "pnext" (one
 * step of that); "tags", "ctags" and "links" (every tag, current tag and
 * device link, sorted, because the library keeps them in no order);
 * "tfirst", "tnext", "cfirst", "cnext", "lfirst", "lnext" (one step:
 * "some" or "null"); "hastag:TAG" and "hasctag:TAG"; "init"
 * (sd_device_get_is_initialized()); "usec"
 * (sd_device_get_usec_initialized()). "sysattrs" (every name of
 * sd_device_get_sysattr_first() and _next(), sorted), "sfirst" and
 * "snext" (one step); "children" (every device of
 * sd_device_get_child_first() and _next(), as PATH>SYSPATH, sorted),
 * "kfirst" and "knext" (one step). The values of the properties TAGS,
 * CURRENT_TAGS and DEVLINKS are lists in that same unordered order: they
 * are printed with their items sorted.
 *
 * The answer is "new=R" and for each call " CALL=R", with ":VALUE" in hex
 * after a result that is not negative ("null" for a NULL string).
 *
 * How the directory stands for "/": the library's calls of open64(),
 * openat64(), readlinkat(), statx() and the others below go through this
 * program's functions of those names, which put DIR in front of "/",
 * "/sys/...", "/run/..." and "/other/...". The library walks a path from an open "/"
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
#include <inttypes.h>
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
        if (strcmp(path, "/") != 0 && !under(path, "/sys") && !under(path, "/run") && !under(path, "/other"))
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

/* "x" and the bytes in hex, as a new string. */
static char* hex_string(const char *s) {
        size_t n = strlen(s);
        char *out = malloc(2 * n + 2);

        if (!out)
                exit(2);
        out[0] = 'x';
        for (size_t i = 0; i < n; i++)
                sprintf(out + 1 + 2 * i, "%02x", (unsigned char) s[i]);
        out[2 * n + 1] = 0;
        return out;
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

static int compare_strings(const void *a, const void *b) {
        return strcmp(*(char* const*) a, *(char* const*) b);
}

/* The items of a list, sorted, with the separator between them again. */
static char* sorted_list(const char *value, char separator) {
        char *copy = strdup(value), *out = malloc(strlen(value) + 1), *items[4096], *p;
        size_t n = 0, at = 0;

        if (!copy || !out)
                exit(2);
        for (p = copy;; p++)
                if (p == copy || p[-1] == 0) {
                        char *end = strchr(p, separator);
                        if (n >= 4096)
                                exit(2);
                        items[n++] = p;
                        if (!end)
                                break;
                        *end = 0;
                        p = end;
                }
        qsort(items, n, sizeof(char*), compare_strings);
        for (size_t i = 0; i < n; i++) {
                if (i > 0)
                        out[at++] = separator;
                memcpy(out + at, items[i], strlen(items[i]));
                at += strlen(items[i]);
        }
        out[at] = 0;
        free(copy);
        return out;
}

/* A property's value as it is compared. */
static char* property_value(const char *key, const char *value) {
        if (strcmp(key, "TAGS") == 0 || strcmp(key, "CURRENT_TAGS") == 0)
                return sorted_list(value, ':');
        if (strcmp(key, "DEVLINKS") == 0)
                return sorted_list(value, ' ');
        return strdup(value);
}

static void put_property(const char *key, const char *value) {
        char *v, *both;

        if (!key) {
                printf("null");
                return;
        }
        v = property_value(key, value ?: "");
        if (!v || asprintf(&both, "%s=%s", key, v) < 0)
                exit(2);
        put_hex(both, strlen(both));
        free(both);
        free(v);
}

/* Every item of an iteration, sorted. */
static void put_sorted(const char *what, const char *first, const char* (*next)(sd_device*), sd_device *d) {
        char *items[4096];
        size_t n = 0;

        for (const char *s = first; s; s = next(d)) {
                if (n >= 4096 || !(items[n++] = strdup(s)))
                        exit(2);
        }
        qsort(items, n, sizeof(char*), compare_strings);
        printf(" %s=", what);
        for (size_t i = 0; i < n; i++) {
                if (i > 0)
                        printf(",");
                put_hex(items[i], strlen(items[i]));
                free(items[i]);
        }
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
        } else if (strcmp(what, "sysattrs") == 0)
                put_sorted(what, sd_device_get_sysattr_first(d), sd_device_get_sysattr_next, d);
        else if (strcmp(what, "sfirst") == 0)
                printf(" sfirst=%s", sd_device_get_sysattr_first(d) ? "some" : "null");
        else if (strcmp(what, "snext") == 0)
                printf(" snext=%s", sd_device_get_sysattr_next(d) ? "some" : "null");
        else if (strcmp(what, "kfirst") == 0)
                printf(" kfirst=%s", sd_device_get_child_first(d, NULL) ? "some" : "null");
        else if (strcmp(what, "knext") == 0)
                printf(" knext=%s", sd_device_get_child_next(d, NULL) ? "some" : "null");
        else if (strcmp(what, "children") == 0) {
                char *items[4096];
                const char *suffix = NULL;
                size_t n = 0;

                for (sd_device *c = sd_device_get_child_first(d, &suffix); c; c = sd_device_get_child_next(d, &suffix)) {
                        const char *path = NULL;
                        char *a, *b;
                        (void) sd_device_get_syspath(c, &path);
                        a = hex_string(suffix);
                        b = hex_string(path ?: "");
                        if (n >= 4096 || asprintf(&items[n++], "%s>%s", a, b) < 0)
                                exit(2);
                        free(a);
                        free(b);
                }
                /* In the order of the printed items. */
                qsort(items, n, sizeof(char*), compare_strings);
                printf(" children=");
                for (size_t i = 0; i < n; i++) {
                        printf("%s%s", i > 0 ? "," : "", items[i]);
                        free(items[i]);
                }
        } else if (strncmp(what, "prop:", 5) == 0) {
                char *name = unhex(what + 5), *v = NULL;
                r = sd_device_get_property_value(d, name, &s);
                if (r >= 0 && s)
                        v = property_value(name, s);
                put_string("prop", r, v);
                free(v);
                free(name);
        } else if (strcmp(what, "props") == 0) {
                const char *key, *value = NULL;
                bool first = true;
                printf(" props=");
                for (key = sd_device_get_property_first(d, &value); key; key = sd_device_get_property_next(d, &value)) {
                        if (!first)
                                printf(",");
                        first = false;
                        put_property(key, value);
                }
        } else if (strcmp(what, "pfirst") == 0 || strcmp(what, "pnext") == 0) {
                const char *key, *value = NULL;
                key = what[1] == 'f' ? sd_device_get_property_first(d, &value) : sd_device_get_property_next(d, &value);
                printf(" %s=", what);
                put_property(key, value);
        } else if (strcmp(what, "tags") == 0)
                put_sorted(what, sd_device_get_tag_first(d), sd_device_get_tag_next, d);
        else if (strcmp(what, "ctags") == 0)
                put_sorted(what, sd_device_get_current_tag_first(d), sd_device_get_current_tag_next, d);
        else if (strcmp(what, "links") == 0)
                put_sorted(what, sd_device_get_devlink_first(d), sd_device_get_devlink_next, d);
        else if (strcmp(what, "tfirst") == 0)
                printf(" tfirst=%s", sd_device_get_tag_first(d) ? "some" : "null");
        else if (strcmp(what, "tnext") == 0)
                printf(" tnext=%s", sd_device_get_tag_next(d) ? "some" : "null");
        else if (strcmp(what, "cfirst") == 0)
                printf(" cfirst=%s", sd_device_get_current_tag_first(d) ? "some" : "null");
        else if (strcmp(what, "cnext") == 0)
                printf(" cnext=%s", sd_device_get_current_tag_next(d) ? "some" : "null");
        else if (strcmp(what, "lfirst") == 0)
                printf(" lfirst=%s", sd_device_get_devlink_first(d) ? "some" : "null");
        else if (strcmp(what, "lnext") == 0)
                printf(" lnext=%s", sd_device_get_devlink_next(d) ? "some" : "null");
        else if (strncmp(what, "hastag:", 7) == 0) {
                char *tag = unhex(what + 7);
                printf(" hastag=%d", sd_device_has_tag(d, tag));
                free(tag);
        } else if (strncmp(what, "hasctag:", 8) == 0) {
                char *tag = unhex(what + 8);
                printf(" hasctag=%d", sd_device_has_current_tag(d, tag));
                free(tag);
        } else if (strcmp(what, "init") == 0)
                printf(" init=%d", sd_device_get_is_initialized(d));
        else if (strcmp(what, "usec") == 0) {
                uint64_t usec = 0;
                r = sd_device_get_usec_initialized(d, &usec);
                printf(" usec=%d", r);
                if (r >= 0)
                        printf(":%" PRIu64, usec);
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
                } else if ((strcmp(cmd, "dev") == 0 || strcmp(cmd, "id") == 0 || strcmp(cmd, "ss") == 0 || strcmp(cmd, "num") == 0) && arg) {
                        char *path = NULL, *what;
                        sd_device *device = NULL, *cur;
                        int r;

                        if (strcmp(cmd, "dev") == 0) {
                                path = unhex(arg);
                                r = sd_device_new_from_syspath(&device, path);
                        } else if (strcmp(cmd, "id") == 0) {
                                path = unhex(arg);
                                r = sd_device_new_from_device_id(&device, path);
                        } else if (strcmp(cmd, "ss") == 0) {
                                char *name = strtok_r(NULL, " ", &save);
                                if (!name)
                                        return 2;
                                path = unhex(arg);
                                name = unhex(name);
                                r = sd_device_new_from_subsystem_sysname(&device, path, name);
                                free(name);
                        } else {
                                char *major = strtok_r(NULL, " ", &save), *minor = strtok_r(NULL, " ", &save);
                                if (!major || !minor)
                                        return 2;
                                r = sd_device_new_from_devnum(&device, arg[0], makedev(strtoul(major, NULL, 10), strtoul(minor, NULL, 10)));
                        }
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
