/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* The oracle for crates/libsystemd/src/sd_path.rs: calls sd_path_lookup()
 * and sd_path_lookup_strv() of the libsystemd.so.0 it is run with, as told
 * on stdin, and prints what they return, a line for each command. It uses
 * the public interface only, so the same program runs on systemd v263's
 * library and on the Rust one.
 *
 * What the two functions answer depends on the environment, the user and
 * the working directory, so the commands set those in this process. Only
 * the real user ID is changed: the effective one stays, so that the files
 * the test made can still be read and the ID can be changed back.
 *
 * Commands, words separated by one space. STR is "-" for NULL, "=" for the
 * empty string, else the bytes in hex.
 *
 *     library            the path of the libsystemd.so.0 in use
 *     env NAME STR       setenv(), or unsetenv() for "-"
 *     uid N              setresuid(N, -1, -1)
 *     cd STR             chdir()
 *     gone STR           mkdir(), chdir() and rmdir(): a working directory
 *                        that is not there any more
 *     l TYPE STR         sd_path_lookup(TYPE, STR, &s)
 *     v TYPE STR         sd_path_lookup_strv(TYPE, STR, &l)
 *     ln TYPE STR        sd_path_lookup(TYPE, STR, NULL)
 *     vn TYPE STR        sd_path_lookup_strv(TYPE, STR, NULL)
 *
 * "l" prints the return value and the string, "v" the return value and the
 * strings of the list; a string is printed like STR, and "N" stands for a
 * list that is NULL. "env", "uid", "cd" and "gone" print 0 or the negative errno value.
 */

#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include "sd-path.h"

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

int main(void) {
        char *line = NULL;
        size_t size = 0;

        while (getline(&line, &size, stdin) >= 0) {
                char *w[4] = { NULL, NULL, NULL, NULL }, *save = NULL;
                int r;

                line[strcspn(line, "\n")] = 0;
                for (size_t i = 0; i < 4; i++)
                        w[i] = strtok_r(i == 0 ? line : NULL, " ", &save);
                if (!w[0])
                        continue;
                const char *cmd = w[0];

                if (strcmp(cmd, "library") == 0) {
                        Dl_info info;
                        void *f = dlsym(RTLD_DEFAULT, "sd_path_lookup");
                        if (!f || dladdr(f, &info) == 0 || !info.dli_fname)
                                return 2;
                        printf("%s", info.dli_fname);

                } else if (strcmp(cmd, "env") == 0 && w[1] && w[2]) {
                        char *v = unhex(w[2]);
                        r = v ? setenv(w[1], v, 1) : unsetenv(w[1]);
                        printf("%d", r < 0 ? -errno : 0);
                        free(v);

                } else if (strcmp(cmd, "uid") == 0 && w[1]) {
                        r = setresuid((uid_t) strtoul(w[1], NULL, 10), (uid_t) -1, (uid_t) -1);
                        printf("%d", r < 0 ? -errno : 0);

                } else if (strcmp(cmd, "cd") == 0 && w[1]) {
                        char *d = unhex(w[1]);
                        r = chdir(d ?: "/");
                        printf("%d", r < 0 ? -errno : 0);
                        free(d);

                } else if (strcmp(cmd, "gone") == 0 && w[1]) {
                        char *d = unhex(w[1]);
                        r = !d || mkdir(d, 0700) < 0 || chdir(d) < 0 || rmdir(d) < 0 ? -1 : 0;
                        printf("%d", r < 0 ? -errno : 0);
                        free(d);

                } else if ((strcmp(cmd, "l") == 0 || strcmp(cmd, "ln") == 0) && w[1] && w[2]) {
                        char *suffix = unhex(w[2]), *s = NULL;
                        r = sd_path_lookup(strtoull(w[1], NULL, 10), suffix, cmd[1] ? NULL : &s);
                        printf("%d ", r);
                        print_str(s);
                        free(s);
                        free(suffix);

                } else if ((strcmp(cmd, "v") == 0 || strcmp(cmd, "vn") == 0) && w[1] && w[2]) {
                        char *suffix = unhex(w[2]), **l = NULL;
                        r = sd_path_lookup_strv(strtoull(w[1], NULL, 10), suffix, cmd[1] ? NULL : &l);
                        printf("%d", r);
                        if (!l)
                                printf(" N");
                        else
                                for (char **i = l; *i; i++) {
                                        printf(" ");
                                        print_str(*i);
                                        free(*i);
                                }
                        free(l);
                        free(suffix);

                } else
                        return 2;

                printf("\n");
                fflush(stdout);
        }
        free(line);
        return 0;
}
