/* SPDX-License-Identifier: LGPL-2.1-or-later */
/*
 * Oracle for sd-oxide's cgroup path helpers: runs the string functions of
 * upstream's src/basic/cgroup-util.c from a systemd v263 build on cases
 * read from stdin. Build it with tools/oracle/build-cgroup-oracle.sh.
 *
 * Input, one case per line: a command letter, then its arguments, separated
 * by one space. A string argument is its bytes in hex, "-" for the empty
 * string and "N" for NULL.
 *     e S    cg_escape                 n S    cg_needs_escape
 *     u S    cg_unescape               s S    cg_slice_to_path
 *     g S S  cg_get_path(path, suffix) c S    cg_split_spec
 *     h S S  cg_shift_path(cgroup, root)
 *     d S    cg_path_decode_unit       U S    cg_path_get_unit_full
 *     q S    cg_path_get_unit          p S    cg_path_get_unit_path
 *     r S    cg_path_runtime_scope     V S    cg_path_get_user_unit_full
 *     Q S    cg_path_get_user_unit     P S    cg_path_get_user_unit_path
 *     S S    cg_path_get_session       o S    cg_path_get_owner_uid
 *     l S    cg_path_get_slice         L S    cg_path_get_user_slice
 *     m S    cg_mask_from_string       M NUM  cg_mask_to_string
 *     i S    session_id_valid          k S    capsule_name_is_valid
 *     t K NUM  KIND_to_string          T K S  KIND_from_string
 * K is c (cgroup_controller), i (cgroup_io_limit_type), o
 * (managed_oom_mode) or p (managed_oom_preference).
 *
 * Output, one line per case: the return value, where the function has one
 * that is an int, then each string it gave, in hex as above. A function
 * that failed prints its return value alone.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "capsule-util.h"
#include "cgroup-util.h"
#include "log.h"
#include "login-util.h"
#include "runtime-scope.h"

static char *unhex(const char *s) {
        if (strcmp(s, "N") == 0)
                return NULL;
        size_t n = strcmp(s, "-") == 0 ? 0 : strlen(s) / 2;
        char *out = calloc(n + 1, 1);
        if (!out)
                exit(EXIT_FAILURE);
        for (size_t i = 0; i < n; i++) {
                unsigned v;
                if (sscanf(s + 2 * i, "%2x", &v) != 1)
                        exit(EXIT_FAILURE);
                out[i] = (char) v;
        }
        return out;
}

static void hex(const char *s) {
        if (!s) {
                printf(" N");
                return;
        }
        printf(" ");
        if (!*s)
                printf("-");
        for (const char *c = s; *c; c++)
                printf("%02x", (unsigned char) *c);
}

/* The result of a function that gives one string. */
static void one(int r, char *s) {
        printf("%d", r);
        if (r >= 0)
                hex(s);
        free(s);
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;

        log_set_max_level(LOG_NULL);

        while (getline(&line, &cap, stdin) > 0) {
                static char cmd[2], f1[70000], f2[70000];
                int nf;

                line[strcspn(line, "\n")] = 0;
                nf = sscanf(line, "%1s %69999s %69999s", cmd, f1, f2);
                if (nf < 2)
                        return EXIT_FAILURE;

                char *a = NULL, *b = NULL, *x = NULL, *y = NULL;
                int r;

                if (!strchr("MtT", cmd[0]))
                        a = unhex(f1);
                if (nf >= 3 && cmd[0] != 't')
                        b = unhex(f2);

                switch (cmd[0]) {
                case 'e':
                        r = cg_escape(a, &x);
                        one(r, x);
                        break;
                case 'n':
                        printf("%d", cg_needs_escape(a));
                        break;
                case 'u':
                        printf("%td", cg_unescape(a) - a);
                        break;
                case 's':
                        r = cg_slice_to_path(a, &x);
                        one(r, x);
                        break;
                case 'g':
                        r = cg_get_path(a, b, &x);
                        one(r, x);
                        break;
                case 'c':
                        r = cg_split_spec(a, &x, &y);
                        printf("%d", r);
                        if (r >= 0) {
                                hex(x);
                                hex(y);
                        }
                        free(x);
                        free(y);
                        break;
                case 'h': {
                        const char *shifted = NULL;
                        r = cg_shift_path(a, b, &shifted);
                        printf("%d", r);
                        if (r >= 0)
                                printf(" %td", shifted - a);
                        break;
                }
                case 'd':
                        r = cg_path_decode_unit(a, &x);
                        one(r, x);
                        break;
                case 'U':
                case 'V':
                        r = cmd[0] == 'U' ? cg_path_get_unit_full(a, &x, &y) : cg_path_get_user_unit_full(a, &x, &y);
                        printf("%d", r);
                        if (r >= 0) {
                                hex(x);
                                hex(y);
                        }
                        free(x);
                        free(y);
                        break;
                case 'q':
                        r = cg_path_get_unit(a, &x);
                        one(r, x);
                        break;
                case 'Q':
                        r = cg_path_get_user_unit(a, &x);
                        one(r, x);
                        break;
                case 'p':
                        r = cg_path_get_unit_path(a, &x);
                        one(r, x);
                        break;
                case 'P':
                        r = cg_path_get_user_unit_path(a, &x);
                        one(r, x);
                        break;
                case 'r':
                        printf("%d", cg_path_runtime_scope(a) == RUNTIME_SCOPE_USER);
                        break;
                case 'S':
                        r = cg_path_get_session(a, &x);
                        one(r, x);
                        break;
                case 'o': {
                        uid_t uid = 0;
                        r = cg_path_get_owner_uid(a, &uid);
                        printf("%d", r);
                        if (r >= 0)
                                printf(" %u", (unsigned) uid);
                        break;
                }
                case 'l':
                        r = cg_path_get_slice(a, &x);
                        one(r, x);
                        break;
                case 'L':
                        r = cg_path_get_user_slice(a, &x);
                        one(r, x);
                        break;
                case 'm': {
                        CGroupMask m = 0;
                        r = cg_mask_from_string(a, &m);
                        printf("%d", r);
                        if (r >= 0)
                                printf(" %u", (unsigned) m);
                        break;
                }
                case 'M':
                        r = cg_mask_to_string((CGroupMask) strtoul(f1, NULL, 10), &x);
                        one(r, x);
                        break;
                case 'i':
                        printf("%d", session_id_valid(a));
                        break;
                case 'k':
                        printf("%d", capsule_name_is_valid(a));
                        break;
                case 't': {
                        int v = nf >= 3 ? atoi(f2) : 0;
                        const char *s =
                                f1[0] == 'c' ? cgroup_controller_to_string(v) :
                                f1[0] == 'i' ? cgroup_io_limit_type_to_string(v) :
                                f1[0] == 'o' ? managed_oom_mode_to_string(v) :
                                               managed_oom_preference_to_string(v);
                        printf("0");
                        hex(s);
                        break;
                }
                case 'T':
                        printf("%d",
                               f1[0] == 'c' ? (int) cgroup_controller_from_string(b) :
                               f1[0] == 'i' ? (int) cgroup_io_limit_type_from_string(b) :
                               f1[0] == 'o' ? (int) managed_oom_mode_from_string(b) :
                                              (int) managed_oom_preference_from_string(b));
                        break;
                default:
                        return EXIT_FAILURE;
                }
                printf("\n");
                /* So that the last line shows the case before one that trips an assert(). */
                fflush(stdout);
                free(a);
                free(b);
        }
        free(line);
        return EXIT_SUCCESS;
}
