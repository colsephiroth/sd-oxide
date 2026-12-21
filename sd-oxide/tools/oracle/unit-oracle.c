/* SPDX-License-Identifier: LGPL-2.1-or-later */
/*
 * Oracle for sd-oxide's unit loading: a systemd v263 manager in test mode
 * (MANAGER_TEST_RUN_MINIMAL, as upstream's src/test/test-unit-name.c and
 * test-load-fragment.c use it), driven by commands read from stdin. It runs
 * no jobs and needs neither root nor a booted systemd. Build it with
 * tools/oracle/build-unit-oracle.sh.
 *
 *     sd-oxide-unit-oracle --system|--user
 *
 * The manager finds unit files the way the real one does, so set
 * $SYSTEMD_UNIT_PATH to a scratch tree. The user manager needs
 * $XDG_RUNTIME_DIR.
 *
 * Commands, one per line, fields separated by one space. Every NAME, TEXT,
 * path and string is hex encoded. "-" stands for the empty string, except
 * in the fields marked "or -", where it stands for NULL and "=" for the
 * empty string. MAX is decimal, or "-" for LONG_LINE_MAX, which is what
 * unit_full_printf() passes.
 *
 *     unit NAME [FRAGMENT]
 *         Make a unit of that name without loading anything
 *         (unit_new_for_name()) and select it. FRAGMENT, if given, becomes
 *         its fragment path. A name the manager already has a unit for
 *         fails with EEXIST; "load" selects that unit.
 *     load NAME
 *         Load the unit from the unit path (manager_load_unit()) and select it.
 *     full MAX TEXT
 *         unit_full_printf_full(unit, TEXT, MAX).
 *     name TEXT
 *         unit_name_printf(unit, TEXT).
 *     install SCOPE NAME DEFAULT_INSTANCE ROOT TEXT
 *         install_name_printf() for an InstallInfo with that name, default
 *         instance (or -) and root directory (or -). SCOPE is system, user
 *         or global.
 *     generic MAX ROOT TEXT
 *         specifier_printf() with system_and_tmp_specifier_table and that
 *         root directory (or -).
 *     dump
 *         unit_dump() of the selected unit.
 *
 * Output, one line per command: "ok HEX" ("ok -" for the empty string) or
 * "err ERRNO" with the positive errno value; "unit" and "load" answer
 * "ok -" or "err ERRNO". A command that needs a unit when none is selected
 * answers "nounit". "dump" prints the dump followed by a line holding only
 * ".". Anything malformed ends the program with a failure.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sd-bus.h"

#include "alloc-util.h"
#include "fileio.h"
#include "install.h"
#include "install-printf.h"
#include "log.h"
#include "manager.h"
#include "runtime-scope.h"
#include "specifier.h"
#include "string-util.h"
#include "unit.h"
#include "unit-name.h"
#include "unit-printf.h"
#include "unit-serialize.h"

static char *unhex(const char *s) {
        size_t n = streq(s, "-") ? 0 : strlen(s) / 2;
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

static char *unhex_or_null(const char *s) {
        if (streq(s, "-"))
                return NULL;
        return unhex(streq(s, "=") ? "-" : s);
}

static void no_unit(void) {
        printf("nounit\n");
        fflush(stdout);
}

static void answer(int r, const char *s) {
        if (r < 0)
                printf("err %d\n", -r);
        else {
                printf("ok ");
                if (isempty(s))
                        printf("-");
                else
                        for (const char *c = s; *c; c++)
                                printf("%02x", (unsigned char) *c);
                printf("\n");
        }
        fflush(stdout);
}

/* Splits off the next space separated field. */
static char *field(char **p) {
        char *s = *p;
        if (!s)
                exit(EXIT_FAILURE);
        char *e = strchr(s, ' ');
        if (e) {
                *e = 0;
                *p = e + 1;
        } else
                *p = NULL;
        return s;
}

int main(int argc, char *argv[]) {
        RuntimeScope scope;
        Manager *m = NULL;
        Unit *u = NULL;
        bool owned = false; /* u came from "unit", so it is ours to free */
        char *line = NULL;
        size_t cap = 0;
        int r;

        if (argc != 2)
                return EXIT_FAILURE;
        if (streq(argv[1], "--system"))
                scope = RUNTIME_SCOPE_SYSTEM;
        else if (streq(argv[1], "--user"))
                scope = RUNTIME_SCOPE_USER;
        else
                return EXIT_FAILURE;

        log_set_max_level(LOG_NULL);

        r = manager_new(scope, MANAGER_TEST_RUN_MINIMAL, &m);
        if (r < 0) {
                fprintf(stderr, "manager_new: %s\n", strerror(-r));
                return EXIT_FAILURE;
        }
        r = manager_startup(m, /* serialization= */ NULL, /* fds= */ NULL, /* named_listen_fds= */ NULL, /* root= */ NULL);
        if (r < 0) {
                fprintf(stderr, "manager_startup: %s\n", strerror(-r));
                return EXIT_FAILURE;
        }

        while (getline(&line, &cap, stdin) > 0) {
                char *p = line;

                line[strcspn(line, "\n")] = 0;
                const char *cmd = field(&p);

                if (streq(cmd, "unit")) {
                        _cleanup_free_ char *name = unhex(field(&p));

                        if (owned)
                                unit_free(u);
                        u = NULL;
                        owned = false;

                        UnitType t = unit_name_to_type(name);
                        if (t < 0) {
                                answer(-EINVAL, NULL);
                                continue;
                        }
                        r = unit_new_for_name(m, unit_vtable[t]->object_size, name, &u);
                        if (r >= 0) {
                                owned = true;
                                if (p)
                                        u->fragment_path = unhex(field(&p));
                        }
                        answer(r, NULL);

                } else if (streq(cmd, "load")) {
                        _cleanup_free_ char *name = unhex(field(&p));

                        if (owned)
                                unit_free(u);
                        u = NULL;
                        owned = false;

                        r = manager_load_unit(m, name, /* path= */ NULL, /* e= */ NULL, &u);
                        answer(r, NULL);

                } else if (streq(cmd, "full")) {
                        const char *max = field(&p);
                        _cleanup_free_ char *text = unhex(field(&p)), *out = NULL;

                        if (!u) {
                                no_unit();
                                continue;
                        }
                        r = unit_full_printf_full(u, text, streq(max, "-") ? LONG_LINE_MAX : strtoull(max, NULL, 10), &out);
                        answer(r, out);

                } else if (streq(cmd, "name")) {
                        _cleanup_free_ char *text = unhex(field(&p)), *out = NULL;

                        if (!u) {
                                no_unit();
                                continue;
                        }
                        r = unit_name_printf(u, text, &out);
                        answer(r, out);

                } else if (streq(cmd, "install")) {
                        const char *s = field(&p);
                        RuntimeScope is = runtime_scope_from_string(s);
                        _cleanup_free_ char *name = unhex(field(&p));
                        _cleanup_free_ char *instance = unhex_or_null(field(&p)), *root = unhex_or_null(field(&p)),
                                *text = unhex(field(&p)), *out = NULL;
                        InstallInfo info = {
                                .name = name,
                                .default_instance = instance,
                                .root = root,
                        };

                        if (is < 0)
                                return EXIT_FAILURE;
                        r = install_name_printf(is, &info, text, &out);
                        answer(r, out);

                } else if (streq(cmd, "generic")) {
                        const char *max = field(&p);
                        _cleanup_free_ char *root = unhex_or_null(field(&p)), *text = unhex(field(&p)), *out = NULL;

                        r = specifier_printf(text, streq(max, "-") ? LONG_LINE_MAX : strtoull(max, NULL, 10),
                                             system_and_tmp_specifier_table, root, NULL, &out);
                        answer(r, out);

                } else if (streq(cmd, "dump")) {
                        if (!u) {
                                no_unit();
                                continue;
                        }
                        unit_dump(u, stdout, "");
                        printf(".\n");
                        fflush(stdout);

                } else
                        return EXIT_FAILURE;
        }

        free(line);
        if (owned)
                unit_free(u);
        manager_free(m);
        return EXIT_SUCCESS;
}
