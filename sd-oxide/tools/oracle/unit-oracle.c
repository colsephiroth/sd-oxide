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
 *     deps
 *         What the unit's own files say it depends on: one line "TYPE NAME"
 *         for every dependency whose origin mask has UNIT_DEPENDENCY_FILE,
 *         and "RequiresMountsFor PATH" or "WantsMountsFor PATH" likewise.
 *         NAME and PATH are hex encoded, the order is the hashmaps'.
 *     conditions
 *         The unit's conditions and asserts in the order of the unit
 *         files: one line "Condition|Assert TYPE TRIGGER NEGATE PARAMETER",
 *         where TYPE is the name without that prefix (PathExists),
 *         TRIGGER and NEGATE are 0 or 1 and PARAMETER is hex encoded.
 *     serve DIR
 *         Listen on DIR/systemd/private the way the user manager listens
 *         on $XDG_RUNTIME_DIR/systemd/private (bus_init_private()), answer
 *         "ok -", and run the manager's event loop until the next line
 *         arrives on stdin. Meanwhile `XDG_RUNTIME_DIR=DIR systemctl --user
 *         show UNIT...` talks to this manager, the system one included.
 *         DIR/systemd must exist. A second "serve" keeps the first socket.
 *
 * These need no unit:
 *
 *     xescape BAD TEXT
 *         xescape(TEXT, BAD).
 *     cescape TEXT
 *         cescape(TEXT).
 *     shell-escape BAD TEXT
 *         shell_escape(TEXT, BAD).
 *     escape FLAGS TEXT
 *         unit_escape_setting(TEXT, FLAGS). FLAGS is decimal, the bits of
 *         UnitWriteFlags.
 *     concat FLAGS [TEXT...]
 *         unit_concat_strv() of the strings.
 *     continuations TEXT
 *         unit_escape_line_continuations(TEXT).
 *     dropin-file DIR UNIT LEVEL NAME
 *         drop_in_file(). LEVEL is decimal, or "-" for UINT_MAX. Answers
 *         "ok UNIT_DIR PATH", both hex encoded.
 *     umask MODE
 *         umask(MODE), MODE in octal. Answers "ok -".
 *     write-dropin DIR UNIT LEVEL NAME DATA
 *         write_drop_in(). Answers "ok -" or "err ERRNO".
 *
 * Output, one line per command: "ok HEX" ("ok -" for the empty string) or
 * "err ERRNO" with the positive errno value; "unit" and "load" answer
 * "ok -" or "err ERRNO". A command that needs a unit when none is selected
 * answers "nounit". "dump" prints the dump followed by a line holding only
 * ".", and so do "deps" and "conditions". Anything malformed ends the program with a failure.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#include "sd-bus.h"

#include "alloc-util.h"
#include "condition.h"
#include "dbus.h"
#include "dropin.h"
#include "escape.h"
#include "execute.h"
#include "fileio.h"
#include "hashmap.h"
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

static void print_hex(const char *s) {
        if (isempty(s))
                printf("-");
        else
                for (const char *c = s; *c; c++)
                        printf("%02x", (unsigned char) *c);
}

static void print_conditions(const char *prefix, Condition *list) {
        size_t n = 0, i = 0;
        Condition **v;

        /* The list is built by prepending. */
        LIST_FOREACH(conditions, c, list)
                n++;
        v = calloc(n + 1, sizeof(Condition*));
        if (!v)
                exit(EXIT_FAILURE);
        LIST_FOREACH(conditions, c, list)
                v[i++] = c;
        while (i > 0) {
                Condition *c = v[--i];
                printf("%s %s %d %d ", prefix, condition_type_to_string(c->type), c->trigger, c->negate);
                print_hex(c->parameter);
                printf("\n");
        }
        free(v);
}

static int on_stdin(sd_event_source *s, int fd, uint32_t revents, void *userdata) {
        *(bool*) userdata = true;
        return 0;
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

                } else if (streq(cmd, "deps")) {
                        if (!u) {
                                no_unit();
                                continue;
                        }
                        for (UnitDependency d = 0; d < _UNIT_DEPENDENCY_MAX; d++) {
                                UnitDependencyInfo di;
                                Unit *other;

                                HASHMAP_FOREACH_KEY(di.data, other, unit_get_dependencies(u, d))
                                        if (di.origin_mask & UNIT_DEPENDENCY_FILE) {
                                                printf("%s ", unit_dependency_to_string(d));
                                                print_hex(other->id);
                                                printf("\n");
                                        }
                        }
                        for (UnitMountDependencyType t = 0; t < _UNIT_MOUNT_DEPENDENCY_TYPE_MAX; t++) {
                                UnitDependencyInfo di;
                                const char *path;

                                HASHMAP_FOREACH_KEY(di.data, path, u->mounts_for[t])
                                        if (di.origin_mask & UNIT_DEPENDENCY_FILE) {
                                                printf("%s ", unit_mount_dependency_type_to_string(t));
                                                print_hex(path);
                                                printf("\n");
                                        }
                        }
                        printf(".\n");
                        fflush(stdout);

                } else if (streq(cmd, "conditions")) {
                        if (!u) {
                                no_unit();
                                continue;
                        }
                        print_conditions("Condition", u->conditions);
                        print_conditions("Assert", u->asserts);
                        printf(".\n");
                        fflush(stdout);

                } else if (streq(cmd, "serve")) {
                        _cleanup_free_ char *dir = unhex(field(&p));
                        sd_event_source *source = NULL;
                        bool stop = false;

                        if (m->private_listen_fd < 0) {
                                /* bus_init_private() listens only as PID 1 or as a user
                                 * manager, and then below the manager's runtime directory.
                                 * Let it see both for the length of the call. */
                                RuntimeScope saved_scope = m->runtime_scope;
                                char *saved_prefix = m->prefix[EXEC_DIRECTORY_RUNTIME];

                                m->runtime_scope = RUNTIME_SCOPE_USER;
                                m->prefix[EXEC_DIRECTORY_RUNTIME] = dir;
                                r = bus_init_private(m);
                                m->runtime_scope = saved_scope;
                                m->prefix[EXEC_DIRECTORY_RUNTIME] = saved_prefix;
                                if (r >= 0 && m->private_listen_fd < 0)
                                        r = -ENOTCONN;
                                if (r < 0) {
                                        answer(r, NULL);
                                        continue;
                                }
                        }

                        r = sd_event_add_io(m->event, &source, STDIN_FILENO, EPOLLIN, on_stdin, &stop);
                        if (r < 0) {
                                answer(r, NULL);
                                continue;
                        }
                        answer(0, NULL);
                        while (!stop)
                                if (sd_event_run(m->event, UINT64_MAX) < 0)
                                        return EXIT_FAILURE;
                        sd_event_source_disable_unref(source);

                } else if (streq(cmd, "xescape")) {
                        _cleanup_free_ char *bad = unhex(field(&p)), *text = unhex(field(&p));
                        _cleanup_free_ char *out = xescape(text, bad);

                        answer(out ? 0 : -ENOMEM, out);

                } else if (streq(cmd, "cescape")) {
                        _cleanup_free_ char *text = unhex(field(&p));
                        _cleanup_free_ char *out = cescape(text);

                        answer(out ? 0 : -ENOMEM, out);

                } else if (streq(cmd, "shell-escape")) {
                        _cleanup_free_ char *bad = unhex(field(&p)), *text = unhex(field(&p));
                        _cleanup_free_ char *out = shell_escape(text, bad);

                        answer(out ? 0 : -ENOMEM, out);

                } else if (streq(cmd, "escape")) {
                        UnitWriteFlags flags = (UnitWriteFlags) strtoul(field(&p), NULL, 10);
                        _cleanup_free_ char *text = unhex(field(&p)), *buf = NULL;
                        const char *out = unit_escape_setting(text, flags, &buf);

                        answer(out ? 0 : -ENOMEM, out);

                } else if (streq(cmd, "concat")) {
                        UnitWriteFlags flags = (UnitWriteFlags) strtoul(field(&p), NULL, 10);
                        char *l[65] = {};
                        size_t n = 0;

                        while (p && n < 64)
                                l[n++] = unhex(field(&p));
                        _cleanup_free_ char *out = unit_concat_strv(l, flags);
                        answer(out ? 0 : -ENOMEM, out);
                        while (n > 0)
                                free(l[--n]);

                } else if (streq(cmd, "continuations")) {
                        _cleanup_free_ char *text = unhex(field(&p));
                        _cleanup_free_ char *out = unit_escape_line_continuations(text);

                        answer(out ? 0 : -ENOMEM, out);

                } else if (streq(cmd, "dropin-file") || streq(cmd, "write-dropin")) {
                        _cleanup_free_ char *dir = unhex(field(&p)), *unit = unhex(field(&p));
                        const char *l = field(&p);
                        unsigned level = streq(l, "-") ? UINT_MAX : (unsigned) strtoul(l, NULL, 10);
                        _cleanup_free_ char *name = unhex(field(&p));

                        if (streq(cmd, "write-dropin")) {
                                _cleanup_free_ char *data = unhex(field(&p));

                                answer(write_drop_in(dir, unit, level, name, data), NULL);
                        } else {
                                _cleanup_free_ char *unit_dir = NULL, *path = NULL;

                                r = drop_in_file(dir, unit, level, name, &unit_dir, &path);
                                if (r < 0)
                                        answer(r, NULL);
                                else {
                                        printf("ok ");
                                        print_hex(unit_dir);
                                        printf(" ");
                                        print_hex(path);
                                        printf("\n");
                                        fflush(stdout);
                                }
                        }

                } else if (streq(cmd, "umask")) {
                        umask((mode_t) strtoul(field(&p), NULL, 8));
                        answer(0, NULL);

                } else
                        return EXIT_FAILURE;
        }

        free(line);
        if (owned)
                unit_free(u);
        manager_free(m);
        return EXIT_SUCCESS;
}
