/* SPDX-License-Identifier: LGPL-2.1-or-later */
/*
 * A systemd user manager in test mode (MANAGER_TEST_RUN_MINIMAL, as
 * upstream's src/test/test-load-fragment.c makes one) that loads the units
 * named on its command line, listens on $XDG_RUNTIME_DIR/systemd/private
 * like a real user manager (bus_init_private()) and serves D-Bus requests
 * until its stdin is closed. It starts nothing and needs neither root nor a
 * booted systemd, so the stock `systemctl --user show` of the same build can
 * read properties of loaded, never started units from it.
 *
 * For reproducers whose code is only reached through the manager's D-Bus
 * property getters. Built by lib.sh against libsystemd-core and
 * libsystemd-shared of the build directory under test.
 *
 *     user-manager UNIT...
 *
 * Prints "ready" once it listens.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <unistd.h>

#include "sd-bus.h"
#include "sd-event.h"

#include "dbus.h"
#include "manager.h"
#include "runtime-scope.h"
#include "unit.h"

static int on_stdin(sd_event_source *s, int fd, uint32_t revents, void *userdata) {
        return sd_event_exit(sd_event_source_get_event(s), 0);
}

int main(int argc, char *argv[]) {
        Manager *m = NULL;
        int r;

        r = manager_new(RUNTIME_SCOPE_USER, MANAGER_TEST_RUN_MINIMAL, &m);
        if (r < 0) {
                fprintf(stderr, "manager_new: %s\n", strerror(-r));
                return EXIT_FAILURE;
        }
        r = manager_startup(m, /* serialization= */ NULL, /* fds= */ NULL, /* named_listen_fds= */ NULL, /* root= */ NULL);
        if (r < 0) {
                fprintf(stderr, "manager_startup: %s\n", strerror(-r));
                return EXIT_FAILURE;
        }

        for (int i = 1; i < argc; i++) {
                Unit *u;

                r = manager_load_unit(m, argv[i], /* path= */ NULL, /* e= */ NULL, &u);
                if (r < 0) {
                        fprintf(stderr, "manager_load_unit(%s): %s\n", argv[i], strerror(-r));
                        return EXIT_FAILURE;
                }
        }

        r = bus_init_private(m);
        if (r < 0 || m->private_listen_fd < 0) {
                fprintf(stderr, "bus_init_private failed\n");
                return EXIT_FAILURE;
        }

        r = sd_event_add_io(m->event, NULL, STDIN_FILENO, EPOLLIN, on_stdin, NULL);
        if (r < 0) {
                fprintf(stderr, "sd_event_add_io: %s\n", strerror(-r));
                return EXIT_FAILURE;
        }

        puts("ready");
        fflush(stdout);

        r = sd_event_loop(m->event);
        manager_free(m);
        return r < 0 ? EXIT_FAILURE : EXIT_SUCCESS;
}
