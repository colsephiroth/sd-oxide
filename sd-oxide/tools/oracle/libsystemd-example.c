/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* A small socket-activated service that uses nothing of libsystemd but
 * sd-daemon and sd-id128, the way such a service would: it takes the
 * sockets it was passed, says what they are, reports its status, and
 * answers one connection. tools/libsystemd-programs.sh runs it under
 * systemd-socket-activate with v263's libsystemd.so.0 and with the Rust
 * one, and compares what it prints and what it sends. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

#include <systemd/sd-daemon.h>
#include <systemd/sd-id128.h>

int main(void) {
        char **names = NULL, buf[SD_ID128_UUID_STRING_MAX];
        sd_id128_t boot, app = SD_ID128_MAKE(c2,73,27,73,23,db,45,4e,a6,3b,b9,6e,79,b5,3e,97), id;
        uint64_t usec = 0;
        int n, r;

        n = sd_listen_fds_with_names(0, &names);
        printf("sd_listen_fds_with_names: %d\n", n);
        for (int i = 0; i < n; i++) {
                int fd = SD_LISTEN_FDS_START + i;
                printf("fd %d name=%s unix=%d stream=%d listening=%d inet=%d fifo=%d\n", i, names[i],
                       sd_is_socket_unix(fd, 0, -1, NULL, 0), sd_is_socket(fd, AF_UNSPEC, SOCK_STREAM, -1),
                       sd_is_socket(fd, AF_UNSPEC, 0, 1), sd_is_socket_inet(fd, AF_UNSPEC, 0, -1, 0), sd_is_fifo(fd, NULL));
        }
        /* a second call after unsetting gives 0 */
        printf("sd_listen_fds(1): %d\n", sd_listen_fds(1));
        printf("sd_listen_fds(0) again: %d\n", sd_listen_fds(0));

        r = sd_watchdog_enabled(0, &usec);
        printf("sd_watchdog_enabled: %d usec=%llu\n", r, (unsigned long long) usec);
        printf("sd_booted: %d\n", sd_booted());

        r = sd_id128_get_boot(&boot);
        printf("sd_id128_get_boot: %d %s\n", r, r < 0 ? "-" : sd_id128_to_uuid_string(boot, buf));
        r = sd_id128_get_boot_app_specific(app, &id);
        printf("sd_id128_get_boot_app_specific: %d %s\n", r, r < 0 ? "-" : SD_ID128_TO_STRING(id));
        r = sd_id128_get_machine(&id);
        printf("sd_id128_get_machine: %d\n", r);

        r = sd_notifyf(0, "READY=1\nSTATUS=Serving %d socket%s\nMAINPID=%s", n, n == 1 ? "" : "s", "self");
        printf("sd_notifyf: %d\n", r);

        if (n > 0 && sd_is_socket(SD_LISTEN_FDS_START, AF_UNSPEC, SOCK_STREAM, 1) > 0) {
                int c = accept(SD_LISTEN_FDS_START, NULL, NULL);
                if (c >= 0) {
                        static const char hello[] = "hello from the service\n";
                        if (write(c, hello, sizeof(hello) - 1) < 0)
                                perror("write");
                        /* hand the connection to the manager's fd store, as a service would */
                        r = sd_pid_notify_with_fds(0, 0, "FDSTORE=1\nFDNAME=conn", &c, 1);
                        printf("sd_pid_notify_with_fds: %d\n", r);
                        close(c);
                }
        }
        r = sd_notify(1, "STOPPING=1");
        printf("sd_notify: %d NOTIFY_SOCKET=%s\n", r, getenv("NOTIFY_SOCKET") ? "set" : "unset");
        return 0;
}
