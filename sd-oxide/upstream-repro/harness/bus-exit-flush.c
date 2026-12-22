/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* For 35-bus-exit-flush.sh: a D-Bus client whose peer listens and never
 * accepts, attached to an event loop that a pending SIGTERM ends. Prints
 * how long sd_event_loop(3) took. With the argument "no-flush" it calls
 * sd_bus_set_close_on_exit(bus, false) first. Uses the public interface of
 * libsystemd only; the prototypes are repeated here so that the file needs
 * no header of the build. */

#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

typedef struct sd_bus sd_bus;
typedef struct sd_event sd_event;
int sd_event_default(sd_event **e);
int sd_event_add_signal(sd_event *e, void **s, int sig, void *callback, void *userdata);
int sd_event_loop(sd_event *e);
int sd_bus_new(sd_bus **bus);
int sd_bus_set_address(sd_bus *bus, const char *address);
int sd_bus_set_bus_client(sd_bus *bus, int b);
int sd_bus_set_close_on_exit(sd_bus *bus, int b);
int sd_bus_start(sd_bus *bus);
int sd_bus_attach_event(sd_bus *bus, sd_event *e, int priority);

static int check(int r, const char *what) {
        if (r < 0) {
                printf("%s: %s\n", what, strerror(-r));
                _exit(1);
        }
        return r;
}

int main(int argc, char **argv) {
        struct sockaddr_un sa = { .sun_family = AF_UNIX, .sun_path = "bus.sock" };
        struct timespec a, b;
        sd_event *e = NULL;
        sd_bus *bus = NULL;
        sigset_t ss;
        int fd, r;

        unlink(sa.sun_path);
        fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (fd < 0 || bind(fd, (struct sockaddr*) &sa, sizeof(sa)) < 0 || listen(fd, 8) < 0) {
                perror("listening socket");
                return 1;
        }

        sigemptyset(&ss);
        sigaddset(&ss, SIGTERM);
        sigprocmask(SIG_BLOCK, &ss, NULL);

        check(sd_event_default(&e), "sd_event_default");
        check(sd_event_add_signal(e, NULL, SIGTERM, NULL, NULL), "sd_event_add_signal");
        check(sd_bus_new(&bus), "sd_bus_new");
        check(sd_bus_set_address(bus, "unix:path=bus.sock"), "sd_bus_set_address");
        check(sd_bus_set_bus_client(bus, 1), "sd_bus_set_bus_client");
        if (argc > 1 && strcmp(argv[1], "no-flush") == 0)
                check(sd_bus_set_close_on_exit(bus, 0), "sd_bus_set_close_on_exit");
        check(sd_bus_start(bus), "sd_bus_start");
        check(sd_bus_attach_event(bus, e, 0), "sd_bus_attach_event");

        kill(getpid(), SIGTERM);
        clock_gettime(CLOCK_MONOTONIC, &a);
        r = sd_event_loop(e);
        clock_gettime(CLOCK_MONOTONIC, &b);
        printf("sd_event_loop() = %d after %lld s\n", r,
               (long long) ((b.tv_sec - a.tv_sec) + (b.tv_nsec - a.tv_nsec) / 1e9));
        return 0;
}
