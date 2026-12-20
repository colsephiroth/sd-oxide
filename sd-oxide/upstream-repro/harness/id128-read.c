/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* For 28-id128-read-einval.sh: calls id128_read_at(), the function under
 * sd_id128_get_machine(), on a file given on the command line and prints
 * what it returns. sd_id128_get_machine() itself only reads
 * /etc/machine-id, which a test cannot replace without root; id128_read_at()
 * is exported by libsystemd-shared, and its prototype and flags
 * (src/libsystemd/sd-id128/id128-util.h) are repeated here so that the file
 * needs no private header. */

#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef union {
        uint8_t bytes[16];
        uint64_t qwords[2];
} sd_id128_t;

#define ID128_FORMAT_PLAIN (1 << 0)
#define ID128_REFUSE_NULL (1 << 3)

int id128_read_at(int dir_fd, const char *path, int flags, sd_id128_t *ret);

int main(int argc, char *argv[]) {
        sd_id128_t id;
        int r;

        if (argc != 2)
                return 2;
        /* the flags sd_id128_get_machine() passes */
        r = id128_read_at(AT_FDCWD, argv[1], ID128_FORMAT_PLAIN | ID128_REFUSE_NULL, &id);
        if (r < 0)
                printf("id128_read_at() = %d (-%s)\n", r,
                       r == -EUCLEAN ? "EUCLEAN" : r == -EINVAL ? "EINVAL" : r == -ENOPKG ? "ENOPKG" :
                       r == -ENOMEDIUM ? "ENOMEDIUM" : strerror(-r));
        else
                printf("id128_read_at() = %d\n", r);
        return 0;
}
