/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* For 29-listen-fdnames-backslash.sh: what a socket-activated service sees.
 * Prints the result of sd_listen_fds_with_names(3) and the names. Uses
 * the public interface of libsystemd only; the prototype is repeated here
 * so that the file needs no header of the build. */

#include <stdio.h>

int sd_listen_fds_with_names(int unset_environment, char ***names);

int main(void) {
        char **names = NULL;
        int n = sd_listen_fds_with_names(0, &names);

        printf("sd_listen_fds_with_names() = %d\n", n);
        for (int i = 0; i < n; i++)
                printf("name of fd %d: \"%s\"\n", 3 + i, names[i]);
        return 0;
}
