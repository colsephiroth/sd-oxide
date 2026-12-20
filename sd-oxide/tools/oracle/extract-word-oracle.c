/* SPDX-License-Identifier: LGPL-2.1-or-later */
/*
 * Oracle for sd-oxide's word splitting: runs upstream's extract_first_word()
 * and extract_first_word_and_warn() from a systemd v263 build on cases read
 * from stdin. Build it with tools/oracle/build-extract-word-oracle.sh.
 *
 * Input, one case per line, fields separated by one space:
 *     MODE FLAGS SEPARATORS INPUT
 * MODE is P (extract_first_word) or A (extract_first_word_and_warn). FLAGS is
 * the ExtractFlags value in decimal. SEPARATORS is "-" for NULL or the bytes
 * in hex. INPUT is the bytes in hex, "-" for the empty string.
 *
 * Output, for each case, one line per call until a call returns 0 or fails
 * (at most 64 calls), then a line holding ".":
 *     W HEXWORD REST   a word ("-" for an empty word)
 *     D REST           no more words
 *     E REST           the call failed with -EINVAL
 * REST is the cursor afterwards as an offset into INPUT, or "N" for NULL.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "extract-word.h"
#include "log.h"

static char *unhex(const char *s) {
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

static void print_rest(const char *p, const char *input) {
        if (!p)
                printf("N\n");
        else
                printf("%td\n", p - input);
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;

        log_set_max_level(LOG_NULL);

        while (getline(&line, &cap, stdin) > 0) {
                char mode[2], sephex[1024], inhex[65536];
                unsigned flags;

                line[strcspn(line, "\n")] = 0;
                if (sscanf(line, "%1s %u %1023s %65535s", mode, &flags, sephex, inhex) != 4)
                        return EXIT_FAILURE;

                char *sep = strcmp(sephex, "-") == 0 ? NULL : unhex(sephex);
                char *input = unhex(inhex);
                const char *p = input;

                for (int call = 0; call < 64; call++) {
                        char *t = NULL;
                        int r;

                        if (mode[0] == 'A')
                                r = extract_first_word_and_warn(&p, &t, sep, flags, NULL, "oracle", 1, input);
                        else
                                r = extract_first_word(&p, &t, sep, flags);

                        if (r < 0) {
                                printf("E ");
                                print_rest(p, input);
                                break;
                        }
                        if (r == 0) {
                                printf("D ");
                                print_rest(p, input);
                                break;
                        }
                        printf("W ");
                        if (!*t)
                                printf("-");
                        for (const char *c = t; *c; c++)
                                printf("%02x", (unsigned char) *c);
                        printf(" ");
                        print_rest(p, input);
                        free(t);
                }
                printf(".\n");
                free(sep);
                free(input);
        }
        free(line);
        return EXIT_SUCCESS;
}
