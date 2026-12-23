/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* An oracle for the Table of src/shared/format-table.c. It reads a
 * description of one or more tables from stdin, builds each with the real
 * table_new_raw()/table_add_cell()/table_set_width()/table_print_full(),
 * and writes the rendered bytes back, length-framed, so the differential
 * test can split them per case.
 *
 * The WIDTH field of each case is passed straight to table_set_width(): 0
 * means "as wide as necessary" (no shrinking), while a non-zero value sizes
 * the table to that console width, exercising the weight-based shrink/expand
 * and ellipsization paths. Cell types are limited to the plain string and
 * integer types (cells may carry multibyte UTF-8, to exercise console-width
 * and UTF-8-safe truncation). Each cell's alignment (align_percent) is
 * exercised too: either left at the type/inherited default, or set
 * explicitly with table_set_align_percent() right after the cell is added.
 *
 * Input grammar (bytes, read strictly sequentially):
 *
 *   For each case, a control line
 *       case <N_COLUMNS> <WIDTH> <HEADER:0|1> <N_ROWS>\n
 *   then N_ROWS * N_COLUMNS cells in row-major order, each as
 *       cell <TYPE> <BYTE_LEN> [<ALIGN_PERCENT>]\n
 *       <BYTE_LEN bytes><\n>
 *   where TYPE is one of: nul str hdr int u32 u64 i64 uint. For str/hdr the
 *   bytes are the cell string; for the numeric types they are the decimal
 *   text of the value; nul (length 0) adds a cell with NULL data, which
 *   upstream patches to TABLE_EMPTY. The optional third field ALIGN_PERCENT
 *   (0…100), when present, is applied with table_set_align_percent() after
 *   the cell is added; when absent, the cell keeps the default alignment
 *   table_add_cell_full() gives it (the previous row's cell in the same
 *   column, else left/0). This third field is backward-compatible: older
 *   two-field cell lines still parse and exercise the default.
 *
 * Output: for each case
 *       #out <LEN>\n
 *       <LEN bytes>
 * with no trailing newline of its own after the payload.
 */

#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "format-table.h"

static void die(const char *msg) {
        fprintf(stderr, "table-oracle: %s\n", msg);
        exit(1);
}

/* Read exactly n bytes from stdin into buf. */
static void read_exact(void *buf, size_t n) {
        if (n == 0)
                return;
        if (fread(buf, 1, n, stdin) != n)
                die("short read on payload");
}

/* Consume one byte and require it to be '\n'. */
static void expect_newline(void) {
        int c = getchar();
        if (c != '\n')
                die("expected newline after payload");
}

int main(void) {
        /* Keep the output plain and deterministic regardless of where we
         * run: no colour, no hyperlinks. SYSTEMD_UTF8=1 pins is_locale_utf8()
         * to true so ellipsization (which is locale-dependent for pure-ASCII
         * cells) does not vary with the ambient locale. */
        setenv("SYSTEMD_COLORS", "0", 1);
        setenv("NO_COLOR", "1", 1);
        setenv("SYSTEMD_URLIFY", "0", 1);
        setenv("SYSTEMD_UTF8", "1", 1);
        unsetenv("COLUMNS");

        for (;;) {
                char line[256];
                if (!fgets(line, sizeof line, stdin)) {
                        if (feof(stdin))
                                break;
                        die("read error on control line");
                }

                unsigned long n_columns, width, header, n_rows;
                if (sscanf(line, "case %lu %lu %lu %lu", &n_columns, &width, &header, &n_rows) != 4)
                        die("malformed case line");
                if (n_columns == 0)
                        die("zero columns");

                Table *t = table_new_raw((size_t) n_columns);
                if (!t)
                        die("table_new_raw failed");

                table_set_header(t, header != 0);

                for (unsigned long row = 0; row < n_rows; row++)
                        for (unsigned long col = 0; col < n_columns; col++) {
                                char cline[256];
                                if (!fgets(cline, sizeof cline, stdin))
                                        die("short read on cell line");

                                char type[16];
                                unsigned long len, align;
                                int got = sscanf(cline, "cell %15s %lu %lu", type, &len, &align);
                                if (got < 2)
                                        die("malformed cell line");
                                bool have_align = got == 3;
                                if (have_align && align > 100)
                                        die("align_percent out of range");

                                char *payload = malloc(len + 1);
                                if (!payload)
                                        die("oom");
                                read_exact(payload, len);
                                payload[len] = 0;
                                expect_newline();

                                int r;
                                TableCell *cell = NULL;
                                if (strcmp(type, "nul") == 0)
                                        /* NULL data is patched to TABLE_EMPTY by table_add_cell_full(). */
                                        r = table_add_cell(t, &cell, TABLE_STRING, NULL);
                                else if (strcmp(type, "str") == 0)
                                        r = table_add_cell(t, &cell, TABLE_STRING, payload);
                                else if (strcmp(type, "hdr") == 0)
                                        r = table_add_cell(t, &cell, TABLE_HEADER, payload);
                                else if (strcmp(type, "int") == 0) {
                                        int v = (int) strtol(payload, NULL, 10);
                                        r = table_add_cell(t, &cell, TABLE_INT, &v);
                                } else if (strcmp(type, "uint") == 0) {
                                        unsigned v = (unsigned) strtoul(payload, NULL, 10);
                                        r = table_add_cell(t, &cell, TABLE_UINT, &v);
                                } else if (strcmp(type, "u32") == 0) {
                                        uint32_t v = (uint32_t) strtoul(payload, NULL, 10);
                                        r = table_add_cell(t, &cell, TABLE_UINT32, &v);
                                } else if (strcmp(type, "u64") == 0) {
                                        uint64_t v = (uint64_t) strtoull(payload, NULL, 10);
                                        r = table_add_cell(t, &cell, TABLE_UINT64, &v);
                                } else if (strcmp(type, "i64") == 0) {
                                        int64_t v = (int64_t) strtoll(payload, NULL, 10);
                                        r = table_add_cell(t, &cell, TABLE_INT64, &v);
                                } else
                                        die("unknown cell type");

                                free(payload);
                                if (r < 0)
                                        die("table_add_cell failed");

                                /* Apply the explicit alignment after adding, exactly as a
                                 * consumer would, so the default path (no third field) and the
                                 * explicit-override path are both exercised. */
                                if (have_align && table_set_align_percent(t, cell, (unsigned) align) < 0)
                                        die("table_set_align_percent failed");
                        }

                table_set_width(t, (size_t) width);

                char *rendered = NULL;
                size_t rendered_size = 0;
                FILE *mem = open_memstream(&rendered, &rendered_size);
                if (!mem)
                        die("open_memstream failed");

                int r = table_print_full(t, mem, /* flush= */ true);
                if (r < 0)
                        die("table_print_full failed");
                if (fclose(mem) != 0)
                        die("fclose(memstream) failed");

                printf("#out %zu\n", rendered_size);
                if (rendered_size > 0 && fwrite(rendered, 1, rendered_size, stdout) != rendered_size)
                        die("short write on output");

                free(rendered);
                table_unref(t);
        }

        if (fflush(stdout) != 0)
                die("fflush(stdout) failed");
        return 0;
}
