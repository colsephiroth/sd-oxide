/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* The oracle for the model of job merging (models/job-merge): prints what
 * systemd v263's job_type_lookup_merge(), job_type_collapse() and
 * job_type_merge_and_collapse() return, for every type and for a unit in
 * every state a service can be in, a line each:
 *
 *     merge A B RESULT
 *     collapse TYPE STATE RESULT
 *     merge-collapse A B STATE RESULT
 *
 * Types and states are named as job_type_to_string() and
 * unit_active_state_to_string() name them; "none" is a merge that is
 * refused. STATE is the active state of the unit, so lines repeat where
 * two service states are the same active state; the caller drops them.
 *
 * The unit is a struct on the stack with nothing but a state, as in
 * upstream's src/test/test-job-type.c. No manager, no files, no arguments.
 *
 * Build: tools/oracle/build-job-type-oracle.sh BUILD_DIR */

#include <stdio.h>

#include "job.h"
#include "service.h"
#include "unit.h"

static const char* name(JobType t) {
        return t < 0 ? "none" : job_type_to_string(t);
}

int main(void) {
        for (JobType a = 0; a < _JOB_TYPE_MAX_MERGING; a++)
                for (JobType b = 0; b < _JOB_TYPE_MAX_MERGING; b++)
                        printf("merge %s %s %s\n", name(a), name(b), name(job_type_lookup_merge(a, b)));

        for (ServiceState state = 0; state < _SERVICE_STATE_MAX; state++) {
                Service s = {
                        .meta.load_state = UNIT_LOADED,
                        .type = SERVICE_SIMPLE,
                        .state = state,
                };
                Unit *u = UNIT(&s);
                const char *active = unit_active_state_to_string(unit_active_state(u));

                for (JobType t = 0; t < _JOB_TYPE_MAX; t++)
                        printf("collapse %s %s %s\n", name(t), active, name(job_type_collapse(t, u)));

                for (JobType a = 0; a < _JOB_TYPE_MAX_MERGING; a++)
                        for (JobType b = 0; b < _JOB_TYPE_MAX_MERGING; b++) {
                                JobType ab = a;

                                if (job_type_merge_and_collapse(&ab, b, u) < 0)
                                        ab = -1;
                                printf("merge-collapse %s %s %s %s\n", name(a), name(b), active, name(ab));
                        }
        }

        return 0;
}
