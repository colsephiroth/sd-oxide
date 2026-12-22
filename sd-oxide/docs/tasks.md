# Tasks

The remaining work is tracked on GitHub, not in this file:

- **The project**, with status, area, size, dependencies and pull requests:
  <https://github.com/users/colsephiroth/projects/2>. It is private for
  now; ask Cole for access.
- **The issues**, one for each task, which anyone can read:
  <https://github.com/colsephiroth/systemd/issues>. An issue has the
  description, the upstream code in scope, the oracle to compare with and
  what the task depends on.

Task names such as U1, L3 or E2 in pull requests, commits and documents are
the start of the issue's title.

## Claiming a task

1. Pick an issue that is **Ready** and has no assignee. **Blocked** ones
   wait for the task they name.
2. Assign yourself, and set its status to **In progress**. If you cannot,
   say in a comment on the issue that you want it.
3. Open a draft pull request against `sd-oxide` early, with a line
   `Task: #NUMBER` in its description, and add its number to the issue's
   list of pull requests and to the project's Pull requests field. Closing
   keywords (`Closes #NUMBER`) do nothing here: GitHub follows them only
   for pull requests into the default branch.

One claim per person at a time unless agreed. A claim with no pushed work
for two weeks is free again.

## Keeping it true

- Pull request ready for review: **In review**.
- Merged, and the task is finished: close the issue and set **Done**.
- Merged, and part of the task is left: narrow the issue to that part and
  correct its size. If you are not going on with it, unassign yourself and
  set it back to **Ready**.
- Work uncovered on the way gets an issue of its own, added to the project
  with area, size and dependencies.

Size is by upstream C in scope, from `port-map.tsv` and
`port-map-libsystemd.tsv`: S under 500 lines, M up to 1500, L up to 5000,
XL above. Without a line count it is a judgement.

## When a task is done

Every task ends at the same bar: the standard and the gate in
[`../CONTRIBUTING.md`](../CONTRIBUTING.md), with `// port:` annotations, a
property file for each new module, and a differential test at 0
differences, always against the 263 build.
