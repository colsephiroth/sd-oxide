# Tasks

The remaining work is tracked on GitHub, not in this file:

- **The project**, with status, area, size, dependencies and pull requests:
  <https://github.com/users/colsephiroth/projects/2>. Anyone can view
  it. Changing it directly takes an invitation from Cole; labels on the issues
  do most of it without one (below).
- **The issues**, one for each task, which anyone can read:
  <https://github.com/colsephiroth/systemd/issues>. An issue has the
  description, the upstream code in scope, the oracle to compare with and
  what the task depends on.

Task names such as U1, L3 or E2 in pull requests, commits and documents are
the start of the issue's title.

## Labels set the board

Whoever can label an issue can set its status, area and size on the
project, without access to the project itself:

| Label | Values |
|---|---|
| `status:` | `Ready`, `Blocked`, `In progress`, `Waiting for review`, `In review` |
| `area:` | `Unit files and manager`, `Public library`, `Upstream evidence`, `Tests and tooling`, `Specification and design` |
| `size:` | `S`, `M`, `L`, `XL` |

Remove the old label of the same kind when you add the new one. To claim
issue 84, for example:

```sh
gh issue edit 84 --add-assignee @me --add-label 'status:In progress' --remove-label status:Ready
```

or, in a session where only `gh api` works (a 404 from the second line means
that the issue had no such label):

```sh
gh api repos/colsephiroth/systemd/issues/84/assignees -f 'assignees[]=YOUR_LOGIN'
gh api -X DELETE repos/colsephiroth/systemd/issues/84/labels/status:Ready
gh api repos/colsephiroth/systemd/issues/84/labels -f 'labels[]=status:In progress'
```

The workflow `sd-oxide board` then sets the field: within a minute, or later
while gate runs keep GitHub's runners busy. If it cannot, for example because
the issue has two `status:` labels, its run fails and says why.

- An issue without a label of a kind keeps what the project has, and
  removing a label changes nothing there. So most issues have no such
  label: add one when you change something.
- Once an issue has a label, change the label and not the project, or the
  two disagree until the label is set again.
- There is no `status:Done`: close the issue. A `status:` label on a closed
  issue is ignored; if the issue is reopened, remove the label and set the
  one that holds.
- Dependencies and Pull requests are set on the project only. The issue's
  own text says what it depends on.

## Claiming a task

1. Pick an issue that is **Ready** and has no assignee. **Blocked** ones
   wait for the task they name. Look through the open pull requests as
   well: one of them may already port the same upstream file.
2. Assign yourself, and set its status to **In progress** (label
   `status:In progress`). If you cannot, say in a comment on the issue that
   you want it. If two people claim it at the same time, the first claim on
   the issue holds.
3. Open a draft pull request against `sd-oxide` early, with a line
   `Task: #NUMBER` in its description, and add its number to the issue's
   list of pull requests, and to the project's Pull requests field if you
   can. Do not write `Closes #NUMBER`: `sd-oxide` is the repository's
   default branch, so GitHub would close the issue on the merge, also when
   part of the task is left.

One claim per person at a time unless agreed. A claim with no pushed work
for two weeks is free again. To share a large task, split it first: one
issue for each part, naming the upstream files in it, each with its own
assignee.

## Keeping it true

- Pull request taken out of draft: its author sets **Waiting for review**.
- Review started: the reviewer sets **In review**, so that two people do not
  review the same one.
- Changes asked for: whoever asked sets it back to **In progress**. The
  author sets **Waiting for review** again when they are done.
- Merged, and the task is finished: close the issue. The project then sets
  it to **Done** by itself. The merge does not close it (`Task:` is not a
  closing keyword).
- Merged, and part of the task is left: narrow the issue to that part and
  correct its size. If you are not going on with it, unassign yourself and
  set it back to **Ready**.
- Work uncovered on the way gets an issue of its own. The project adds it
  by itself as **Ready**; give it an `area:` and a `size:` label and name
  its dependencies in the issue, and set it to **Blocked** if it waits for
  another task.

Setting a task to **Done** in the project closes its issue, so do that only
when nothing of it is left.

Size is by upstream C in scope, from `port-map.tsv` and
`port-map-libsystemd.tsv`: S under 500 lines, M up to 1500, L up to 5000,
XL above. Without a line count it is a judgement.

## When a task is done

Every task ends at the same bar: the standard and the gate in
[`../CONTRIBUTING.md`](../CONTRIBUTING.md), with `// port:` annotations, a
property file for each new module, and a differential test at 0
differences, always against the 263 build.
