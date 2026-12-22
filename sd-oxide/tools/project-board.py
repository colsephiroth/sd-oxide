#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Copies a label of an issue to the project board. Only the workflow
.github/workflows/sd-oxide-board.yml runs this; docs/tasks.md has the labels.

A label is FIELD:OPTION, with a field of FIELDS and the name the option has on
the board ("status:In progress"). The run looks only at the field of the label
that was added or removed, and goes by the labels the issue has now, not by
the event: it reads them again after each write until board and labels agree,
so runs that overlap end with the newest label on the board.

It never clears a field: without a label for a field the board keeps its value.

Everything in the event was written by other people. The label is only
compared with the names of the options, and printed quoted. The log is public
and the board is not: print no value the board had.

Environment: GITHUB_EVENT_PATH and GITHUB_REPOSITORY, as GitHub Actions sets
them, and PROJECT_TOKEN, a classic token with the scope "project".
"""

import json
import os
import sys
import time
import urllib.error
import urllib.request

PROJECT = 2  # of the repository's owner: github.com/users/colsephiroth/projects/2
FIELDS = {"status": "Status", "area": "Area", "size": "Size"}
API = "https://api.github.com/graphql"
# A new issue: the board's own workflows add it and then set Status to Ready.
# Seconds to give them, so that they do not overwrite what is written here.
NEW_ITEM_WAIT = 120
WRITES = 5

READ = """
query($owner: String!, $repo: String!, $issue: Int!, $project: Int!, $field: String!) {
  repository(owner: $owner, name: $repo) {
    issue(number: $issue) {
      state
      labels(first: 100) { nodes { name } }
      projectItems(first: 50) {
        nodes {
          id
          isArchived
          project { id }
          status: fieldValueByName(name: "Status") { __typename }
          value: fieldValueByName(name: $field) {
            ... on ProjectV2ItemFieldSingleSelectValue { optionId }
          }
        }
      }
    }
  }
  user(login: $owner) {
    projectV2(number: $project) {
      id
      field(name: $field) {
        ... on ProjectV2SingleSelectField { id options { id name } }
      }
    }
  }
}
"""

WRITE = """
mutation($project: ID!, $item: ID!, $field: ID!, $option: String!) {
  updateProjectV2ItemFieldValue(input: {
    projectId: $project, itemId: $item, fieldId: $field,
    value: { singleSelectOptionId: $option }
  }) { clientMutationId }
}
"""


class Failure(Exception):
    pass


def graphql(token, query, **variables):
    request = urllib.request.Request(
        API,
        data=json.dumps({"query": query, "variables": variables}).encode(),
        headers={"Authorization": f"Bearer {token}", "User-Agent": "sd-oxide-board"},
    )
    for wait in (5, 20, None):
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                answer = json.load(response)
            break
        except urllib.error.HTTPError as e:
            if e.code == 401:
                raise Failure("GitHub refuses PROJECT_TOKEN: it has expired or was revoked") from None
            if e.code < 500 or wait is None:
                raise Failure(f"GitHub answered HTTP {e.code}") from None
        except (OSError, ValueError) as e:
            if wait is None:
                raise Failure(f"no answer from GitHub ({type(e).__name__})") from None
        time.sleep(wait)
    if answer.get("errors"):
        raise Failure("GitHub: " + "; ".join(ascii(e.get("message")) for e in answer["errors"]))
    return answer["data"]


def wanted_option(group, labels, options):
    """The option the labels name, or None without a label for this field."""
    names = [n for n in labels if n.lower().startswith(group + ":")]
    if not names:
        return None
    if len(names) > 1:
        raise Failure(f"more than one {group}: label ({', '.join(map(ascii, names))}): remove all but one")
    name = names[0].partition(":")[2].strip().lower()
    if group == "status" and name == "done":
        raise Failure("Done is not set by a label: close the issue, and the board follows")
    for option in options:
        if option["name"].lower() == name:
            return option
    known = ", ".join(ascii(o["name"]) for o in options)
    raise Failure(f"{ascii(names[0])} names no option of {FIELDS[group]}; there are {known}")


def sync(token, owner, repo, issue, group):
    field_name = FIELDS[group]
    give_up = time.monotonic() + NEW_ITEM_WAIT
    writes = 0
    while True:
        data = graphql(token, READ, owner=owner, repo=repo, issue=issue, project=PROJECT, field=field_name)
        found, board = data["repository"]["issue"], data["user"]["projectV2"]
        if not board or not board["field"]:
            raise Failure(f"no board {PROJECT} with a field {field_name} that this token can read")

        option = wanted_option(group, [n["name"] for n in found["labels"]["nodes"]], board["field"]["options"])
        if option is None:
            return f"no {group}: label, so the board keeps its {field_name}"
        if group == "status" and found["state"] == "CLOSED":
            return "the issue is closed, so the board keeps its Status"

        item = next((i for i in found["projectItems"]["nodes"] if i and i["project"]["id"] == board["id"]), None)
        if item and item["isArchived"]:
            return "the issue is archived on the board, nothing to do"
        if not item or (group == "status" and not item["status"]):
            if time.monotonic() < give_up:
                time.sleep(10)
                continue
            if not item:
                raise Failure("the issue is not on the board: add it there, then set the label again")

        if item["value"] and item["value"].get("optionId") == option["id"]:
            return f"{field_name} is {ascii(option['name'])}"
        if writes == WRITES:
            raise Failure(f"{field_name} did not stay as written; does something else set it?")
        graphql(token, WRITE, project=board["id"], item=item["id"], field=board["field"]["id"], option=option["id"])
        writes += 1


def main():
    try:
        token = os.environ.get("PROJECT_TOKEN")
        if not token:
            raise Failure("no secret PROJECT_TOKEN in the environment project-board")
        with open(os.environ["GITHUB_EVENT_PATH"], encoding="utf-8") as f:
            event = json.load(f)
        group = event["label"]["name"].partition(":")[0].lower()
        if group not in FIELDS:
            print("not a label for the board")
            return 0
        owner, repo = os.environ["GITHUB_REPOSITORY"].split("/")
        issue = int(event["issue"]["number"])
        print(f"#{issue}: {sync(token, owner, repo, issue, group)}")
        return 0
    except Failure as e:
        print("::error title=Board not updated::" + str(e).replace("%", "%25"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
