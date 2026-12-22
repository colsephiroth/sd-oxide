#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Copies a label of an issue to the project board. Only the workflow
.github/workflows/sd-oxide-board.yml runs this; CONTRIBUTING.md has the labels.

A label is FIELD:OPTION, with a field of FIELDS and the name the option has on
the board ("status:In progress"). The run looks only at the field of the label
that was added or removed, and goes by the labels the issue has now, not by
the event: it reads them again after each write until board and labels agree,
so runs that overlap end with the newest label on the board.

It never clears a field: without a label for a field the board keeps its value.

Everything in the event was written by other people. The label is only
compared with the names of the options, and printed quoted. The log is public,
and the board may not always be: print no value the board had.

Environment: GITHUB_EVENT_PATH and GITHUB_REPOSITORY, as GitHub Actions sets
them, and PROJECT_TOKEN, a classic token with the scope "project".
"""

import http.client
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
# Seconds before each new try after an error that may pass, rate limits included.
RETRY_WAITS = (5, 30, 90)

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


class Temporary(Failure):
    """Worth another try, from the read on: the labels may have changed."""


def graphql(token, query, **variables):
    request = urllib.request.Request(
        API,
        data=json.dumps({"query": query, "variables": variables}).encode(),
        headers={"Authorization": f"Bearer {token}", "User-Agent": "sd-oxide-board"},
    )
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            answer = json.load(response)
    except urllib.error.HTTPError as e:
        if e.code == 401:
            raise Failure("GitHub refuses PROJECT_TOKEN: it has expired or was revoked") from None
        kind = Temporary if e.code in (403, 429) or e.code >= 500 else Failure
        raise kind(f"GitHub answered HTTP {e.code}") from None
    except (OSError, ValueError, http.client.HTTPException) as e:
        raise Temporary(f"no answer from GitHub ({type(e).__name__})") from None
    if answer.get("errors"):
        # An error that lasts has a type, such as NOT_FOUND; a passing fault has none.
        passing = all(e.get("type") in (None, "RATE_LIMITED", "RATE_LIMIT") for e in answer["errors"])
        kind = Temporary if passing else Failure
        raise kind("GitHub: " + "; ".join(ascii(e.get("message")) for e in answer["errors"]))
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


class Sync:
    """Brings one field of one issue in line with its labels."""

    def __init__(self, token, owner, repo, issue, group):
        self.token, self.group, self.field = token, group, FIELDS[group]
        self.read = {"owner": owner, "repo": repo, "issue": issue, "project": PROJECT, "field": self.field}
        self.give_up = time.monotonic() + NEW_ITEM_WAIT
        self.writes = 0

    def run(self):
        waits = iter(RETRY_WAITS)
        while True:
            try:
                result = self.step()
                if result:
                    return result
            except Temporary:
                wait = next(waits, None)
                if wait is None:
                    raise
                time.sleep(wait)

    def step(self):
        """Reads, and writes if the board differs. The outcome, or None to go on."""
        data = graphql(self.token, READ, **self.read)
        issue, board = data["repository"]["issue"], data["user"]["projectV2"]
        if not board or not board["field"]:
            raise Failure(f"no board {PROJECT} with a field {self.field} that this token can read")

        item = next((i for i in issue["projectItems"]["nodes"] if i and i["project"]["id"] == board["id"]), None)
        value = item and item["value"] and item["value"].get("optionId")

        closed = self.group == "status" and issue["state"] == "CLOSED"
        done = next((o["id"] for o in board["field"]["options"] if o["name"] == "Done"), None)
        if closed and self.writes and value != done:
            raise Failure("the issue was closed at the same moment: set its Status to Done on the board")
        if closed:
            return "the issue is closed, so the board keeps its Status"
        option = wanted_option(self.group, [n["name"] for n in issue["labels"]["nodes"]], board["field"]["options"])
        if option is None:
            return f"no {self.group}: label, so the board keeps its {self.field}"

        if item and item["isArchived"]:
            return "the issue is archived on the board, nothing to do"
        new = not item or (self.group == "status" and not item["status"])
        if new and time.monotonic() < self.give_up:
            time.sleep(10)
            return None
        if not item:
            raise Failure("the issue is not on the board: add it there, then remove the label and set it again")

        if value == option["id"]:
            return f"{self.field} is {ascii(option['name'])}"
        if self.writes == WRITES:
            raise Failure(f"{self.field} did not stay as written; does something else set it?")
        self.writes += 1
        graphql(self.token, WRITE, project=board["id"], item=item["id"], field=board["field"]["id"], option=option["id"])
        time.sleep(3 * self.writes)
        return None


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
        print(f"#{issue}: {Sync(token, owner, repo, issue, group).run()}")
        return 0
    except Failure as e:
        print("::error title=Board not updated::" + str(e).replace("%", "%25"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
