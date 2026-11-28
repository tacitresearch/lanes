#!/usr/bin/env python3
"""The check of a pull request's first line, run by `.github/workflows/pr-issue.yml`.

The first line of a pull request's description names its issues (CONTRIBUTING.md): `Fixes #n`,
`Closes #n` or `Resolves #n` for an issue the pull request finishes, so that GitHub closes it on
merge, and `Part of #n` for a tracker, an issue with sub-issues or the label `tracker`, of which
the pull request does one step. Several are written with commas, `Fixes #1, Fixes #2, Part of #3`.
GitHub closes only an issue written with its own keyword, so a bare `#2` may follow `Part of`
and not `Fixes`. Every number must be an issue of this repository, not a pull request.

`check` decides this from the description and what is known of each number, and is pure;
`main` reads the description from the event's payload and asks GitHub's API about each number,
read-only. It runs no code of the pull request. Its tests are `scripts/test_pr_issue.py`:

    python3 -m unittest discover -s scripts -p 'test_*.py'

Run by the workflow from the repository root, with `GITHUB_TOKEN`, `GITHUB_REPOSITORY`,
`GITHUB_EVENT_PATH` and `GITHUB_API_URL` set.
"""
import json
import os
import re
import sys
import urllib.error
import urllib.request

CLOSING = ("fixes", "closes", "resolves")
PART = "part of"
TRACKER_LABEL = "tracker"
FORM = "`Fixes #n`, `Closes #n`, `Resolves #n` or `Part of #n`"

# One item of the first line: a keyword and a number, or a bare number that takes the keyword
# before it.
ITEM = re.compile(r"(?:(fixes|closes|resolves|part\s+of)\s+)?#(\d+)", re.IGNORECASE)


def first_line(body):
    """The description's first line that is not blank, or the empty string."""
    for line in (body or "").splitlines():
        if line.strip():
            return line.strip()
    return ""


def parse(body):
    """The `(keyword, number)` pairs of the first line, keywords in lower case, and the errors.

    Items are separated by commas, or by `and`; a bare number takes the keyword before it."""
    line = first_line(body)
    if not line:
        return [], [f"The description is empty: its first line must be {FORM}."]
    refs = []
    keyword = None
    for part in re.split(r"\s*,\s*|\s+and\s+", line.rstrip("."), flags=re.IGNORECASE):
        match = ITEM.fullmatch(part.strip())
        if not match:
            return [], [f"The first line is `{line}`; it must be {FORM}, with one or more "
                        "issue numbers of this repository (CONTRIBUTING.md)."]
        if match.group(1):
            keyword = " ".join(match.group(1).lower().split())
        elif keyword is None:
            return [], [f"The first line is `{line}`; it must start with a keyword: {FORM}."]
        elif keyword in CLOSING:
            return [], [f"The first line is `{line}`; GitHub closes only an issue written with "
                        f"its own keyword: write `Fixes #1, Fixes #2`."]
        refs.append((keyword, int(match.group(2))))
    return refs, []


def check(body, kinds, trackers):
    """The errors of a description. `kinds` maps each number named to `"issue"`, `"pull
    request"`, or None when there is no such issue; `trackers` is the set of numbers that are
    trackers (with sub-issues, or labelled `tracker`)."""
    refs, errors = parse(body)
    for keyword, number in refs:
        kind = kinds.get(number)
        if kind is None:
            errors.append(f"#{number} is not an issue of this repository.")
        elif kind != "issue":
            errors.append(f"#{number} is a pull request; the first line names issues.")
        elif keyword == PART and number not in trackers:
            errors.append(f"`Part of #{number}`: #{number} has no sub-issues and is not labelled "
                          f"`{TRACKER_LABEL}`. Write `Fixes #{number}` for an issue the pull "
                          "request finishes, so that it closes on merge.")
    return errors


def numbers(body):
    """The numbers the first line names, each once, in order; none when it does not parse."""
    seen = []
    for _, number in parse(body)[0]:
        if number not in seen:
            seen.append(number)
    return seen


def get(path):
    """GitHub's answer to `GET path`, or None on 404 or 410 (no such issue, or deleted)."""
    request = urllib.request.Request(
        os.environ.get("GITHUB_API_URL", "https://api.github.com") + path,
        headers={"Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "lanes-pr-issue"})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)
    except urllib.error.HTTPError as error:
        if error.code in (404, 410):
            return None
        raise


def main():
    with open(os.environ["GITHUB_EVENT_PATH"], encoding="utf-8") as event:
        body = json.load(event)["pull_request"].get("body")
    repo = os.environ["GITHUB_REPOSITORY"]
    kinds, trackers = {}, set()
    refs = parse(body)[0]
    for number in numbers(body):
        issue = get(f"/repos/{repo}/issues/{number}")
        # A transferred issue answers from its new repository.
        if issue is None or issue.get("number") != number \
                or not issue.get("repository_url", "").lower().endswith("/repos/" + repo.lower()):
            kinds[number] = None
            continue
        kinds[number] = "pull request" if "pull_request" in issue else "issue"
        if (PART, number) not in refs or kinds[number] != "issue":
            continue
        labels = {label["name"] for label in issue.get("labels", [])}
        if TRACKER_LABEL in labels or get(f"/repos/{repo}/issues/{number}/sub_issues?per_page=1"):
            trackers.add(number)
    errors = check(body, kinds, trackers)
    for error in errors:
        # `%` would start an escape in a workflow command.
        print("::error title=First line of the description::" + error.replace("%", "%25"))
    if not errors:
        print("The first line names " + ", ".join(f"{k} #{n}" for k, n in refs) + ".")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
