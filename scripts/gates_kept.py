#!/usr/bin/env python3
"""The check that a pull request drops no axiom gate, run by `.github/workflows/pr-issue.yml`.

Every name after `#print axioms` in a Lean file of the base must be after one in the merged
result, unless the description names it, in backquotes, under a heading `Gates replaced`. A
gate that moves to another file is kept. It does not see code that was reverted and has no gate.

    python3 -I scripts/gates_kept.py BASE MERGED    # two commits; reads GITHUB_EVENT_PATH

`dropped` decides it and is pure; its tests are in `scripts/test_gates_kept.py`.
"""
import json
import os
import re
import subprocess
import sys

HEADING = re.compile(r"#+\s*gates replaced\s*", re.IGNORECASE)


def replaced(body):
    """The backquoted names under the description's heading `Gates replaced`."""
    names, inside = set(), False
    for line in (body or "").splitlines():
        if line.startswith("#"):
            inside = HEADING.fullmatch(line.strip()) is not None
        elif inside:
            names |= set(re.findall(r"`([^`]+)`", line))
    return names


def gates(text):
    """The names gated in what `git grep` printed: lines that `#print axioms NAME` begins, with
    or without `#guard_msgs in`."""
    pattern = r"^\s*(?:#guard_msgs in )?#print axioms (\S+)"
    return set(re.findall(pattern, text, re.MULTILINE))


def dropped(base, merged, body):
    return sorted(gates(base) - gates(merged) - replaced(body))


def grep(commit):
    out = subprocess.run(["git", "grep", "-h", "#print axioms", commit, "--", "*.lean"],
                         capture_output=True, text=True)
    if out.returncode not in (0, 1):
        sys.exit(f"git grep in {commit}: {out.stderr}")
    return out.stdout


def main():
    base, merged = sys.argv[1:]
    with open(os.environ["GITHUB_EVENT_PATH"], encoding="utf-8") as f:
        body = json.load(f)["pull_request"]["body"]
    before = grep(base)
    if not gates(before):
        sys.exit(f"{base} has no gate: this is not the base's tree")
    lost = dropped(before, grep(merged), body)
    for name in lost:
        print(f"::error::The merged result has no `#print axioms {name}`, which the base has. "
              "Merge the base branch again if the change did not mean to drop it, or name it "
              "under a heading `Gates replaced` in the description.")
    print(f"{len(gates(before))} gates in the base, {len(lost)} dropped")
    sys.exit(1 if lost else 0)


if __name__ == "__main__":
    main()
