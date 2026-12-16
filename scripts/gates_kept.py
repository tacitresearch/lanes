#!/usr/bin/env python3
"""The check that a pull request drops no axiom gate, run by `.github/workflows/pr-issue.yml`.

Every name a gate of the base checks must be checked by a gate of the merged result, unless the description names it, in backquotes, under a heading `Gates replaced`. A
gate that moves to another file is kept. It does not see code that was reverted and has no gate.

    python3 -I scripts/gates_kept.py BASE MERGED    # two commits; reads GITHUB_EVENT_PATH

`dropped` decides it and is pure; its tests are in `scripts/test_gates_kept.py`.
"""
import json
import os
import re
import subprocess
import sys

HEADING = re.compile(r"#+\s*gates replaced:?\s*", re.IGNORECASE)


def replaced(body):
    """The backquoted names under the description's heading `Gates replaced`."""
    names, inside = set(), False
    for line in (body or "").splitlines():
        if line.startswith("#"):
            inside = HEADING.fullmatch(line.strip()) is not None
        elif inside:
            names |= set(re.findall(r"`([^`]+)`", line))
    return names


def live(text):
    """The text before any `#exit`, with comments and strings taken out."""
    out, depth, at = [], 0, 0
    token = re.compile(r"/-|-/|--[^\n]*|\"(?:\\.|[^\"\\])*\"|'\\.'|'.'", re.DOTALL)
    while m := (re.compile(r"/-|-/").search(text, at) if depth else token.search(text, at)):
        if not depth:
            out.append(text[at:m.start()])
        depth = depth + 1 if m[0] == "/-" else max(0, depth - 1) if m[0] == "-/" else depth
        at = m.end()
    out.append("" if depth else text[at:])
    return "".join(out).split("#exit")[0]


def gates(text):
    """The names gated in a Lean file: `lanes_gate [thm₁, ...]` blocks (not preceded by
    `#guard_msgs ... in`) as well as legacy `#guard_msgs in #print axioms NAME` lines, so base
    commits using the legacy form compare cleanly against heads using `lanes_gate`."""
    code = live(text)
    found = set(re.findall(r"^#guard_msgs in #print axioms (\S+)", code, re.MULTILINE))
    # Strip negative test blocks (`#guard_msgs ... in lanes_gate [...]`), including multiline headers.
    cleaned = re.sub(
        r"^#guard_msgs\b(?:\s*\([^)]*\))*\s+in\s+lanes_gate\s*\[[^\]]*\]",
        "",
        code,
        flags=re.MULTILINE | re.DOTALL,
    )
    for m in re.finditer(r"^lanes_gate\s*\[([^\]]*)\]", cleaned, re.MULTILINE | re.DOTALL):
        for part in m.group(1).split(","):
            name = part.strip()
            if name:
                found.add(name)
    return found


def dropped(base, merged, body):
    return sorted(base - merged - replaced(body))


def tree(commit):
    """The names gated in the Lean files of a commit."""
    def git(*args, ok=(0,)):
        out = subprocess.run(["git", *args], capture_output=True, text=True)
        if out.returncode not in ok:
            sys.exit(f"git {args[0]} in {commit}: {out.stderr}")
        return out.stdout

    files = git("grep", "-l", "-E", "(#print axioms|lanes_gate)", commit, "--", "*.lean",
                ok=(0, 1)).splitlines()
    return set().union(*(gates(git("show", file)) for file in files))


def main():
    base, merged = sys.argv[1:]
    event_path = os.environ.get("GITHUB_EVENT_PATH")
    if event_path:
        with open(event_path, encoding="utf-8") as f:
            body = json.load(f)["pull_request"]["body"]
    else:
        body = ""
    before = tree(base)
    if not before:
        sys.exit(f"{base} has no gate: this is not the base's tree")
    lost = dropped(before, tree(merged), body)
    for name in lost:
        print(f"::error::The merged result has no gate of `{name}`, which the base has. "
              "Merge the base branch again if the change did not mean to drop it, or name it "
              "under a heading `Gates replaced` in the description.")
    print(f"{len(before)} gates in the base, {len(lost)} dropped")
    sys.exit(1 if lost else 0)


if __name__ == "__main__":
    main()
