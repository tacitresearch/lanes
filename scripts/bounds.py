#!/usr/bin/env python3
"""The bounds no test names (rule 5.11 of AGENTS.md), run by `.github/workflows/large.yml`.

A bound is a structure's field of `Lanes/` named `…_max`, `…_max_ms` or `max…`, outside the
checker. It fails when a bound's name is in no Lean file of `Tests/` or `examples/` and is not in
`KNOWN`, and when a name in `KNOWN` is tested now or is no bound.

A name that occurs is not a case at the bound and one past it: a reader decides that.
`Tests/Bounds.lean` has those cases for the bounds of HTTP requests and of PostgreSQL's replies.
"""
import pathlib
import re
import sys

KNOWN = {"note_max", "finish_max", "txns_max", "commits_max", "history_max", "read_max"}
FIELD = re.compile(r"^  ([a-z]\w*_max(?:_ms)?|max[A-Z]\w*) : ", re.MULTILINE)


def lean_files(*roots):
    for root in roots:
        for file in sorted(pathlib.Path(root).rglob("*.lean")):
            if ".lake" not in file.parts:
                yield file


def main():
    bounds = {}
    for file in lean_files("Lanes"):
        if "Check" not in file.parts and not file.name.endswith("Sound.lean"):
            for name in FIELD.findall(file.read_text()):
                bounds.setdefault(name, str(file))
    words = set()
    for file in lean_files("Tests", "examples"):
        words |= set(re.findall(r"\w+", file.read_text()))
    untested = {name for name in bounds if name not in words}
    for name in sorted(untested - KNOWN):
        print(f"{bounds[name]}: no test names the bound `{name}`")
    for name in sorted(KNOWN - untested):
        print(f"scripts/bounds.py: `{name}` is tested now, or is no bound: take it out of KNOWN")
    print(f"{len(bounds)} bounds, {len(untested)} no test names, {len(KNOWN)} known")
    sys.exit(0 if untested == KNOWN else 1)


if __name__ == "__main__":
    main()
