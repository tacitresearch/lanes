#!/usr/bin/env python3
"""The bounds no test names (rule 5.11 of AGENTS.md), run by `.github/workflows/ci.yml` and `.github/workflows/large.yml`.

A bound is a field of a structure or class of `Lanes/`, outside the checker and the `…Sound`
files, whose name ends in `_max` or holds it (`body_max`, `wait_max_ms`), starts with `max`
(`maxDepth`), or ends in `Max` before a unit (`preparedMax`, `backoffMax_ms`). Each is named by
its structure's full name and the field (`Lanes.Postgres.Conn.Config.rows_max`), so that two
structures with a field of the same name are two bounds.

A bound is named by a test when one Lean file of `Tests/` or `examples/` holds both the field's
name and a word of its structure: the structure's own name, unless it is one of `GENERIC`, or
the last part of its namespace. The script fails when a bound no test names is not in `KNOWN`,
and when a name in `KNOWN` is named by a test now or is no bound.

A name that occurs is not a case at the bound and one past it: a reader decides that.
`Tests/Bounds.lean` has those cases for the bounds of HTTP requests and of PostgreSQL's replies.
"""
import pathlib
import re
import sys

KNOWN = {
    "Lanes.Db.Jobs.Config.note_max",
    "Lanes.Http.App.Actors.answers_max",
    "Lanes.Http.OpsConfig.requestIdMax",
    "Lanes.Pools.length_max",
    "Lanes.WebSocket.Session.Config.read_max",
}
GENERIC = {"Config", "Settings", "Limits", "Options", "Policy", "State", "Bounds"}
BOUND = re.compile(r"[a-z]\w*_max(?:_\w+)?|max[A-Z]\w*|[a-z]\w*Max(?:_\w+)?")
OPEN = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|public|protected)\s+)?(?:lanes_data\s+)?"
                  r"(?:structure|class)\s+([A-Za-z_][\w.]*)")
FIELD = re.compile(r"^  (?:/-.*?-/\s*)?([A-Za-z_][\w ]*?)\s*:\s")
NAMESPACE = re.compile(r"^namespace\s+([\w.]+)")
END = re.compile(r"^end(?:\s+([\w.]+))?\s*$")
SECTION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+)?(?:noncomputable\s+)?(?:section|mutual)\b")


def lean_files(*roots):
    for root in roots:
        for file in sorted(pathlib.Path(root).rglob("*.lean")):
            if ".lake" not in file.parts:
                yield file


def bounds_of(file):
    """Each bound of `file`: (structure's full name, field, line)."""
    scopes = []  # each a namespace's parts, or None for a section
    structure = None
    found = []
    in_comment = 0
    for number, line in enumerate(file.read_text().splitlines(), 1):
        if in_comment:
            in_comment += line.count("/-") - line.count("-/")
            continue
        if line.startswith("/-"):
            in_comment = line.count("/-") - line.count("-/")
            continue
        if line and not line[0].isspace():
            structure = None
            if m := NAMESPACE.match(line):
                scopes.append(m.group(1).split("."))
            elif SECTION.match(line):
                scopes.append(None)
            elif m := END.match(line):
                if m.group(1):
                    parts = m.group(1).split(".")
                    while parts and scopes:
                        top = scopes.pop()
                        if top is not None:
                            del parts[-len(top):]
                elif scopes:
                    scopes.pop()
            elif m := OPEN.match(line):
                prefix = [p for scope in scopes if scope for p in scope]
                structure = prefix + m.group(1).split(".")
            continue
        if structure and (m := FIELD.match(line)):
            for name in m.group(1).split():
                if BOUND.fullmatch(name):
                    found.append((".".join(structure), name, number))
    return found


def words_of(structure):
    parts = structure.split(".")
    own = [] if parts[-1] in GENERIC else [parts[-1]]
    return set(own + (parts[-2:-1] if len(parts) > 1 else []))


def strip_comments(text):
    out = []
    i, n, depth = 0, len(text), 0
    in_line = False
    in_string = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if c == "\\":
                i += 2
            else:
                if c == '"':
                    in_string = False
                i += 1
        elif c == "-" and nxt == "-":
            in_line = True
            i += 2
        elif c == "/" and nxt == "-":
            depth = 1
            i += 2
        elif c == '"':
            in_string = True
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def main():
    bounds = {}
    for file in lean_files("Lanes"):
        if "Check" not in file.parts and not file.name.endswith("Sound.lean"):
            for structure, name, line in bounds_of(file):
                bounds.setdefault(f"{structure}.{name}", (f"{file}:{line}", structure, name))
    tests = [set(re.findall(r"\w+", strip_comments(file.read_text()))) for file in lean_files("Tests", "examples")]
    untested = {key for key, (_, structure, name) in bounds.items()
                if not any(name in words and words & words_of(structure) for words in tests)}
    for key in sorted(untested - KNOWN):
        print(f"{bounds[key][0]}: no test names the bound `{key}`")
    for key in sorted(KNOWN - untested):
        print(f"scripts/bounds.py: `{key}` is named by a test now, or is no bound: take it out of KNOWN")
    print(f"{len(bounds)} bounds, {len(untested)} no test names, {len(KNOWN)} known")
    sys.exit(0 if untested == KNOWN else 1)


if __name__ == "__main__":
    main()
