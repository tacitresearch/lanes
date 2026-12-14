#!/usr/bin/env python3
"""A routine change to an application `lanes new` writes breaks none of its proofs or tests: to
its `Web.lean` alone this adds a page (`GET /about`, a route, a view, a read endpoint) and a form
(`POST /bump`, a route, a view, a write endpoint), as a user would, then builds the application
with warnings as errors, runs `lake test`, writes its receipt (`SPEC.md`, which now lists the new
routes) and runs `lanesReach --app`'s gates, with no edit to its `Proofs` or its tests.

    python3 scripts/routine_change.py <application dir>             # change it, then check it
    python3 scripts/routine_change.py --no-check <application dir>  # only change it

CI runs it on a fresh application (`.github/workflows/ci.yml`, job `app`); `test_routine_change.py`
checks the template still has the lines the change is made after.
"""

import pathlib
import re
import subprocess
import sys

# Each edit: the line it goes after (exactly one in the file), and what it adds. `{Db}` and
# `{Error}` are the application's database and error types, read from its `Router`.
EDITS = [
    ('def increment : Http.Route Unit := .post (.seg "increment")\n',
     'def about : Http.Route Unit := .get (.seg "about")\n'
     'def bump : Http.Route Unit := .post (.seg "bump")\n'),
    ("abbrev Router :=\n",
     None),  # placeholder: the views and handlers go before this line, see `change`
    ('    .write "increment" Routes.increment .anon fun r => increment r.request,\n',
     '    .read "about" Routes.about .anon fun _ => about,\n'
     '    .write "bump" Routes.bump .anon fun r => bump r.request,\n'),
]

HANDLERS = '''/-- What the application is, on a page of its own. -/
def AboutView : Html :=
  <>
    <p class="about">"A count that stops at its limit."</p>
    <Form route={{Routes.bump}} csrf={{.originOnly}}>
      <button type="submit">"Bump"</button>
    </Form>
  </>

def about : Http.ReadHandlerM {Db} {Error} Http.Response :=
  return .html (Page AboutView).document

/-- A second form that adds one, answered as `increment` answers. -/
def bump (request : Http.Request) : Http.HandlerM {Db} {Error} Cmd Http.Response := do
  let (view, status) := incrementView (← Http.HandlerM.cmd Cmd.increment)
{answer}
'''


def web_file(app: pathlib.Path) -> pathlib.Path:
    """The application's `Web.lean`: the one in its library's directory."""
    found = [p for p in app.glob("*/Web.lean") if p.parent.name not in ("Proofs", "Tests")]
    if len(found) != 1:
        sys.exit(f"routine_change: expected one <Name>/Web.lean in {app}, found {found}")
    return found[0]


def change(source: str) -> str:
    """`source`, a `Web.lean` the template wrote, with the page and the form added; exits naming
    the line it could not find once."""
    types = re.search(r"abbrev Router :=\n  Http\.Router (\w+) (\w+) Cmd\n", source)
    if types is None:
        sys.exit("routine_change: no `abbrev Router := Http.Router <Db> <Error> Cmd`")
    if "def bump" in source:
        sys.exit("routine_change: the change is already made")
    # `bump` answers with `increment`'s own line, so htmx finds the element it swaps into.
    answer = re.search(r"^  return Http\.Response\.view request .*\n", source, re.MULTILINE)
    if answer is None:
        sys.exit("routine_change: no `return Http.Response.view request ...` in `increment`")
    for anchor, added in EDITS:
        if source.count(anchor) != 1:
            sys.exit(f"routine_change: expected the line {anchor!r} once")
        if added is None:
            handlers = HANDLERS.format(Db=types[1], Error=types[2], answer=answer[0])
            source = source.replace(anchor, handlers + anchor)
        else:
            source = source.replace(anchor, anchor + added)
    return source


def main(argv: list[str]) -> int:
    only_change = "--no-check" in argv
    args = [a for a in argv if a != "--no-check"]
    if len(args) != 1:
        sys.exit(__doc__)
    app = pathlib.Path(args[0])
    web = web_file(app)
    web.write_text(change(web.read_text()))
    print(f"routine_change: added GET /about and POST /bump to {web}")
    if only_change:
        return 0
    for command in (["lake", "build", "--wfail"], ["lake", "test"],
                    ["lake", "exe", "lanesReach", "--app", ".", "--receipt", "--write"],
                    ["lake", "exe", "lanesReach", "--app", "."]):
        print("routine_change: " + " ".join(command), flush=True)
        if subprocess.run(command, cwd=app).returncode != 0:
            print(f"routine_change: `{' '.join(command)}` failed after a routine change",
                  file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
