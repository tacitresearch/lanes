#!/usr/bin/env python3
"""Extension check of the example applications' proofs: the inverse of `app_mutants.py`.

A mutant breaks a duty and the proofs must stop building; an extension adds something harmless
and the proofs must keep building. For each application below, one harmless endpoint is added
to each of its sub-routers (a read, and a write to a sub-router that writes, which runs the
harmless command where there is one), and one harmless command to its command type (it reads
nothing and writes nothing). Every proof must still build: a proof that counts the endpoints of
a sub-router (`rcases hep with rfl | rfl | rfl`), or the cases of its commands, or that reads an
endpoint by its place in the list, fails, and it is to be written over every endpoint or command
(`SubRouter.mem_mount`, a lemma of each command, a case that the harmless command's own proof
closes) instead.

A proof's classification of the commands (payments' `SignedHooks`, shelf's `MadeAs`, rookery's
`Op.token?`, `Op.session?` and `Op.visitor?`) names each command, with no default, so that a command added later
is classified when it is written and none passes as harmless by default. The harmless command
declares its own there: those entries are the one edit of `Proofs/` an extension makes, each named
`… classification`.

    python3 scripts/app_extensions.py              # every application, one after another
    python3 scripts/app_extensions.py chat site    # those of examples/chat and examples/site
    python3 scripts/app_extensions.py --list       # print every extension and run nothing
    python3 scripts/app_extensions.py --help       # print this and run nothing

An extension is the text of a mutant: (name, file, old text, new text), its name starting with
its application's, a directory of `examples/`. For each application, in its directory, with all
of its extensions applied at once and the files written back however the run ends:

1. `lake build` with the application as it is, which builds its default targets (its code,
   proofs, tests and executable): it must pass (`baseline`).
2. The same build of the application extended. `kept` when it passes. A Lean error at a line of
   `Proofs/` is `BROKEN`: the report names the declarations that stopped building. A Lean error
   elsewhere (the application's code, tests or executable) is `INVALID`: the extension does not
   compile, and its text is to be fixed here, with each place that matches over the commands (a
   classification a command must declare included). An old text not in its file exactly once is
   `STALE`.

The check fails on anything but `kept`, and on an error of the run (a timeout, a signal, a full
disk). CI runs it with `app_mutants.py` (`.github/workflows/mutants.yml`), one job for each
application (`--only examples/<name>`).
"""
import contextlib
import pathlib
import sys

import app_mutants
import mutants
from mutants import mutated, sh

LIMIT_S = 1800

# The harmless pieces each extension adds, the same in every application.
READ = '.read "lanes-extension-read" (.get (.seg "lanes-extension-read")) .anon fun _ =>\n' \
       '      return Http.Response.text "" 200'



def WRITE(command):
    """A harmless write endpoint: it runs `command`, when the application has a command type, and
    answers `200`."""
    run = f"      let _ ← Http.HandlerM.cmd {command}\n" if command else ""
    return ('    .write "lanes-extension-write" (.post (.seg "lanes-extension-write")) .anon fun _ => do\n'
            + run + '      return Http.Response.text "" 200')


EXTENSIONS = [
    # examples/counter: one sub-router (`counter`) and the command type `Cmd`.
    ("counter command", "examples/counter/Counter/Domain.lean",
     "  | increment : Cmd Count\n",
     "  | increment : Cmd Count\n  | lanesExtension : Cmd Unit\n"),
    ("counter command's transaction", "examples/counter/Counter/Domain.lean",
     "    | .increment => increment config.limit\n",
     "    | .increment => increment config.limit\n    | .lanesExtension => Pure.pure ()\n"),
    ("counter sub-router counter", "examples/counter/Counter/Web.lean",
     '    .static "assets" [stylesheet, Hx.script]\n  ]',
     '    .static "assets" [stylesheet, Hx.script],\n    ' + READ + ',\n' + WRITE("Cmd.lanesExtension")
     + '\n  ]'),

    # examples/chat: one sub-router (`chat`) and the command type `Cmd`.
    ("chat command", "examples/chat/Chat/Domain.lean",
     "  | say (line : Line) : Cmd ChatLine\n",
     "  | say (line : Line) : Cmd ChatLine\n  | lanesExtension : Cmd Unit\n"),
    ("chat command's transaction", "examples/chat/Chat/Domain.lean",
     "    | .say line => sayLine config line\n",
     "    | .say line => sayLine config line\n    | .lanesExtension => Pure.pure ()\n"),
    ("chat sub-router chat", "examples/chat/Chat/Web.lean",
     '    .static "assets" [stylesheet, Hx.script]\n  ]',
     '    .static "assets" [stylesheet, Hx.script],\n    ' + READ + ',\n' + WRITE("Cmd.lanesExtension")
     + '\n  ]'),

    # examples/site: two sub-routers (`site`, and the export's), and no command type of its own.
    ("site sub-router site", "examples/site/Site/Web.lean",
     '    .static "assets" [stylesheet]\n  ]',
     '    .static "assets" [stylesheet],\n    ' + READ + ',\n' + WRITE(None) + '\n  ]'),
    ("site sub-router export", "examples/site/Site/Web.lean",
     "endpoints := pages .files (fun _ _ => {}) ++ [.static \"assets\" [stylesheet]] }",
     "endpoints := pages .files (fun _ _ => {}) ++ [.static \"assets\" [stylesheet],\n      "
     + READ + "] }"),

    # examples/mirror: one sub-router (`mirror`), and no command type of its own.
    ("mirror sub-router mirror", "examples/mirror/Mirror/Web.lean",
     '    .read "file" Routes.file .anon fun r => file r.captures.text r.arrived_ms ]',
     '    .read "file" Routes.file .anon fun r => file r.captures.text r.arrived_ms,\n    ' + READ + ',\n'
     + WRITE(None) + ' ]'),

    # examples/payments: one sub-router (`shop`), a JSON API, and the command type `Cmd`.
    ("payments command", "examples/payments/Shop/Domain.lean",
     "  | webhook (w : Webhook) : Cmd Settled\n",
     "  | webhook (w : Webhook) : Cmd Settled\n  | lanesExtension : Cmd Unit\n"),
    ("payments command's classification", "examples/payments/Proofs/Web.lean",
     "  | _, .webhook _ => Signed config req\n",
     "  | _, .webhook _ => Signed config req\n  | _, .lanesExtension => True\n"),
    ("payments command's transaction", "examples/payments/Shop/Domain.lean",
     "    | .webhook w => webhookTxn w\n",
     "    | .webhook w => webhookTxn w\n    | .lanesExtension => Pure.pure ()\n"),
    ("payments sub-router shop", "examples/payments/Shop/Web.lean",
     "      | .unsigned => return Said.unsigned.response\n  ]",
     "      | .unsigned => return Said.unsigned.response,\n"
     '    .read "lanes-extension-read" (.get (.seg "lanes-extension-read")) .anon\n'
     "      (policy := RoutePolicy.api) fun _ => return Http.Response.text \"\" 200,\n"
     '    .write "lanes-extension-write" (.post (.seg "lanes-extension-write")) .anon\n'
     "      (policy := RoutePolicy.api) fun _ => do\n"
     "      let _ ← Http.HandlerM.cmd Cmd.lanesExtension\n"
     '      return Http.Response.text "" 200\n  ]'),

    # examples/shelf: two sub-routers (the shelf's own, and the sign-in's, which the library
    # makes) and the command type `ShelfCmd`.
    ("shelf command", "examples/shelf/Shelf/Domain.lean",
     "  | claimOAuthState (state : String) (expires_ms : Int64) : ShelfCmd Bool\n",
     "  | claimOAuthState (state : String) (expires_ms : Int64) : ShelfCmd Bool\n"
     "  | lanesExtension : ShelfCmd Unit\n"),
    ("shelf command's classification", "examples/shelf/Proofs/Invariants.lean",
     "  | .claimOAuthState .., _ | .openSession .., _ | .closeSession _, _ => False\n",
     "  | .claimOAuthState .., _ | .openSession .., _ | .closeSession _, _ => False\n  | .lanesExtension, _ => False\n"),
    ("shelf command's transaction", "examples/shelf/Shelf/Domain.lean",
     "      Auth.Rows.OAuthStates.claim ShelfDb.oauthStatesRef state expires_ms\n",
     "      Auth.Rows.OAuthStates.claim ShelfDb.oauthStatesRef state expires_ms\n"
     "    | .lanesExtension => Pure.pure ()\n"),
    ("shelf sub-router shelf", "examples/shelf/Shelf/Web.lean",
     '      .static "assets" [stylesheet, uploadScript]\n    ]',
     '      .static "assets" [stylesheet, uploadScript],\n      ' + READ + ',\n'
     '      .write "lanes-extension-write" (.post (.seg "lanes-extension-write")) .required fun _ => do\n'
     '        let _ ← Http.HandlerM.cmd ShelfCmd.lanesExtension\n'
     '        return Http.Response.text "" 200\n    ]'),
    ("shelf sub-router sign-in", "examples/shelf/Shelf/Web.lean",
     "    Http.SubRouter ShelfDb ShelfError ShelfCmd (C := ShelfCall) (A := ShelfReply) :=\n"
     "  (OAuth.subRouter signIn Routes.signInAt",
     "    Http.SubRouter ShelfDb ShelfError ShelfCmd (C := ShelfCall) (A := ShelfReply) :=\n"
     "  let sub := (OAuth.subRouter signIn Routes.signInAt"),
    ("shelf sub-router sign-in's endpoint", "examples/shelf/Shelf/Web.lean",
     "      | .answer (.head _) | .unknown => .unknown\n\n/-- The shelf's router",
     "      | .answer (.head _) | .unknown => .unknown\n"
     "  { sub with endpoints := List.append sub.endpoints [\n"
     "      .read \"sign-in-lanes-extension-read\" (.get (\"lanes-extension\" /> .seg \"read\")) .anon fun _ =>\n"
     "        return Http.Response.text \"\" 200] }\n\n/-- The shelf's router"),

    # examples/rookery: two sub-routers (the browser's and the API's) and the commands `Op`.
    ("rookery command", "examples/rookery/Rookery/Domain/Commands.lean",
     "  | api (at_s : Int64) (token : Generation) (seq : Seq) (action : Action) : Op ApiReply\n",
     "  | api (at_s : Int64) (token : Generation) (seq : Seq) (action : Action) : Op ApiReply\n"
     "  | lanesExtension (session : Option SessionId) : Op Unit\n"),
    ("rookery command's classification (visitor)", "examples/rookery/Proofs/Invariants.lean",
     "  | .signUp .. | .logOut .. | .newToken .. | .web .. | .api .. => none\n",
     "  | .signUp .. | .logOut .. | .newToken .. | .web .. | .api .. => none\n"
     "  | .lanesExtension _ => none\n"),
    ("rookery command's classification (token)", "examples/rookery/Proofs/Web.lean",
     "  | .signUp .. | .logIn .. | .logOut .. | .newToken .. | .web .. => none\n",
     "  | .signUp .. | .logIn .. | .logOut .. | .newToken .. | .web .. => none\n"
     "  | .lanesExtension _ => none\n"),
    ("rookery command's classification (session)", "examples/rookery/Proofs/Web.lean",
     "  | .signUp .. | .logIn .. | .api .. => none\n",
     "  | .signUp .. | .logIn .. | .api .. => none\n"
     "  | .lanesExtension session => session\n"),
    ("rookery command's transaction", "examples/rookery/Rookery/Domain/Commands.lean",
     "    | .api at_s token seq action => apiTxn config at_s n token seq action\n",
     "    | .api at_s token seq action => apiTxn config at_s n token seq action\n"
     "    | .lanesExtension _ => Pure.pure ()\n"),
    ("rookery sub-router browser", "examples/rookery/Rookery/Web/Router.lean",
     '      .read "profile" Routes.profile .optional profile\n    ] }',
     '      .read "profile" Routes.profile .optional profile,\n      ' + READ + ',\n'
     '      .write "lanes-extension-write" (.post (.seg "lanes-extension-write")) .required fun r => do\n'
     "        let _ ← HandlerM.cmd ⟨r.me.user.name, .lanesExtension (some r.me.user.session)⟩\n"
     '        return Http.Response.text "" 200\n    ] }'),
    ("rookery sub-router api", "examples/rookery/Rookery/Web/Router.lean",
     '    .read "api-profile" Routes.profile .anon apiProfile\n  ]',
     '    .read "api-profile" Routes.profile .anon apiProfile,\n'
     '    .read "api-lanes-extension-read" (.get (.seg "lanes-extension-read")) .anon fun _ =>\n'
     '      return Http.Response.text "" 200,\n'
     '    .write "api-lanes-extension-write" (.post (.seg "lanes-extension-write")) .required fun r => do\n'
     "      let _ ← HandlerM.cmd ⟨r.me.user.name, .lanesExtension none⟩\n"
     '      return Http.Response.text "" 200\n  ]'),
]


def app_of(path):
    """The application's directory: `examples/<name>`."""
    return "/".join(path.split("/")[:2])


def build_verdict(code, out, read=lambda path: []):
    """How the build of an application ended: `kept` when it passed; `broken` at a Lean error in
    `Proofs/` or in a theorem of its own code, with each declaration that stopped building
    (`read` gives a file's lines); `invalid` at one elsewhere (its code, its tests, its
    executable): the extension does not compile; and `error` when it failed with no Lean error at
    a line or for a reason of the machine."""
    how, word = app_mutants.build_verdict(code, out, LIMIT_S, read)
    if how == "passed":
        return "kept", "every proof builds"
    if how == "proved":
        return "broken", word
    if how in ("tested", "invalid"):
        place = word.split(" does not build")[0]
        return "invalid", f"{place} does not build: the extension does not compile, fix its text here"
    return how, word


WORDS = {"kept": "kept    ", "broken": "BROKEN  ", "invalid": "INVALID ", "stale": "STALE   ",
         "error": "ERROR   ", "baseline": "BASELINE"}


@contextlib.contextmanager
def extended(entries):
    """Each file of `entries` with all of its extensions applied, inside the block."""
    with contextlib.ExitStack() as stack:
        texts = {}
        for _, path, old, new in entries:
            texts.setdefault(path, pathlib.Path(path).read_text())
            texts[path] = texts[path].replace(old, new)
        for path, text in texts.items():
            stack.enter_context(mutated(pathlib.Path(path), text))
        yield


def stale(entries):
    """The names of the extensions whose old text is not in their file exactly once."""
    return [name for name, path, old, _ in entries if pathlib.Path(path).read_text().count(old) != 1]


def verdict(app):
    """How `lake build` of the application in `app` (its code, proofs, tests and executable, its
    default targets) ends as its code now is."""
    def read(path):
        try:
            return pathlib.Path(app, path).read_text().splitlines()
        except OSError:
            return []
    code, out = sh("lake build", app, LIMIT_S)
    return build_verdict(code, out, read)


def run(app, entries):
    """The verdict of one application: its baseline, then the build with every extension."""
    how, word = verdict(app)
    if how != "kept":
        return "baseline", f"as it is: {word}"
    if names := stale(entries):
        return "stale", f"the text to change is not in its file exactly once: {', '.join(names)}"
    with extended(entries):
        how, word = verdict(app)
    sh("lake build", app, LIMIT_S)
    return how, word


def main():
    args = sys.argv[1:]
    if {"--help", "-h"} & set(args):
        print(__doc__.strip())
        return
    mutants.stop_on_signals()
    only = None
    if "--only" in args:
        k = args.index("--only")
        if k + 1 == len(args):
            sys.exit("--only needs a value")
        only = args.pop(k + 1)
        args.pop(k)
    unknown = [a for a in args if a.startswith("-") and a != "--list"]
    if unknown:
        sys.exit(f"unknown option {unknown[0]}: see --help")
    wanted = [a for a in args if not a.startswith("--")]
    apps = list(dict.fromkeys(app_of(e[1]) for e in EXTENSIONS))
    apps = [a for a in apps if (not wanted or any(w in a for w in wanted)) and only in (None, a)]
    if not apps:
        sys.exit("no application is chosen")
    if "--list" in args:
        for app in apps:
            for name, path, *_ in EXTENSIONS:
                if app_of(path) == app:
                    print(f"{name}\n    {path}")
        print(f"{len(apps)} applications")
        return
    failed = False
    for app in apps:
        how, word = run(app, [e for e in EXTENSIONS if app_of(e[1]) == app])
        failed = failed or how != "kept"
        print(f"{WORDS[how]} {app}: {word}", flush=True)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
