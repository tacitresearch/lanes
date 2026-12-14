# rookery

```bash
lake build --wfail
lake test
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test
lake exe check find
lake exe lanes dev
lake exe lanes routes
lake exe rookery --memory 8080
[ -f .env ] || printf 'ROOKERY_KEY=%s\nROOKERY_PEPPER=%s\n' "$(openssl rand -hex 32)" "$(openssl rand -hex 32)" > .env
DATABASE_URL=sqlite:rookery.db lake exe rookery 8080
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe rookery --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing, and from the repository's root `python3 scripts/app_mutants.py rookery --jobs 4` after
changing a command, a guard or a theorem: each line it mutates is an exact source line, so a line
edited needs its entry updated.

Before writing a helper, search the API docs: <https://tacitresearch.github.io/lanes/Lanes.html>. The
`Lanes` page indexes the library's areas, `Lanes.Testing` and the services included, and each
module it lists says what it gives, when to use it, and what it replaces. A query, cookie, form, request or test
helper the library has is used from it, not written again here.

Each file has one place: limits and settings in `Rookery/Config.lean`, tables and their value
types (`Name`, `Body`, `PasswordHash`, and the ids `PostId`, `Seq`, `SessionId`, `Generation`) in
`Rookery/Schema.lean`, migrations in
`Rookery/Migrations.lean`, queries, transactions, commands and invariants in `Rookery/Domain/`,
routes, auth, views and handlers in `Rookery/Web/`, what the store and keys need at start in
`Rookery/Serve.lean`, the application as the model check runs it in `Rookery/Model.lean`,
theorems in `Proofs/`, and checks in `Tests/` (shared fixtures in `Tests/Fixtures.lean`).
`lanes lint` checks what each imports; the tests import no proof, so `lake test` runs while a
proof is broken.

A page or a form on a new path is added in `Rookery/Web/` alone: its route in `Web/Routes.lean`,
its view, its handler, and its endpoint in `browserSubRouter` or `apiSubRouter`. No proof counts
the endpoints: `router_requires_auth`, `router_enforces_csrf`, `router_405_on_wrong_method` and
`api_commands_as_token` are about every endpoint a sub-router declares, so a new endpoint of the
API's must command as its token's member to keep `api_commands_as_token`. The read
confidentiality theorems (`*_confidential`) each name the one route they are about. A new write is
a `Cmd` with its `cmd_preserves` case. What a command's outcome says, to a browser and to a bot,
is one function, `Said.outcome`. The receipt lists the new route, so write it again. A test makes each request
from its route (`formPost Web.Routes.post …`) in a `Http.Loopback.session`.

An element another names has an `Html.Id`, declared once beside its view (`Web.noticeId`,
`Web.timelineId`). A test reads a page by its elements, not by its spelling:
`page r fun p => …` with `p.byId`, `p.formFor?`, `p.elements` and `e.text`.

Settings are environment variables read once at start, from the process and from `.env` (a
filled-in copy of `.env.example`, gitignored), where the process wins. `.env.example` is what
`rookery --env-example` prints from the reader; `lanesReach --app .` fails when it is stale.

`SPEC.md` is what is proved of this application: its commands, migrations, routes and the
statements of its gated theorems. `lanesReach --app .` fails when it is not what the build says,
and `--receipt --write` rewrites it: review its diff like code.
