# chat

```bash
lake build --wfail
lake test
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test
lake exe check find
lake exe lanes dev
lake exe lanes routes
lake exe chat --memory 8080
DATABASE_URL=sqlite:chat.db lake exe chat 8080
DATABASE_URL=postgresql://USER@HOST/DB LANES_LIVE_KEY=<32 or more bytes> lake exe chat 8080
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe chat --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing.

Before writing a helper, search the API docs: <https://tacitresearch.github.io/lanes/Lanes.html>. The
`Lanes` page indexes the library's areas, `Lanes.Testing` and the services included, and each
module it lists says what it gives, when to use it, and what it replaces. A query, cookie, form, request or test
helper the library has is used from it, not written again here.

Each file has one place: settings in `Chat/Config.lean`, the table and what a valid line is in
`Chat/Schema.lean`, migrations in `Chat/Migrations.lean`, queries, the command and the invariant
in `Chat/Domain.lean`, routes and views in `Chat/Web.lean`, the `App.Config` that `Main` runs in
`Chat/Serve.lean`, the room as the model check runs it and its properties in `Chat/Model.lean`,
theorems in `Proofs/`, and checks in `Tests/`. The tests import no proof, so `lake test` runs
while a proof is broken; `Proofs/Checked.lean` imports the tests' setups instead, so the theorems
are of the runs the tests check.

A page or a form on a new path is added in `Chat/Web.lean` alone: its route in `Routes`, its view,
its handler, and its endpoint in `subRouter`. No proof names an endpoint, so none changes. A test makes each request from
its route (`Web.Routes.home.request () ()`) in a `Http.Loopback.session`.

A change to `say` changes `Proofs/Domain.lean`: `cmd_preserves` keeps the room `Valid`, and
`say_above`, `say_commits` and `say_refused_full` say what a say does. Each guarantee has a mutant in
`scripts/app_mutants.py` that its proof or a test kills (`python3 scripts/app_mutants.py chat`, from
the repository's root); an edited line needs its entry updated.

Settings are environment variables read once at start, from the process and from `.env` (a
filled-in copy of `.env.example`, gitignored), where the process wins. `.env.example` is what
`chat --env-example` prints from the reader; `lanesReach --app .` fails when it is stale.

`SPEC.md` is what is proved of this application: its commands, migrations, routes and the
statements of its gated theorems. `lanesReach --app .` fails when it is not what the build says,
and `--receipt --write` rewrites it: review its diff like code.
