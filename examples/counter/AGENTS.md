# counter

```bash
lake build --wfail
lake test
LANES_REQUIRE=postgres LANES_POSTGRES=127.0.0.1:5432 lake test
lake exe check find
lake exe lanes dev
lake exe lanes routes
lake exe counter --memory 8080
DATABASE_URL=sqlite:counter.db lake exe counter 8080
PGHOST=... PGUSER=... PGDATABASE=... LANES_LIVE_KEY=$(openssl rand -hex 32) lake exe counter 8080
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe counter --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing.

Before writing a helper, read the cookbook and module index locally in
`.lake/packages/lanes/docs/COOKBOOK.md` and `.lake/packages/lanes/Lanes.lean` (plus
`.lake/packages/lanes/docs/`), or search the API docs at
<https://tacitresearch.github.io/lanes/Lanes.html>. Each module listed there says what it gives,
when to use it, and what it replaces. A query, cookie, form, request or test helper the library
has is used from it, not written again here.

`lanes dev` builds the application, serves it on `--memory`, and builds and serves it again when a
file changes (arguments after `--` go to the application, such as a port). A build that fails
is printed, and nothing is served until a change builds. `lanes routes` prints the routes of the
built application, as `SPEC.md` holds them.

Each file has one place: settings in `Counter/Config.lean`, tables in `Counter/Schema.lean`,
migrations in `Counter/Migrations.lean`, queries, transactions and commands in
`Counter/Domain.lean`, routes, views and handlers in `Counter/Web.lean`, the application as the
model check runs it in `Counter/Model.lean`, the `App.Config` it is served with in
`Counter/Serve.lean`, theorems in `Proofs/`, and checks in `Tests/`. A file that grows is split
inside its place (`Counter/Domain/*.lean`). `lanes lint` checks what each imports; the tests
import no proof, so `lake test` runs while a proof is broken. `Proofs/Checked.lean` proves the
theorems are of the runs the tests check.

A page or a form on a new path is added in `Counter/Web.lean` alone: its route in `Routes`, its
view, its handler, and its endpoint in `subRouter`. No proof names an endpoint, so none changes;
the receipt lists the new route, so write it again. A test makes each request from its route
(`Web.Routes.home.request () ()`) in a `Http.Loopback.session`, so a request added renumbers
nothing and a route renamed moves the requests with it.

An element another names has an `Html.Id`, declared once beside its view
(`def countId : Html.Id := .lit "counter"`) and used by name: `id={countId}`,
`<Live … id={countId}>`, `Hx.target (.id countId)`. `id="…"` does not compile. A test reads a
page by its elements, not by its spelling: `page r fun p => …` (`Lanes.Testing.page`) with
`p.byId countId`, `p.formFor? Web.Routes.increment ()`, `p.elements "li"`, `e.attr? "href"`,
`e.has (Hx.target (.id countId))` and `e.text`, and `p.missingTargets.isEmpty` on each whole
page that has an htmx form. `shows` is for the text a person reads.

Settings are environment variables read once at start (`setup` in `Counter/Config.lean`), from
the process and from `.env`, where the process wins. `.env` is a filled-in copy of
`.env.example` that holds secrets, so it stays out of git (`.gitignore` lists it). `.env.example`
is what `counter --env-example` prints from the reader; `lanesReach --app .` fails when it is
stale.

`SPEC.md` is what is proved of this application: its commands, migrations, routes and the
statements of its gated theorems. `lanesReach --app .` fails when it is not what the build says,
and `--receipt --write` rewrites it: review its diff like code.
