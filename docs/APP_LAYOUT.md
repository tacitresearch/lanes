# Application layout

Every Lanes application follows one directory layout, designed so humans and coding agents know
immediately where every piece of code belongs, Lean's incremental compiler stays fast, and Lake
guarantees that proofs and tests are never linked into the production binary.

The layout defines **optional slots**, not mandatory folders: a pure backend worker omits `Web/` and
`assets/`; a JSON API omits HTML views and `assets/`; a small app starts in two files and a stylesheet (`Domain.lean`,
`Web.lean` and `assets/style.css`, as `lake exe lanes new` generates) and splits slots out only as modules grow.

## Top-level trust boundaries

Split every application into three top-level Lake libraries beside `Main.lean` and, where used, `migrations/` and
(for full-stack web apps) `assets/`:

```text
my-app/
├── MyApp/                  # Production library only (linked into the binary)
│   ├── Config.lean         # (optional) typed Config structs and Environment.Reader
│   ├── Schema.lean         # lanes_data schema tables, domain subtypes, Db.Migration defs
│   ├── Domain.lean         # (or Domain/*.lean) pure QueryM/TxnM logic — zero IO, zero HTML
│   ├── Jobs.lean           # (or Jobs/*.lean, optional) outbox workers, cron loops
│   ├── Services/           # (optional) external API/vendor clients (e.g. Stripe.lean)
│   ├── Web.lean            # (or Web/*.lean, optional) pure Router, Auth, HTML/JSON
│   │   ├── Auth.lean       #   AuthScheme, session/token helpers, Route definitions
│   │   ├── Layout.lean     #   base HTML shell, nav, static assets (include_str)
│   │   ├── Components/     #   reusable Lanes.Html fragments (optional)
│   │   ├── Pages/          #   HTML page handlers / endpoints (optional)
│   │   ├── Api/            #   JSON API endpoints (optional)
│   │   └── Router.lean     #   root Router assembling mounted SubRouters
│   └── Serve.lean          # (optional) thin store-generic IO wiring (Site.serve, workers)
├── Main.lean               # CLI entrypoint: env/flags → DB driver → Serve
├── migrations/             # (optional) SQL files for `lanes schema check`; the examples declare `Db.Migration`s in Lean
├── assets/                 # (optional) static CSS/JS/images embedded via include_str
├── Proofs/                 # Separate Lake library (imports MyApp + Lanes.Proofs)
│   ├── Invariants.lean     # (optional) shared state and authorization predicates
│   ├── Domain.lean         # (or Proofs/*.lean mirroring MyApp/Domain/)
│   ├── Web.lean            # (optional) RouterSound policy, auth, and CSRF proofs
│   └── Axioms.lean         # Single #guard_msgs #print axioms gate for headline theorems
├── Tests/                  # Separate test library/exe (imports MyApp + Lanes.Testing)
│   ├── Fakes/              # (optional) test fakes for MyApp/Services/
│   ├── Model.lean          # (optional) Check.Service.model checks and Find.Db searches
│   ├── Web.lean            # (optional) pure Http.Loopback tests
│   ├── Live.lean           # (optional) live HTTP / PostgreSQL / restart tests
│   └── Main.lean           # `lake test` entrypoint (`check`)
├── lakefile.toml
├── AGENTS.md
├── SPEC.md                 # Generated receipt: commands, migrations, routes, theorem statements
└── TRUST.md
```

`SPEC.md` is written by `lake exe lanesReach --app . --receipt --write` from the built modules and
is not edited by hand: `lake exe lanesReach --app .` fails when it differs from the build. Commit
it with the change that moved it and review its diff, which is what the application guarantees:
the statement of each gated theorem, the propositions it names, each command and row-changing
migration with its theorems, and each route with its method, path and whether a login is required.

## Optional slots by service shape

Storage, HTTP interface, outside services, and process mode are orthogonal (`README.md`, "Shapes &
examples"; verified guarantees and limits in `TRUST.md`). Keep only the slots your shape uses:

- **Full-stack live web app** (`examples/rookery`, `examples/chat`, `examples/counter`): keep
  `Schema`, `Domain`, `Web`, `migrations/`, and `assets/`.
- **JSON API & outbox microservice** (`examples/payments`): keep `Schema`, `Domain`, `Jobs`,
  `Services`, `Web`, and `migrations/`; omit HTML views and `assets/`.
- **Worker-only service** (`examples/payments` `--worker-only`): call `App.run` with
  `router := fun _ => Http.Router.of []` (default), keeping schema checks, workers, pruners, and
  `/healthz` + `/readyz` + `/metrics`.
- **CLI / batch / admin tool** (`examples/payments` `cli`): open a sealed `App.StoreHandle` via
  `App.withStore` so CLI writes go through `App.Spec`'s proved command alphabet.
- **Store-less, session-cookie, or static site** (`examples/site`): pass `spec := App.Spec.unit`
  with empty `schema`, `migrations`, and `stores` (`Db.Choice.none`), omitting `Schema`, `Jobs`, and
  `migrations/`.

## Where every change goes

| What you are adding | Where it goes |
| --- | --- |
| Typed `Config` or `Environment.Reader` | `MyApp/Config.lean` (or `MyApp/Schema.lean` / `Main.lean` in small apps) |
| Schema (`lanes_data schema`, `live table`), domain subtype, `Db.Migration` (`Db.Migration.ofSchema`) | `MyApp/Schema.lean` (or `MyApp/Domain.lean` in small apps); optionally `migrations/000N_*.sql` |
| Business transaction (`TxnM`) or read-only query (`QueryM`) | `MyApp/Domain.lean` or `MyApp/Domain/<Feature>.lean` |
| Outbox worker, cron loop, verdict classifier | `MyApp/Jobs.lean` or `MyApp/Jobs/<Worker>.lean` |
| External API client (e.g. Stripe) | `MyApp/Services/<Vendor>.lean` (its fake goes in `Tests/Fakes/<Vendor>.lean`) |
| Route, `AuthScheme`, `Cors`, HTML view, JSON endpoint, `SubRouter` | `MyApp/Web.lean` or `MyApp/Web/{Auth,Layout,Views,Pages,Api,Router}.lean` |
| Static CSS, JS, or small embedded assets | `assets/<file>` loaded via `Static.Asset` + `include_str` (with `[[input_dir]]` in `lakefile.toml`) |
| `App.Spec` (commands, workers, prune tasks) & `App.BoundWorker` | `MyApp/Domain.lean` (`App.Spec`), paired with `App.BoundWorker` IO adapters in `MyApp/Serve.lean` or `Main.lean` |
| Environment loading, DB driver choice, `main` | `Main.lean` |
| Theorem (`DbM.Preserves`, `App.Spec.invariant_sql`, `Migration.Keeps`, `RouterSound`) | `Proofs/<Feature>.lean` + one gate line in `Proofs/Axioms.lean` |
| Model check, `Find.Db` search, `Http.Loopback` test, live test | `Tests/Main.lean` or `Tests/{Model,Web,Live}.lean` |
| A changed theorem statement, command, row-changing migration, or route | The above, then `lake exe lanesReach --app . --receipt --write` and the `SPEC.md` diff in the same commit |

## Static assets and Lake's artifact cache

Keep stylesheets and client scripts as real files under `assets/` rather than inline Lean strings,
and embed them into `Static.Asset` with `include_str` (relative to the Lean file):

```lean
def style : String := include_str "../../assets/style.css"

def assets : List Static.Asset :=
  [Static.Asset.ofText ["style.css"] style]
```

Because Lake hashes module sources and imports without tracking `include_str` paths, declare
`assets/` as an `[[input_dir]]` target in `lakefile.toml` and add it to the production library's
`needs` (see `examples/rookery/lakefile.toml`):

```toml
[[input_dir]]
name = "assets"
path = "assets"
text = true

[[lean_lib]]
name = "MyApp"
globs = ["MyApp.+"]
needs = ["@/assets"]
```

## Forms and htmx

A form that targets a route is the component `Form` (`Lanes/Web/Html/Form.lean`). It takes the
route, so its method and action cannot disagree with the router, and for a route that is not `GET`
it must say how its submit passes the sub-router's CSRF check: leaving `csrf` out does not compile.

```lean
<Form route={Routes.say} csrf={.token me.csrfToken} id="say">
  <input name="line"/>
  <button type="submit">"Say"</button>
</Form>
```

- `csrf={.token t}` renders the hidden field the check reads. `t` is the session's token: the
  `csrfToken` of the `AuthenticatedAs` a handler is given, or `Auth.formToken keys sessionKey`.
- `csrf={.originOnly}` renders no field. A sub-router checks only the `Origin` of a request that
  has no session, so this is what a form of an application without sessions says. Under a cookie
  session such a submit is answered `403`.
- A `GET` form takes no `csrf` and renders none: its fields go into the URL.
- `path={…}` gives the route's path parameters, when it has any. A `PUT`, `PATCH` or `DELETE`
  route is posted with a hidden `_method` field.

For htmx, serve `Hx.script` and put `Hx.Head` in the page's `<head>` with the same value the forms
take:

```lean
<head><title>"Shelf"</title><Hx.Head csrf={.token me.csrfToken}/></head>
…
<Form route={Routes.save} csrf={.token me.csrfToken} htmx {Hx.target "#out"}>…</Form>
<button {Hx.request Routes.remove 7}>"Remove"</button>
…
.static "assets" [stylesheet, Hx.script]
```

`Hx.script` is htmx 2.0.11, vendored, followed by a few lines that send the token `Hx.Head`
rendered in the `X-CSRF-Token` header of every htmx request that is not a `GET` (pass
`csrfHeader` to `Hx.Head` when the sub-router's `AuthScheme.csrfHeader` is another). That is how
an htmx element that is in no form, and an htmx `DELETE` (whose fields htmx sends in the URL),
pass the check: `hx-headers` and `hx-vals` are refused in templates, because htmx evaluates them.
The same lines turn that evaluation off, keep htmx from running a `<script>` it swaps in, and
have it swap in a `422`, the status of a form answered with its errors.

A `Form` with `htmx` is still the plain form, with `method`, `action` and its hidden fields, so it
submits where the script did not load. For an htmx `DELETE` it also renders `hx-params`, which
keeps the token and `_method` fields out of the URL, and the script sends the form's token in the
header when the page has no `Hx.Head`. `examples/counter` submits its form by htmx;
`LanesTests/Csrf.lean` has the cases of the check.

## Import DAG (enforced by `lanes lint`)

Dependencies flow strictly one way:

```text
MyApp.Config / MyApp.Schema → MyApp.Domain → MyApp.Jobs / MyApp.Web → MyApp.Serve → Main
                                   ↑                  ↑
                   MyApp.Services ─┘                  │
                                   │                  │
                                 Proofs             Tests
```

- **Production code (`MyApp/`, `Main.lean`) never imports `Proofs.*`, `Tests.*`, `Lanes.Proofs`,
  or `Lanes.Testing`.** Because `MyApp`, `Proofs`, and `Tests` are separate `[[lean_lib]]` targets
  in `lakefile.toml`, the production binary links no proofs and no test fakes.
- **Pure domain code (`MyApp/Schema.lean`, `MyApp/Domain.lean`, `MyApp/Domain/*`) never imports
  `MyApp.Web`, `MyApp/Serve`, IO code, or a database driver (`Lanes.Services.Postgres`,
  `Lanes.Services.Sqlite`).** Keep worker wiring and vendor HTTP clients in `MyApp/Jobs.lean` and
  `MyApp/Services/`.
- **Store-generic wiring (`MyApp/Serve.lean`) takes a `Db.Store`** (what `Database.store` makes)
  and never imports a concrete database driver. Only `Main.lean` and `Tests/` import
  `Lanes.Services.Postgres` or `Lanes.Services.Sqlite`, so every server and worker runs identically
  on the in-memory store, SQLite, and PostgreSQL.
- **Theorems live only in `Proofs/`**, never mixed into executable modules under `MyApp/`. Keeping
  proofs separate means a broken proof never blocks `lake test` from running model checks, and
  iterating on one feature's proofs only recompiles that proof file.
- **Test fakes and integration tests live only in `Tests/`**, never under `MyApp/`.

## Scaling from small to large without refactoring

Start with the minimal layout generated by `lake exe lanes new my-app` (see `examples/counter`):

- `MyApp/Domain.lean` (schema + `QueryM`/`TxnM` + the commands the store runs (`Cmd`, `cmdHandler`) + migrations in one file)
- `MyApp/Web.lean` (routes + views + `Router` + `start`)
- `assets/style.css`, embedded by `MyApp/Web.lean` with `include_str`; the lakefile names `assets/` as an `[[input_dir]]` the library `needs`, so an edit rebuilds it
- `Proofs/Domain.lean` (the service model, its properties, and the theorems) and `Proofs/Axioms.lean`
- `Tests/Main.lean` and `Main.lean`

When a file grows past ~150–200 lines, split it inside its own layer without changing any top-level
boundary:

1. Extract `MyApp/Schema.lean` (and `MyApp/Config.lean` if config grows) when tables and domain
   types grow.
2. Split `MyApp/Domain.lean` into feature modules (`MyApp/Domain/{Auth,Posts,...}.lean`), each
   writing typed `QueryM`/`TxnM` functions over the shared `lanes_data schema`, with one
   command type (`CmdHandler`) naming every write the router issues, and one `App.Spec` naming
   it beside every worker and prune task. In `Proofs/`, prove each command's `DbM.Preserves`
   independently and lift them to the service (`Check.Service.invariant`) and, with one
   obligation per component (`App.Spec.Preserves`), across all SQL runs (`App.Spec.invariant_sql`).
3. Extract background workers, outbox consumers, and service bridges into `MyApp/Jobs.lean` (or
   `MyApp/Jobs/*.lean`) so `MyApp/Domain.lean` stays focused on core state transitions and queries
   (see `examples/payments/Shop/Jobs.lean`).
4. Split `MyApp/Web.lean` into `MyApp/Web/{Auth,Layout,Views,Router}.lean` (or `Pages/` and `Api/`)
   plus `MyApp/Serve.lean`. Organize route groups as independent `Http.SubRouter`s (each with its
   own `name`, `prefixSegs`, `AuthScheme`, and error formatting) and assemble them with
   `Http.Router.of [browser.mount, api.mount]`, the one way to build a router (using `Route.under`
   when typed `Route.link` values carry the prefix). A sub-router's `name` is its identity: its
   rate limit's bucket is kept under it, and a server does not start on two of one name.
5. Split `Proofs/Domain.lean` into `Proofs/{Invariants,Domain,Web}.lean` mirroring the feature
   modules, all gated from `Proofs/Axioms.lean`.
6. Split `Tests/Main.lean` into `Tests/{Model,Web,Live}.lean` + `Tests/Fakes/` as needed.
