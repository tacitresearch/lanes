# Application layout

Every Lanes application follows one directory layout, designed so humans and coding agents know
immediately where every piece of code belongs, Lean's incremental compiler stays fast, and Lake
guarantees that proofs and tests are never linked into the production binary.

The layout defines **optional slots**, not mandatory folders: a pure backend worker omits `Web/` and
`assets/`; a JSON API omits HTML views and `assets/`; a small app starts in two files (`Domain.lean`
and `Web.lean`, as `lake exe lanes new` generates) and splits slots out only as modules grow.

## Top-level trust boundaries

Split every application into three top-level Lake libraries beside `Main.lean`, `migrations/`, and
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
├── migrations/             # Plain SQL migrations (or schema-generated DDL) run in order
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
└── TRUSTED.md
```

## Four axes and common shapes

Every Lanes application is one combination of four independent choices, served through the same
`App.Config`, `Http.Router`, and `Db.Program.Of` task algebra with zero separate "stateless" or
"worker" framework forks:

| Axis | Options |
| --- | --- |
| **Durable state** | `none` (`Unit` / `Db.Choice.none`) · encrypted/signed client cookie (`Auth.box` / `Auth.sign`) · in-memory (`--memory`) · SQLite (`sqlite:PATH`) · PostgreSQL (`DATABASE_URL`) |
| **Interface** | HTML (`Lanes.Html`) · JSON (`ToJson` / `FromJson`) · SSE live (`RouteProgram.withLiveQuery` + `/_lanes/live`) · static assets (`Http.Endpoint.static`) · none (`Http.Router.empty`) |
| **Outside services** | none · S3 · Redis · vendor HTTP behind a durable outbox (`Db.Jobs` + `Db.Lease`) · request-time modelled call (`Http.RouteProgram.runCall`, `OAuth.subRouter`) |
| **Process kind** | HTTP server (`App.run`) · worker-only (`App.run` with `router := fun _ => Http.Router.empty`) · CLI / batch (`App.withStore`) · build-time static export · pure library (`Lanes.Check`, codecs, crypto) |

Because every slot inside `MyApp/` is optional, one layout covers every shape without empty
folders or ceremony:

- **Full-stack web application** (`PostgreSQL`/`SQLite` × HTML + live SSE + JSON × server) — keep
  `MyApp/Schema.lean`, `MyApp/Domain/`, `MyApp/Web/` (`Http.Endpoint.read`, `Http.Endpoint.write`,
  `Http.Endpoint.static`), `MyApp/Serve.lean`, `Main.lean`, `migrations/`, and `assets/`
  (see `examples/rookery`, `examples/chat`, and `examples/counter`).
- **JSON API & transactional outbox microservice** (`PostgreSQL` × JSON × outbox HTTP × server) —
  keep `MyApp/Schema.lean`, `MyApp/Domain/`, `MyApp/Jobs.lean`, `MyApp/Services/`,
  `MyApp/Web/`, `Main.lean`, and `migrations/`; omit HTML views and `assets/`
  (see `examples/payments`).
- **Backend worker / scheduled service** (`PostgreSQL` × no public routes × outbox/prunes ×
  worker-only) — run `App.run` with `router := fun _ => Http.Router.empty` (default), keeping
  schema verification, `Db.Jobs` workers, `Db.PruneTask` loops, and `/healthz` + `/readyz` +
  `/metrics` while answering `404` on public paths (see `examples/payments` `--worker-only`).
- **CLI / batch / admin tool** (`PostgreSQL`/`SQLite` × CLI) — open the configured store through
  `App.withStore`, receiving a sealed `App.StoreHandle` that runs `QueryM` reads and only `App.Spec`'s
  proved command alphabet so `App.Spec.invariant_sql` continues to hold across CLI writes
  (see `examples/payments` `cli`).
- **Store-less site, session-cookie app, or static generator** (`none` / cookie × HTML + assets ×
  server or build-time export) — pass `spec := App.Spec.unit` with `schema := []`,
  `migrations := []`, and `stores := []`; `App.run` selects `Db.Choice.none` automatically without
  `--memory` or `DATABASE_URL`, keeping `Http.Router` guards, `Http.Access`, `Lanes.Html`,
  `Auth.box` session cookies, and `Http.Loopback.ofUnit` (see `examples/site`).

### What each shape verifies

Using the evidence terms of `docs/CLAIMS.md` (`proved` by Lean's kernel, `checked` by bounded model
checking, `tested` by unit/oracle/live runs):

| Property | Evidence | Scope & premises |
| --- | --- | --- |
| HTML tokenization & foreign-content safety (`Html.lex_render`) | `proved` | Every shape rendering `Lanes.Html` (raw `<script>`/`<style>` escape closing tags and `<!--`, and `.raw` is omitted inside `<svg>`/`<math>`) |
| Typed route link round-trip (`Http.Route.match?_link`) | `proved` | A link printed by `route.link` matches *that* `Http.Route` (does not by itself prove `route` is mounted in a `Router`) |
| Body limits, fail-closed auth/role (`Auth.Verified`, including DB-backed `AuthScheme.resolve` / `AuthResolver`), CSRF, CORS, read-only `GET`, principal → command write auth (`Http.Router.decide_requires_auth`, `Http.Router.decide_enforces_authz_checkDb`, `Http.Router.decide_enforces_csrf`, `Http.Router.commands_allowed`) | `proved` | Every HTTP shape using `Http.Router` (`Endpoint.read` forbids DB writes by `Db.NoCmd`; `Access.required` is the default) |
| Per-route read confidentiality (`Http.Loopback.runProgram_read_congr`, `Http.Loopback.withLiveQuery_congr`) | `proved` | Full `Http.Response` equality on non-live read routes whenever per-route `QueryM` reads agree on visible rows (`examples/rookery` `Rookery.profile_confidential`; live routes expose plaintext `lanes-version`) |
| Signed & AEAD cookie integrity / expiry (`Auth.verify_eq_some`, `Auth.unbox?_box`) | `proved` | Session-cookie and store-backed web shapes (trusting HMAC-SHA-256 and ChaCha20-Poly1305 C bindings) |
| Database invariants, two-state monotonicity, and Day-1 → Day-2 migration bridges across `SERIALIZABLE` SQL runs & crashes (`App.Spec.invariant_sql`, `App.Spec.stepInvariant_sql`, `App.Spec.mtr_sql`, `App.Spec.invariant_sql_after_migration`, `Check.Service.ofApp_invariant`) | `proved` | Every store-backed server, worker-only process, and `App.withStore` CLI running `App.Spec` (`lanesReach --app` enforces write-set closure; trusts SQL text generation in `TRUSTED.md` and PostgreSQL `SERIALIZABLE`) |
| At-most-once outbox execution, lease-fenced `onAnswer`, & lease safety (`Db.Keys.once_replay`, `Db.Lease.oneLease`, `Db.Lease.finish_uncounted`) | `proved` | Outbox & webhook shapes (`examples/payments`) |
| Crash, retry, lost-`COMMIT`, and live-watch catch-up (`Check.Service.model`, `Check.Service.Live.model`) | `checked` | Model-checked on small bounded instances (liveness holds on those instances under stated fairness assumptions) |

## Where every change goes

| What you are adding | Where it goes |
| --- | --- |
| Typed `Config` or `Environment.Reader` | `MyApp/Config.lean` (or `MyApp/Schema.lean` / `Main.lean` in small apps) |
| Schema (`lanes_data schema`, `live table`), domain subtype, `Db.Migration` (`Db.Migration.ofSchema`) | `MyApp/Schema.lean` (or `MyApp/Domain.lean` in small apps) + `migrations/000N_*.sql` |
| Business transaction (`TxnM`) or read-only query (`QueryM`) | `MyApp/Domain.lean` or `MyApp/Domain/<Feature>.lean` |
| Outbox worker, cron loop, verdict classifier | `MyApp/Jobs.lean` or `MyApp/Jobs/<Worker>.lean` |
| External API client (e.g. Stripe) | `MyApp/Services/<Vendor>.lean` (its fake goes in `Tests/Fakes/<Vendor>.lean`) |
| Route, `AuthScheme`, `Cors`, HTML view, JSON endpoint, `SubRouter` | `MyApp/Web.lean` or `MyApp/Web/{Auth,Layout,Views,Pages,Api,Router}.lean` |
| Static CSS, JS, or small embedded assets | `assets/<file>` loaded via `Static.Asset` + `include_str` (with `[[input_dir]]` in `lakefile.toml`) |
| `App.Spec` (commands, workers, prune tasks) & `App.BoundWorker` | `MyApp/Domain.lean` (`App.Spec`), paired with `App.BoundWorker` IO adapters in `MyApp/Serve.lean` or `Main.lean` |
| Environment loading, DB driver choice, `main` | `Main.lean` |
| Theorem (`DbM.Preserves`, `App.Spec.invariant_sql`, `Migration.Keeps`, `RouterSound`) | `Proofs/<Feature>.lean` + one gate line in `Proofs/Axioms.lean` |
| Model check, `Find.Db` search, `Http.Loopback` test, live test | `Tests/Main.lean` or `Tests/{Model,Web,Live}.lean` |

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
   own `prefixSegs`, `AuthScheme`, and error formatting) and assemble them with
   `Router.mount` (using `Route.under` when typed `Route.link` values carry the prefix).
5. Split `Proofs/Domain.lean` into `Proofs/{Invariants,Domain,Web}.lean` mirroring the feature
   modules, all gated from `Proofs/Axioms.lean`.
6. Split `Tests/Main.lean` into `Tests/{Model,Web,Live}.lean` + `Tests/Fakes/` as needed.
