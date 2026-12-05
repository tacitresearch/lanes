# Application layout

Every Lanes application follows one directory layout, designed so humans and coding agents know
immediately where every piece of code belongs, Lean's incremental compiler stays fast, and Lake
guarantees that proofs and tests are never linked into the production binary.

The layout defines **optional slots**, not mandatory folders: a pure backend worker omits `Web/` and
`assets/`; a JSON API omits HTML views and `assets/`; a small app starts in two files (`Domain.lean`
and `Web.lean`, as `lake exe lanes new` generates) and splits slots out only as modules grow.

## Top-level trust boundaries

Split every application into three top-level Lake libraries beside `Main.lean`, `migrations/`, and
(for full-stack web apps) `assets/` (using `Test/` rather than `Tests/` so the application's test
library never collides with Lanes' own `Tests` package namespace in Lake):

```text
my-app/
├── MyApp/                  # Production library only (linked into the binary)
│   ├── Config.lean         # (optional) typed Config structs and Environment.Reader
│   ├── Schema.lean         # lanes_data tables, domain subtypes, Db.Migration defs
│   ├── Domain.lean         # (or Domain/*.lean) pure Query/Txn logic — zero IO, zero HTML
│   ├── Jobs.lean           # (or Jobs/*.lean, optional) outbox workers, cron, Sequencer
│   ├── Services/           # (optional) external API/vendor clients (e.g. Stripe.lean)
│   ├── Web.lean            # (or Web/*.lean, optional) pure Http.Router, Auth, HTML/JSON
│   │   ├── Auth.lean       #   AuthScheme, session/token helpers, Route definitions
│   │   ├── Layout.lean     #   base HTML shell, nav, static assets (include_str)
│   │   ├── Components/     #   reusable Lanes.Html fragments (optional)
│   │   ├── Pages/          #   HTML page handlers / endpoints (optional)
│   │   ├── Api/            #   JSON API endpoints (optional)
│   │   └── Router.lean     #   root Http.Router assembling mounted sub-endpoints
│   └── Serve.lean          # (optional) thin store-generic IO wiring (serve, workers)
├── Main.lean               # CLI entrypoint: env/flags → DB driver → Serve
├── migrations/             # Plain SQL migrations run once in filename order
├── assets/                 # (optional) static CSS/JS/images embedded via include_str
├── Proofs/                 # Separate Lake library (imports MyApp + Lanes.Semantics)
│   ├── Invariants.lean     # (optional) shared state and authorization predicates
│   ├── Domain.lean         # (or Proofs/*.lean mirroring MyApp/Domain/)
│   ├── Web.lean            # (optional) router policy, auth, and CSRF proofs
│   └── Axioms.lean         # Single #guard_msgs #print axioms gate for headline theorems
├── Test/                   # Separate test library/exe (imports MyApp + Lanes.Testing)
│   ├── Fakes/              # (optional) test fakes for MyApp/Services/
│   ├── Model.lean          # (optional) Db.checkModel and Find counterexample searches
│   ├── Web.lean            # (optional) pure Http.RouterLoopback tests
│   ├── Live.lean           # (optional) live HTTP / PostgreSQL / restart tests
│   └── Main.lean           # `lake test` entrypoint (`check`)
├── lakefile.toml
├── AGENTS.md
└── TRUSTED.md
```

## Three common shapes

Because every slot inside `MyApp/` is optional, the same convention covers backend services, APIs,
and full-stack web apps without empty folders or web-framework boilerplate:

- **Backend worker / cron service** — keep `MyApp/Schema.lean`, `MyApp/Domain.lean` (or `Domain/`),
  `MyApp/Jobs.lean`, `MyApp/Services/`, `MyApp/Serve.lean`, `Main.lean`, and `migrations/`. Omit
  `MyApp/Web/` and `assets/`.
- **JSON API microservice** — keep `MyApp/Schema.lean`, `MyApp/Domain/`, `MyApp/Services/`,
  `MyApp/Web/{Auth,Api,Router}.lean`, `MyApp/Serve.lean`, `Main.lean`, and `migrations/`. Omit
  HTML views and `assets/` (see `examples/payments`).
- **Full-stack web application** — keep `MyApp/Schema.lean`, `MyApp/Domain/`, `MyApp/Web/`
  (HTML views, live routes, API routes), `MyApp/Serve.lean`, `Main.lean`, `migrations/`, and
  `assets/` (see `examples/rookery` and `examples/chat`).

## Where every change goes

| What you are adding | Where it goes |
| --- | --- |
| Typed `Config` or `Environment.Reader` | `MyApp/Config.lean` (or `MyApp/Schema.lean` / `Main.lean` in small apps) |
| Table (`lanes_data`), domain subtype, `Db.Migration` | `MyApp/Schema.lean` (or `MyApp/Domain.lean` in small apps) + `migrations/000N_*.sql` |
| Business transaction (`Txn`) or read-only query (`Query`) | `MyApp/Domain.lean` or `MyApp/Domain/<Feature>.lean` |
| Outbox worker, cron loop, verdict classifier, `Sequencer` | `MyApp/Jobs.lean` or `MyApp/Jobs/<Worker>.lean` |
| External API client (e.g. Stripe) | `MyApp/Services/<Vendor>.lean` (its fake goes in `Test/Fakes/<Vendor>.lean`) |
| Route, `AuthScheme`, `Cors`, HTML view, JSON endpoint | `MyApp/Web.lean` or `MyApp/Web/{Auth,Layout,Views,Pages,Api,Router}.lean` |
| Static CSS, JS, or small embedded assets | `assets/<file>` loaded via `Static.Asset` + `include_str` (with `[[input_dir]]` in `lakefile.toml`) |
| `EdgeRoute`, `Http.serve`, worker startup wiring | `MyApp/Serve.lean` (store-generic: `[Http.WebStore S]`, no DB driver import) |
| Environment loading, DB driver choice, `main` | `Main.lean` |
| Theorem (`Preserves`, `Migration.Keeps`, router policy) | `Proofs/<Feature>.lean` + one gate line in `Proofs/Axioms.lean` |
| Model check, `Find` search, loopback test, live test | `Test/Main.lean` or `Test/{Model,Web,Live}.lean` |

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
                                 Proofs              Test
```

- **Production code (`MyApp/`, `Main.lean`) never imports `Proofs.*`, `Test.*`, `Lanes.Semantics`,
  or `Lanes.Testing`.** Because `MyApp`, `Proofs`, and `Test` are separate `[[lean_lib]]` targets
  in `lakefile.toml`, the production binary links no proofs and no test fakes.
- **Pure domain code (`MyApp/Schema.lean`, `MyApp/Domain.lean`, `MyApp/Domain/*`) never imports
  `MyApp.Web`, `MyApp.Serve`, IO code, or a database driver (`Lanes.Services.Postgres`,
  `Lanes.Services.Sqlite`).** Keep worker wiring and vendor HTTP clients in `MyApp/Jobs.lean` and
  `MyApp/Services/`.
- **Store-generic wiring (`MyApp/Serve.lean`) is polymorphic in `[Http.WebStore S]`** and never
  imports a concrete database driver. Only `Main.lean` and `Test/` import `Lanes.Services.Postgres`
  or `Lanes.Services.Sqlite`, so every server and worker runs identically on the in-memory store
  and on PostgreSQL.
- **Theorems live only in `Proofs/`**, never mixed into executable modules under `MyApp/`. Keeping
  proofs separate means a broken proof never blocks `lake test` from running model checks, and
  iterating on one feature's proofs only recompiles that proof file.
- **Test fakes and integration tests live only in `Test/`**, never under `MyApp/`.

## Scaling from small to large without refactoring

Start with the minimal layout generated by `lake exe lanes new my-app` (see `examples/counter`):

- `MyApp/Domain.lean` (schema + queries + handler + migrations in one file)
- `MyApp/Web.lean` (routes + views + router + `start`)
- `Proofs/Domain.lean` and `Proofs/Axioms.lean`
- `Test/Main.lean` and `Main.lean`

When a file grows past ~150–200 lines, split it inside its own layer without changing any top-level
boundary:

1. Extract `MyApp/Schema.lean` (and `MyApp/Config.lean` if config grows) when tables and domain
   types grow.
2. Split `MyApp/Domain.lean` into feature modules (`MyApp/Domain/{Auth,Posts,...}.lean`), each
   exposing its own `Db.Program Qᵢ Aᵢ`, and compose them in `MyApp/Domain.lean` with
   `Db.Program.combine` (backed by `Handler.sum` and `Queries.sum`). In `Proofs/`, prove each
   feature's invariant independently and combine them with `Db.Preserves.sum` and
   `Db.Preserves.and`.
3. Extract background workers, outbox consumers, and service bridges into `MyApp/Jobs.lean` (or
   `MyApp/Jobs/*.lean`) so `MyApp/Domain.lean` stays focused on core state transitions and queries
   (see `examples/payments/Shop/Jobs.lean`).
4. Split `MyApp/Web.lean` into `MyApp/Web/{Auth,Layout,Views,Router}.lean` (or `Pages/` and `Api/`)
   plus `MyApp/Serve.lean`. Lift feature endpoints into a combined store with `Endpoint.mapLeft` /
   `Endpoint.mapRight` (or `Endpoint.map`) and mount prefixed sub-routers with `Router.mount` (or
   `Route.pre` when typed `Route.link` values must carry the prefix).
5. Split `Proofs/Domain.lean` into `Proofs/{Invariants,Domain,Web}.lean` mirroring the feature
   modules, all gated from `Proofs/Axioms.lean`.
6. Split `Test/Main.lean` into `Test/{Model,Web,Live}.lean` + `Test/Fakes/` as needed.
