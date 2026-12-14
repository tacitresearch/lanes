<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/images/logo-light.svg">
    <img alt="Lean on Lanes" src="docs/images/logo-light.svg" width="100%">
  </picture>
</p>

<p align="center"><strong>Verifiable web services and full-stack applications in Lean 4.</strong></p>

Lean on Lanes is a web framework, typed database layer, and runtime with a proved pure core for building JSON APIs,
microservices, transactional outbox workers, static or session-cookie sites, CLIs, and full-stack
live web apps in [Lean 4](https://lean-lang.org/) — built for an era where coding agents write
software faster than people can review it.

Routes, database reads (`QueryM`), `SERIALIZABLE` transactions (`TxnM`), HTML views, and background
workers are pure values with zero IO. Because pure logic decides and a thin runtime shell performs
IO, the **same pure logic you deploy** runs through in-memory HTTP tests, property search and
seeded simulation of a fault model (DST), exhaustive model checking, and Lean 4 kernel proofs. The
shell that performs its decisions (event loop, drivers, C) is tested, not proved
(`TRUST.md`).

> [!NOTE]
> **Status (`v0.1.0` — early, experimental):** Lanes is a young, experimental framework under active
> development — expect rough edges, breaking API changes before `1.0`, and bugs (especially in
> unproved runtime and adapter layers). Every verified claim, every design
> limit, and every unproved runtime or C file is listed in `TRUST.md`. Linux and macOS are
> primary platforms; Windows (`wepoll`) is experimental.

---

## Why types and unit tests aren't enough

Most production bugs live outside request/response types: an endpoint missing authentication, a
mutating `GET`, a read-then-write race, a cross-tenant read leak, a broken migration, or a retry
that charges a customer twice. When an agent writes both the handler and its mocked tests, green CI
only proves the agent agreed with itself.

| | Typical Web Framework | Lean on Lanes |
| :--- | :--- | :--- |
| **Verification** | Unit & integration tests over mocks | In-memory HTTP tests → property search & DST → model checking → Lean 4 kernel proofs |
| **Contracts** | Request & response types | By construction: fail-closed route auth, read-only `GET`, CSRF and body limits. Stated and proved per app: data invariants, isolation, read confidentiality |
| **Concurrency** | Manual locks, ad-hoc retries, raw SQL | Pure `QueryM`/`TxnM` run as `SERIALIZABLE` transactions (isolation assumed of the database, SQL text oracle-tested) + proved lease-fenced outbox & idempotency keys |
| **Trust boundary** | Entire app, ORM, middleware, and mocks | Thin IO runtime, C bindings, SQL text, and SQL engine (`TRUST.md`), mechanically isolated from pure logic |
| **Human review** | Every handler, query, migration, and test | The app's generated `SPEC.md` (the statements of your theorems and the invariants they name, each route's access, commands, and row-changing migrations), IO adapters, and `TRUST.md` |

---

## What is guaranteed, and by whom

A property of a deployed application rests on three things, and is as strong as the weakest
(`TRUST.md`, "How strong each status is"):

1. **What every application gets, with no proof of its own.** Proved once in Lanes, of its pure
   library: an `Http.Endpoint.read` cannot write the database, by its type; a route without an
   explicit `.anon` refuses a request that is not authenticated, and body limits, authentication
   and CSRF checks answer before any handler or transaction runs
   (`Http.Router.decide_requires_auth`, `Http.Router.decide_enforces_csrf`,
   `Http.Router.decide_enforces_maxBody`); a link printed from a typed route is matched by that
   route (`Http.Route.match?_link`); and every `QueryM`/`TxnM` term means on Lanes' model of SQL
   tables what it means on typed maps (`DbM.runViaSql_eq_run`).
2. **What you state and prove about your application.** Data invariants, per-account isolation,
   at-most-once effects, read confidentiality, migration safety. Lanes gives the tactic (`db_wp`)
   and the lifting theorems; the content is yours. The guarantee is the statement you wrote and
   nothing more: an application with no `Proofs/` has none of these. A command that aborts on
   every input keeps every invariant, so `lanesReach --app` fails a command until a gated
   theorem says when it commits; what it then stores is the theorem's to say. A migration is
   outside the proved write set, so the same gate fails one that changes or drops rows until a
   gated theorem states `Migration.Keeps` of it, for the invariant you chose.
3. **What both rest on, tested or assumed.** That the runtime performs what the pure logic
   decides (`TRUST.md`); that the SQL text Lanes sends means on PostgreSQL and SQLite what the
   model says, checked against the real engines on generated calls (`oracles/README.md`); that
   PostgreSQL's `SERIALIZABLE` makes concurrent transactions behave as some order of them; and
   that an outside service does no more than its model allows. No proof is about time or memory:
   those are measured (`bench/README.md`).

---

## Shapes & examples

Storage, HTTP interface, external services, and process mode are orthogonal; every application has
the same slots (`docs/APP_LAYOUT.md`).
Every package in `examples/` is standalone (`lake build --wfail && lake test`, or
`LANES_REQUIRE=postgres ../../scripts/with-postgres lake test`):

| Shape | What you build & verify | Example |
| :--- | :--- | :--- |
| **Store-less, session-cookie, or static site** | Zero database (`App.Writes.unit`), typed routes, `Lanes.Html`, AEAD session cookies, static assets, `--export` HTML parity | `examples/site` |
| **Minimal full-stack starter** | `lanes new` template: `live table`, `QueryM`/`TxnM`, `Find.Db` search, `Check.Service` model check, kernel invariant proof | `examples/counter` |
| **Multi-replica live SSR app** | Read-your-writes `TxnM`, a bounded table, stateless `/_lanes/live` SSE + HTMX, multi-replica catch-up model check | `examples/chat` |
| **Transactional outbox, `--worker-only`, & CLI** | Lease-fenced workers, idempotency keys, sealed `App.withStore` CLI, proved at-most-once Stripe charging | `examples/payments` |
| **Full-stack social app + JSON API** | Mounted browser & bearer-API `Http.SubRouter`s, Argon2id, CSRF, migrations, per-account write isolation & read confidentiality | `examples/rookery` |
| **OAuth/OIDC + S3 presigned uploads** | `OAuth.subRouter`, direct-to-S3 presigned POST/GET, in-route `HandlerM.call` S3 `HEAD`, `AuthScheme`, per-owner delete proof | `examples/shelf` |
| **Cloud & infra integrations** | Opt-in `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` with proved S3 presigned/multipart, OAuth state, and wire codecs | `Lanes/Services/README.md` |

### What application code looks like

**1. Fail-closed routes:** `Http.Endpoint.read` cannot write the database by type, `Http.Access`
requires explicit `.anon` to expose a public route, a handler takes one record (`r.me`,
`r.captures`, `r.params`, `r.env`), and a store fault is answered `503`/`504` by the endpoint
(`504` once an earlier step committed or made an outside call):

```lean
def api (origin : String) : Http.SubRouter AppDb AppError Cmd Account where
  name := "api"
  prefixSegs := ["api"]
  auth := bearerAuth origin
  defaultPolicy := some .api
  endpoints := [
    Http.Endpoint.read "get-profile" Routes.profile .required fun r => do
      match ← Http.HandlerM.query (loadProfile r.me.user r.captures) with
      | .ok p    => return Http.Response.ofJson p
      | .error _ => return Http.Response.jsonError "no such profile" 404,
    Http.Endpoint.write "create-post" Routes.createPost .required fun r => ... ]
```

**2. Pure transaction → millisecond counterexample → proof (`examples/counter`):**

```lean
def increment (limit : Limit) : TxnM CounterDb CounterError Count := do
  let c ← readCount
  if c.value < limit then
    let next := { c with value := c.value + 1 }
    CounterDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.atLimit c.value limit)
```

Write `≤` instead of `<` and `Find.Db` prints a shrunk counterexample in milliseconds — before any
proof attempt:

```text
before:
  main = 2
step: (), at 0 ms, seed 0, ids [0, 1, 2]
after:
  main = 3
broken: every count is within the limit
```

Fix it and prove that each command keeps the invariant with `db_wp` (`cmd_preserves`, about 15
lines in `examples/counter/Proofs/Domain.lean`). Lanes then lifts that lemma to every sequence of
committed transactions and database crashes of its SQL model; that concurrent transactions behave
as such a sequence is the database's `SERIALIZABLE`, which is assumed:

```lean
theorem within_always (config : Config) : (writes config).Always (Within config.limit) :=
  App.Writes.always CounterDb.stores_empty (first_keeps config.limit)
    (.of_commands rfl rfl (cmd_preserves config))
```

An invariant says what never happens, and a command that wrote nothing would keep this one. What
a command does is its own theorem: `Counter.increment_adds_one` proves that an increment below
the limit commits, answers and stores the count plus one, and changes no other row.

---

## The verification ladder

Every rung runs your **real production definitions**, the pure ones. Rungs 2 and 3 run them
against a model of the store and its faults, not against the IO runtime or a real database:

1. **Types & `Http.Loopback` tests (ms):** Compile-time internal links (`Http.Route.link`) and
   read-only `GET`s; socket-free HTTP, cookie, CSRF, and HTML tests via `Http.Loopback` and
   `Testing.Browser`, with requests made from the typed routes (`Http.Route.request`,
   `Http.Route.formRequest`, `Testing.Browser.send`, and `Testing.Browser.submit` for a page's form).
2. **Property search & DST (`Find.Db`, `Find.Migration`, `Check.dstWithRole` — ms to s):** Fuzzes DB
   states, migrations, and seeded fault schedules (store errors, late `COMMIT`s, process restarts,
   PostgreSQL crashes) with trace shrinking.
3. **Model checking (`Check.search`, `Check.live`, `Check.Service.ofApp` — s):** Explores concurrent
   request/worker interleavings and checks fair lasso liveness (`LeadsTo`, outbox completion, live
   catch-up) directly from your `App.Writes` and `Http.Router`.
4. **Lean 4 kernel proofs (`Lanes.Proofs` — unbounded):** Proves invariants, monotonicity, migration
   preservation, tenant isolation, at-most-once effects, and read confidentiality over all inputs
   and histories.

### Why proofs stay short

- **Proved once in Lanes (`TRUST.md`):**
  - *SQL model & lifting:* Typed table operations match a pure evaluator of the same operations
    on SQL tables (`DbM.runViaSql_eq_run`), and single-transaction proofs lift to every sequence
    of commits and crashes (`App.Writes.invariant_sql`) and across a migration proved to keep the
    invariant (`App.Writes.invariant_sql_after_migration`).
  - *Outbox, leases, & idempotency:* At-most-once execution per run, lease fencing, poison-job
    dead-lettering, and idempotency-key replay/mismatch safety.
  - *Web, auth, & protocols:* Router body-limit, auth, CSRF, CORS, and open-redirect guards; HTML
    tokenization (`Html.lex_render`); signed & AEAD tokens; bounded admission gates; S3 multipart
    safety; OAuth single-use state; wire codecs; and model-checker soundness.
- **Exposed to make app proofs mechanical:**
  - *`lanes_data` macro:* Generates typed table handles, `@[simp]` lenses, random samplers, and
    the `Db.Sql.Schema` (`<S>.schema`) that the startup catalog check and
    `Testing.migrationsDeclare` compare the migrations against. Migrations themselves are pinned
    with `Db.Migration.ofOps`; `Db.Migration.ofSchema` follows the schema as it is now, so it is
    for comparing against it, not for writing a migration.
  - *`db_wp` tactic:* Reduces `QueryM`/`TxnM` transactions into plain propositions over pure maps —
    no monad or SQL unfolding.
  - *`App.Writes` closed write alphabet:* One local lemma per command, worker, and pruner lifts in one
    line to SQL and `Check.Service.ofApp`.
  - *Router & service combinators:* `Http.Router.forall_routes` proves policy properties across
    mounted sub-routers; `Http.Loopback.read_confidential` proves a route's read confidentiality;
    `Lanes.Outside` models external APIs and object stores.

---

## How Lanes earns your trust

1. **Auditable TCB & anti-bypass gates:** `#print axioms` gates forbid `sorry` and custom axioms.
   `lake exe lanes lint` isolates pure logic from IO, keeps verification code out of production
   binaries, and locks every `unsafe`, `partial`, `@[extern]`, and C file to its line count in
   `TRUST.md` (about 15,000 lines as `lake exe lanes stats` prints it). That total is the
   files `TRUST.md` lists: IO, C, and the pure modules it names as tested and not proved, such
   as SQL text generation. Other pure code is proved or tested, and not every definition has a
   theorem. `lake exe lanesReach --app` checks that proved definitions run from `main`
   and that the application's code names no store, driver or server API outside `App.Writes`.
   Migrations run at start outside that write set: it requires a gated `Migration.Keeps`
   theorem about each one that changes or drops rows, and does not judge which invariant the
   theorem names. Each top-level write transaction (a definition returning `TxnM` or `DbM .write`,
   by that name or an `abbrev` or `def` of it) needs a gated theorem stating that it commits
   (`DbM.wpTotal`, `DbM.wpTotalFresh` or `DbM.commits`); under which condition, and with what result, is not judged.
   What those checks read is committed as the application's `SPEC.md`: theorem statements without
   proofs, commands, row-changing migrations, and each route with its method, path, who it serves
   (anonymous, a login optional or required, a role checked) and, for a method that changes data,
   whether its CSRF check is on. `lake exe lanesReach --app <dir> --receipt --write` writes it, and the gate
   fails when it differs from the build, so a change of what the application guarantees is in a
   reviewed diff.
2. **Differential protocol oracles (`oracles/README.md`):** Protocol codecs and service models are
   fuzzed and replayed against real PostgreSQL, SQLite, Redis, Moto/S3, Go, and Python
   implementations (`lake exe lanesOracle`).
3. **Mutation testing & claims ledger:** Nightly mutation runs (`scripts/mutants.py`) inject faults
   into the unproved runtime and parser code to verify tests fail closed, and `TRUST.md` links
   every claim to its theorem or test.

---

## Architecture & performance

```text
┌────────┐       ┌─────────────────────────────────┐       ┌──────────────┐
│        │ HTTP/ │          Lanes Process          │       │   Database   │
│ Client │ HTML/ │ ┌────────────┐   ┌────────────┐ │ TxnM /│  PostgreSQL  │
│Browser │◄─────►│ │ Tested IO  │◄─►│ Pure Core  │ │◄─────►│  / SQLite /  │
│ or API │ JSON/ │ │ loop · TLS │   │ (zero IO)  │ │QueryM │  Memory / ∅  │
│        │ SSE   │ │ gate · SSE │   │ Router·DbM │ │       │ SERIALIZABLE │
└────────┘       │ └────────────┘   └────────────┘ │       └──────┬───────┘
                 └─────────────────────────────────┘              │ outbox
                          ┌────────────────────────┐       ┌──────▼───────┐
                          │   External Services    │◄──────┤ Outbox Worker│
                          │  HTTP · S3 · Redis     │       │ leases·keys  │
                          └────────────────────────┘       └──────────────┘
```

- **Stateless & crash-only:** Replicas share only the database (`docs/DEPLOY.md`), validate the live
  SQL catalog on boot, and recover in-flight work from durable lease/outbox rows.
- **Lean production binaries:** `import Lanes` links zero checker or proof modules; service drivers
  are opt-in (`docs/ARCHITECTURE.md`).
- **v0.1 performance (`bench/README.md`):** On 32 server cores at 256 connections, a
  `SERIALIZABLE` read through the router and PostgreSQL 16 serves `272,292 req/s` against
  `141,420` for Go `net/http` + pgx making the same round trips; writes stop at PostgreSQL's
  commits for both, near `32,000`; and a handler with no database serves `1,305,637` against Go's
  `418,714`. Measured, not proved: no theorem is about time or memory.

---

## Quick start

Requires [elan](https://github.com/leanprover/elan), git and a C compiler (`build-essential` or
`xcode-select --install`). Make the application from a checkout of Lanes: what `lanes new` writes
requires Lanes by git, at that checkout's release tag, else its commit (`docs/RELEASING.md`).

```bash
git clone https://github.com/tacitresearch/lanes && cd lanes
lake exe lanes new my-app --dir ../my-app    # App, Proofs, Tests, migrations, Dockerfile, .env.example
cd ../my-app
lake test                                    # fetches Lanes at that rev, builds, runs the checks
cp .env.example .env                         # optional: settings read at start, the process's win
lake exe lanes dev                           # serves on --memory, rebuilt and restarted at each save
lake exe lanes routes                        # each route: method, path, name, access, CSRF check
```

An existing Lake project requires Lanes in its `lakefile.toml` instead (`lake update` then downloads
the prebuilt artifacts of a tagged release):

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.1.0"
```

- **Imports:** `Lanes` (production), `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` (drivers),
  `Lanes.Testing` (fakes & `Find.Db`), `Lanes.Proofs` (theorems, `db_wp`, `Lanes.Check`).
- **Agent loop** (`AGENTS.md` ships inside `.lake/packages/lanes/`):

```bash
lake test                                            # Loopback, Find.Db, Check.search, live suites
.lake/packages/lanes/scripts/lean-goals --daemon Proofs/Domain.lean 42  # millisecond LSP proof goals
lake build --wfail && lake exe lanes lint && lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write        # rewrite SPEC.md after a guarantee changed
lake exe my-app --env-example > .env.example         # after the variables read changed
```

---

## Documentation

**API reference: <https://tacitresearch.github.io/lanes/Lanes.html>.** Before writing a helper,
read `docs/COOKBOOK.md` and `Lanes.lean` locally (inside `.lake/packages/lanes/`) or search the
API docs. Every module of `import Lanes`, `Lanes.Testing`, the services and the proofs has a page
with each declaration's docstring, rebuilt from `main`. The `Lanes` page indexes the areas, and
each module it lists opens with an overview: what it gives, when to use it, what it replaces. The
search box finds a declaration by name. `docs/api/README.md` builds the same pages locally.

| Document | Contents |
| :--- | :--- |
| `docs/COOKBOOK.md` | Task-oriented idioms: tables, queries, transactions, routes, forms, `<Live>`, `Loopback` tests, and `db_wp` proofs |
| `docs/APP_LAYOUT.md` | An application's files: its slots, what each may import, and the examples' layouts |
| `docs/ROUTES.md` | Typed routes: paths that read like their URLs, captures by name, query parameters |
| `docs/FORMS.md` | The `Form` component, its CSRF field, and htmx |
| `docs/ARCHITECTURE.md` | 7-step per-core request lifecycle, post-commit dataflow, and package map |
| `TRUST.md` | One ledger: how strong each status is, the line-counted unproved code and assumptions, and every claim and limit |
| `docs/SCHEMA.md` & `docs/LIVE.md` | `lanes_data` schemas, migrations, stateless live SSE routes, and WebSocket routes |
| `docs/DEPLOY.md` & `AGENTS.md` | Deployment across shapes (static, store-less, SQLite, PostgreSQL, workers) and agent rules |

## License

Apache 2.0. See `LICENSE`.
