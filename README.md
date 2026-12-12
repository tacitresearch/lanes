<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/images/logo-light.svg">
    <img alt="Lean on Lanes" src="docs/images/logo-light.svg" width="100%">
  </picture>
</p>

<p align="center"><strong>Verifiable web services and full-stack applications in Lean 4.</strong></p>

Lean on Lanes is a web framework, typed database layer, and verified runtime for building JSON APIs,
microservices, transactional outbox workers, static or session-cookie sites, CLIs, and full-stack
live web apps in [Lean 4](https://lean-lang.org/) — built for an era where coding agents write
software faster than people can review it.

Routes, database reads (`QueryM`), `SERIALIZABLE` transactions (`TxnM`), HTML views, and background
workers are pure values with zero IO. Because pure logic decides and a thin runtime shell performs
IO, the **exact code you deploy** runs through in-memory HTTP tests, property search and
deterministic simulation (DST), exhaustive model checking, and Lean 4 kernel proofs.

> [!NOTE]
> **Status (`v0.1.0` — early, experimental):** Lanes is a young, experimental framework under active
> development — expect rough edges, breaking API changes before `1.0`, and bugs (especially in
> unproved runtime and adapter layers). Every verified claim and design limit is listed in
> `docs/CLAIMS.md`, and every unproved runtime or C file is tracked in `TRUSTED.md`. Linux and macOS
> are primary platforms; Windows (`wepoll`) is experimental. WebSocket routes are scheduled for
> `v0.2` (the proved RFC 6455 codec ships today).

---

## Why types and unit tests aren't enough

Most production bugs live outside request/response types: an endpoint missing authentication, a
mutating `GET`, a read-then-write race, a cross-tenant read leak, a broken migration, or a retry
that charges a customer twice. When an agent writes both the handler and its mocked tests, green CI
only proves the agent agreed with itself.

| | Typical Web Framework | Lean on Lanes |
| :--- | :--- | :--- |
| **Verification** | Unit & integration tests over mocks | In-memory HTTP tests → property search & DST → model checking → Lean 4 kernel proofs |
| **Contracts** | Request & response types | Types + fail-closed route auth & read-only `GET` + data invariants & read confidentiality |
| **Concurrency** | Manual locks, ad-hoc retries, raw SQL | Pure `QueryM`/`TxnM` compiled to `SERIALIZABLE` SQL + proved lease-fenced outbox & idempotency keys |
| **Trust boundary** | Entire app, ORM, middleware, and mocks | Thin IO runtime, C bindings, and SQL engine (`TRUSTED.md`), mechanically isolated from pure logic |
| **Human review** | Every handler, query, migration, and test | Stated invariants, route access policies, closed write set (`App.Spec`), and `TRUSTED.md` |

---

## Shapes & examples

Storage, HTTP interface, external services, and process mode are orthogonal (`docs/APP_LAYOUT.md`).
Every package in `examples/` is standalone (`lake build --wfail && lake test`, or
`../../scripts/with-postgres lake test`):

| Shape | What you build & verify | Example |
| :--- | :--- | :--- |
| **Store-less, session-cookie, or static site** | Zero database (`App.Spec.unit`), typed routes, `Lanes.Html`, AEAD session cookies, static assets, `--export` HTML parity | `examples/site` |
| **Minimal full-stack starter** | `lanes new` template: `live table`, `QueryM`/`TxnM`, `Find.Db` search, `Check.Service` model check, kernel invariant proof | `examples/counter` |
| **Multi-replica live SSR app** | Read-your-writes `TxnM`, keyset pagination, stateless `/_lanes/live` SSE + HTMX, multi-replica catch-up model check | `examples/chat` |
| **Transactional outbox, `--worker-only`, & CLI** | Lease-fenced workers, idempotency keys, scheduled jobs, sealed `App.withStore` CLI, proved at-most-once Stripe charging | `examples/payments` |
| **Full-stack social app + JSON API** | Mounted browser & bearer-API `Http.SubRouter`s, Argon2id, CSRF, migrations, per-account write isolation & read confidentiality | `examples/rookery` |
| **OAuth/OIDC + S3 presigned uploads** | `OAuth.subRouter`, direct-to-S3 presigned POST/GET, in-route `RouteM.runCall` S3 `HEAD`, `AuthScheme`, per-owner delete proof | `examples/shelf` |
| **Cloud & infra integrations** | Opt-in `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` with proved S3 presigned/multipart, OAuth state, and wire codecs | `Lanes/Services/README.md` |

### What application code looks like

**1. Fail-closed routes:** `Http.Endpoint.read` cannot write the database by type, and `Http.Access`
requires explicit `.anon` to expose a public route:

```lean
def api (origin : String) : Http.SubRouter AppDb AppError Cmd Account where
  prefixSegs := ["api"]
  auth := bearerAuth origin
  defaultPolicy := some .api
  endpoints := [
    Http.Endpoint.read "get-profile" Routes.profile .required fun handle () _ me =>
      Http.RouteM.withQuery (loadProfile me.user handle) (fun
        | .ok p    => pure (Http.Response.json (toJson p))
        | .error _ => pure (Http.Response.json (jsonObj [("error", "not_found")]) 404)),
    Http.Endpoint.write "create-post" Routes.createPost .required fun () () ctx me => ... ]
```

**2. Pure transaction → millisecond counterexample → 4-line proof (`examples/counter`):**

```lean
def incrementTxn (config : Config) : TxnM CounterDb CounterError Count := do
  let c ← readCount
  if c.value < config.limit then
    let next : Count := { name := "main", value := c.value + 1 }
    CounterDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.outOfBounds c.value config.limit)
```

Write `≤` instead of `<` and `Find.Db` prints a shrunk counterexample in milliseconds — before any
proof attempt:

```text
before:  counts { name: "main", value: 2 }
step:    increment, at 0 ms, ids []
after:   * counts { name: "main", value: 3 }
broken:  every count is within the limit
```

Fix it, prove local preservation per command with `db_wp`, and Lanes lifts it across all concurrent
`SERIALIZABLE` SQL executions and crashes:

```lean
theorem within_sql_always (config : Config) :
    (DbM.Semantics.sqlSpec (spec config).alphabet (Db.Sql.State.empty CounterDb.schema)).Invariant
      (fun w => ∃ db : CounterDb, DbState.Stores w.db db ∧ Within config db) :=
  App.Spec.invariant_sql CounterDb.stores_empty first_keeps
    (.of_commands rfl rfl (cmd_preserves config))
```

---

## The verification ladder

Every rung runs against your **real production definitions**:

1. **Types & `Http.Loopback` tests (ms):** Compile-time internal links (`Http.Route.link`) and
   read-only `GET`s; socket-free HTTP, cookie, CSRF, and HTML tests via `Http.Loopback` and
   `Testing.Browser`.
2. **Property search & DST (`Find.Db`, `Find.Migration`, `Check.dstWithRole` — ms to s):** Fuzzes DB
   states, migrations, and seeded fault schedules (store errors, late `COMMIT`s, process restarts,
   PostgreSQL crashes) with trace shrinking.
3. **Model checking (`Check.search`, `Check.live`, `Check.Service.ofApp` — s):** Explores concurrent
   request/worker interleavings and checks fair lasso liveness (`LeadsTo`, outbox completion, live
   catch-up) directly from your `App.Spec` and `Http.Router`.
4. **Lean 4 kernel proofs (`Lanes.Proofs` — unbounded):** Proves invariants, monotonicity, migration
   preservation, tenant isolation, at-most-once effects, and read confidentiality over all inputs
   and histories.

### Why proofs stay short

- **Proved once in Lanes (`docs/CLAIMS.md`):**
  - *SQL & concurrency lifting:* Typed table operations match a pure SQL evaluator
    (`DbM.runViaSql_eq_run`), lifting single-transaction proofs across `SERIALIZABLE` histories,
    crashes, and migrations (`App.Spec.invariant_sql`).
  - *Outbox, leases, & idempotency:* At-most-once execution per run, lease fencing, poison-job
    dead-lettering, and idempotency-key replay/mismatch safety.
  - *Web, auth, & protocols:* Router body-limit, auth, CSRF, CORS, and open-redirect guards; HTML
    tokenization (`Html.lex_render`); signed & AEAD tokens; bounded admission gates; S3 multipart
    safety; OAuth single-use state; wire codecs; and model-checker soundness.
- **Exposed to make app proofs mechanical:**
  - *`lanes_data` macro:* Generates typed table handles, `@[simp]` lenses, `Db.Migration.ofSchema`,
    and random samplers.
  - *`db_wp` tactic:* Reduces `QueryM`/`TxnM` transactions into plain propositions over pure maps —
    no monad or SQL unfolding.
  - *`App.Spec` closed write alphabet:* One local lemma per command, worker, and pruner lifts in one
    line to SQL and `Check.Service.ofApp`.
  - *Router & service combinators:* `Http.Router.forall_routes` proves policy properties across
    mounted sub-routers; `Http.Loopback.runProgram_read_congr` proves read confidentiality;
    `Lanes.Outside` models external APIs and object stores.

---

## How Lanes earns your trust

1. **Auditable TCB & anti-bypass gates:** `#print axioms` gates forbid `sorry` and custom axioms.
   `lake exe lanes lint` isolates pure logic from IO, keeps verification code out of production
   binaries, and locks every `unsafe`, `partial`, `@[extern]`, and C file to its line count in
   `TRUSTED.md` (about 14,000 lines as `lake exe lanes stats` prints it). `lake exe lanesReach --app`
   verifies that proved definitions actually run from `main` and nothing bypasses `App.Spec`.
2. **Differential protocol oracles (`oracles/README.md`):** Protocol codecs and service models are
   fuzzed and replayed against real PostgreSQL, SQLite, Redis, Moto/S3, Go, and Python
   implementations (`lake exe lanesOracle`).
3. **Mutation testing & claims ledger:** Nightly mutation runs (`scripts/mutants.py`) inject faults
   into trusted runtime and parser code to verify tests fail closed, and `docs/CLAIMS.md` links
   every claim to its theorem or test.

---

## Architecture & performance

```text
┌────────┐       ┌─────────────────────────────────┐       ┌──────────────┐
│        │ HTTP/ │          Lanes Process          │       │   Database   │
│ Client │ HTML/ │ ┌────────────┐   ┌────────────┐ │ TxnM /│  PostgreSQL  │
│Browser │◄─────►│ │ Trusted IO │◄─►│ Pure Core  │ │◄─────►│  / SQLite /  │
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
- **v0.1 performance (`bench/README.md`):** Against Go 1.24 + `pgxpool` on PostgreSQL 16 at
  `SERIALIZABLE`, Lanes's per-core `Loop` cuts server context switches/req by **4–5×**, cuts
  PostgreSQL read CPU by **10%**, and beats Go + `pgxpool` under single-row `SERIALIZABLE`
  contention (`485` vs `418 req/s`, `238` vs `324 ms` p99).

---

## Quick start

Requires [elan](https://github.com/leanprover/elan) and a C compiler (`build-essential` or
`xcode-select --install`). Add Lanes to `lakefile.toml` (matching `lean-toolchain`):

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.1.0"
```

```bash
lake update                                 # downloads prebuilt artifacts on tagged releases
lake exe lanes new my-app --dir ../my-app   # scaffolds App, Proofs, Tests, migrations, Dockerfile
```

- **Imports:** `Lanes` (production), `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` (drivers),
  `Lanes.Testing` (fakes & `Find.Db`), `Lanes.Proofs` (theorems, `db_wp`, `Lanes.Check`).
- **Agent loop** (`AGENTS.md` ships inside `.lake/packages/lanes/`):

```bash
lake test                                            # Loopback, Find.Db, Check.search, live suites
scripts/lean-goals --daemon Proofs/Domain.lean 42    # millisecond LSP proof goals
lake build --wfail && lake exe lanes lint && lake exe lanesReach --app .
```

---

## Documentation

| Document | Contents |
| :--- | :--- |
| `docs/APP_LAYOUT.md` | Application directory layout, optional shape slots, and import DAG |
| `docs/ARCHITECTURE.md` | 7-step per-core request lifecycle, post-commit dataflow, and package map |
| `docs/CLAIMS.md` & `TRUSTED.md` | Verified claims ledger, design limits, and line-counted TCB |
| `docs/SCHEMA.md` & `docs/LIVE.md` | `lanes_data` schemas, migrations, and stateless live SSE routes |
| `docs/DEPLOY.md` & `AGENTS.md` | Deployment across shapes (static, store-less, SQLite, PostgreSQL, workers) and agent rules |

## License

Apache 2.0. See `LICENSE`.
