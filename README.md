<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/images/logo-light.svg">
    <img alt="Lean on Lanes" src="docs/images/logo-light.svg" width="100%">
  </picture>
</p>

<p align="center"><strong>Verifiable web services and full-stack applications in Lean 4.</strong></p>

Lean on Lanes is a web framework, typed database layer, and verified runtime for building JSON
APIs, backend microservices, transactional outbox workers, static or cookie-session sites, CLIs, and
full-stack live web applications in [Lean 4](https://lean-lang.org/). It is built for an era where
coding agents write software faster than people can review it.

In Lanes, routes, database reads (`QueryM`), `SERIALIZABLE` transactions (`TxnM`), HTML views, and
background workers are pure values with zero IO inside application logic. Because the core decides
and only a thin runtime shell performs IO, the **exact code you deploy** runs through deterministic
in-memory HTTP tests, property-based counterexample search and deterministic simulation (DST),
exhaustive model checking, and Lean 4 kernel proofs.

> [!NOTE]
> **Status (`v0.1.0`):** Open work is tracked in GitHub issues; every verified claim and accepted
> design limit is listed in `docs/CLAIMS.md`, and every unproved runtime/C file is tracked in
> `TRUSTED.md`.
> **Platform support:** Linux and macOS are primary platforms (full pure, PostgreSQL, SQLite, TLS,
> and Redis suites). **Windows (`wepoll`) is experimental** (pure suite + live HTTP/SSE smoke test
> in CI). WebSocket routes are scheduled for `v0.2`; the RFC 6455 WebSocket codec ships as a proved
> library.

---

## Why types and unit tests aren't enough for agent-written services

Standard web frameworks type-check request and JSON shapes, while the bugs that hurt in production
live outside the type system: a route someone forgot to mark authenticated, a `GET` handler that
mutates state, a read-then-write race under concurrency, a cross-user data leak, a schema migration
that breaks an invariant, or a webhook/outbox retry that charges a customer twice. When an AI agent
writes both the handler and its mocked unit tests, green CI only proves the agent agreed with
itself.

Lanes moves those properties into **compile-time types, exhaustive state exploration, and
kernel-checked specifications** — shrinking human review from every handler, SQL query, and test
down to your stated specification and the trusted computing base:

| | Typical Web Framework | Lean on Lanes |
| :--- | :--- | :--- |
| **Verification loop** | Unit & integration tests over mocked IO | `Http.Loopback` tests → `Find.Db` counterexample search & DST → `Check.search` model checking → Lean 4 kernel (`#print axioms`) |
| **Contract surface** | Request/response types | Types + compile-time route `Http.Access` & read-only `GET` + explicit `App.Spec` invariants & confidentiality theorems |
| **Concurrency & retries** | Manual locks, ad-hoc retries, raw SQL strings | Pure `QueryM`/`TxnM` compiled to `SERIALIZABLE` SQL (`DbM.runViaSql_eq_run`) + proved lease-fenced outbox & idempotency keys |
| **Trust boundary** | Entire app, ORM, middleware, and test mocks | Thin per-core IO runtime, C bindings, and SQL engine (`TRUSTED.md`), mechanically isolated from pure logic (`pure-no-io`) |
| **Human review surface** | Every handler, query, migration, and test | Stated invariants, route `Http.Access` policies, `App.Spec` write alphabet, and `TRUSTED.md` (not proof scripts or handler bodies) |

---

## One model across every web-service shape

Lanes does not force every service into one mold. Durable state, HTTP interface, external services,
and process mode are orthogonal choices served through the same `Http.Router`, `Db.Program.Of` task
algebra, and `App.run` / `App.withStore` entry points (`docs/APP_LAYOUT.md`):

| Shape | What you use | What you can check & prove | Example |
| :--- | :--- | :--- | :--- |
| **Store-less site, session-cookie app, or static generator** | `App.Spec.unit` (`Db.Choice.none`, zero DB), `Http.Router`, `Lanes.Html`, `Auth.box` AEAD cookies, `Http.Endpoint.static` | Route guards, CSRF, redirect safety, cookie AEAD round-trip/expiry, HTML escaping (`Html.lex_render`), `--export` parity | `examples/site` |
| **JSON API or microservice** | `Http.SubRouter` (`defaultPolicy := some .api`), `AuthScheme` (`Auth.Verified`, pure or DB-backed `AuthResolver`), `QueryM`/`TxnM` | Fail-closed auth/roles (`401`/`403`) before DB access, body limits, `SERIALIZABLE` data invariants, read confidentiality | `examples/rookery`, `examples/payments` |
| **Transactional outbox & webhook backend** | `Db.Jobs`, `Db.Lease`, `Db.Keys.once`, `App.BoundWorker`, external models (`Lanes.Outside`) | At-most-once external side effects across crashes, retries, and lost `COMMIT`s; key payload-mismatch rejection | `examples/payments` |
| **Background `--worker-only` or sealed admin CLI** | `App.run` with `Http.Router.empty`, or `App.withStore` (`App.StoreHandle`) | Same `App.Spec.invariant_sql` guarantee across worker rounds, pruners, and CLI commands (`/healthz`, `/readyz`, `/metrics` built in) | `examples/payments` |
| **Full-stack SSR web app with live updates** | `lanes_data schema` (`live table`), `Lanes.Html`, `RouteProgram.withLiveQuery`, stateless `/_lanes/live` SSE + HTMX | End-to-end DB invariants, Day-1 → Day-2 `Migration.Keeps`, per-account write isolation, multi-replica live watch catch-up | `examples/counter`, `examples/chat`, `examples/rookery` |
| **Cloud & infra integrations** | Opt-in `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` (`Lanes/Services/README.md`) | Presigned S3 POST policy bounds, S3 multipart failure safety, OAuth single-use state, RESP & wire protocol round-trips | `LanesTests/Shelf` |

### Two small pieces of what you write

**1. Fail-closed HTTP routes (with or without a database):** `Endpoint.read` cannot issue database
writes by type (`Db.NoCmd`), and `Http.Access` defaults to `.required` so forgetting auth on a new
endpoint fails closed with `401` instead of leaking data:

```lean
def api (origin : String) : Http.SubRouter AppDb AppError Cmd Account where
  prefixSegs := ["api"]
  auth := bearerAuth origin
  defaultPolicy := some .api
  endpoints := [
    -- Read-only by type (ReadProgram): receives authenticated `me : AuthenticatedAs Account`
    Http.Endpoint.read "get-profile" Routes.profile .required fun handle () _ me =>
      Http.RouteProgram.withQuery (loadProfile me.user handle) (fun
        | .ok p    => pure (Http.Response.json (toJson p))
        | .error _ => pure (Http.Response.json (jsonObj [("error", "not_found")]) 404)),
    -- Mutating command: enforces auth, body_max, and CSRF before touching the store
    Http.Endpoint.write "create-post" Routes.createPost .required fun () () ctx me => ... ]
```

**2. Pure `SERIALIZABLE` transaction → instant counterexample → 3-line kernel proof:** write domain
transitions in plain Lean over typed `lanes_data schema` tables (`examples/counter`):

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

If an agent writes `≤` instead of `<`, `Find.Db` finds and prints a minimal counterexample in
milliseconds — before anyone wastes time attempting a proof:

```text
before:  counts { name: "main", value: 2 }
step:    increment, at 0 ms, ids []
after:   * counts { name: "main", value: 3 }
broken:  every count is within the limit
```

Once fixed, one local preservation proof per command lifts automatically to **every concurrent
`SERIALIZABLE` SQL execution and database crash**:

```lean
theorem within_sql_always (config : Config) :
    (DbM.Store.sqlSpec (spec config).alphabet (Db.Raw.empty CounterDb.schema)).Invariant
      (fun w => ∃ db : CounterDb, Tables.Rep db w.db ∧ Within config db) :=
  App.Spec.invariant_sql CounterDb.rep_empty first_keeps
    (.of_commands rfl rfl (cmd_preserves config))
```

---

## The verification ladder — and what makes proving practical

Agents and engineers can climb as far up the verification ladder as each component warrants, running
every rung against the **same production definitions**:

1. **Compile-time types & pure `Http.Loopback` tests (milliseconds):** Forbids IO in `DbM`/routes,
   checks internal route links (`Http.Route.link`), blocks `GET` DB writes at compile time, and
   drives full HTTP/cookie/CSRF/HTML/JSON flows in memory via `Http.Loopback` and
   `Testing.Browser` with zero sockets.
2. **Counterexample search, fuzzing, & DST (`Find.Db`, `Find.Migration`, `Check.dstWithRole` — sub-second to seconds):**
   Generates database states, schema migrations, request inputs, and seeded swarm fault schedules
   (store failures, lost `COMMIT`s that land late, process restarts, PostgreSQL crashes clearing
   `unlogged` tables) with trace shrinking (`Check.shrinkTrace`).
3. **Exhaustive model checking & fair liveness (`Check.search`, `Check.live`, `Check.Service.ofApp` — seconds):**
   Builds the state machine directly from your deployed `App.Spec` and `Http.Router`
   (`Check.Service.Scenario`), exploring request/worker/pruner interleavings and checking weak-fair
   lasso liveness (`LeadsTo`, outbox completion, live-watch catch-up).
4. **Lean 4 kernel proofs (`Lanes.Proofs` — unbounded):** Proves invariants, two-state monotonicity,
   migration transport, per-tenant isolation, at-most-once effects, and read confidentiality across
   *all* inputs, database sizes, and concurrent histories.

### Why application proofs stay short

Proving properties of a web service from scratch is normally intractable because of SQL semantics,
concurrent interleavings, retries, and protocol framing. Lanes splits the work in two:

- **What Lanes already proved once in the framework (zero app proof work):**
  - *SQL equivalence & concurrent store lifting:* Every typed `TableRef` read/write carries a
    kernel proof matching a pure SQL evaluator (`DbM.runViaSql_eq_run`); local command invariants
    and two-state relations lift across arbitrary `SERIALIZABLE` SQL histories, crashes, and Day-2
    migrations (`App.Spec.invariant_sql`, `App.Spec.stepInvariant_sql`, `App.Spec.mtr_sql`,
    `App.Spec.invariant_sql_after_migration`, `Db.Migration.runSchema_ofSchema`).
  - *Outbox, leases, & idempotency:* At-most-once execution per run, lease fencing, poison-job
    dead-lettering, and idempotency-key replay/mismatch guarantees (`Db.Lease.calls_claimed`,
    `Db.Lease.claimedOnly_oncePerRun`, `Db.Lease.oneLease`, `Jobs.Queue.claim_deadLetters_poison`,
    `Db.Keys.once_replay`, `Db.Keys.once_mismatch`).
  - *Web, auth, & protocol safety:* Router body-limit, authentication, DB-backed `AuthResolver`,
    CSRF, CORS, and open-redirect guards (`Http.Router.decide_enforces_maxBody`,
    `Http.Router.decide_requires_auth`, `Http.Router.decide_enforces_authz_checkDb`,
    `Http.Router.decide_enforces_csrf`,
    `Http.TrailingSlashPolicy.redirectTarget?_not_protocolRelative`), HTML tokenization & URL scheme
    sanitization (`Html.lex_render`, `Html.safeUrl_scheme`), signed & AEAD tokens
    (`Auth.verify_eq_some`, `Auth.unbox?_box`), HTTP/SSE/WebSocket/PostgreSQL/Redis wire framing
    (`Http.Sse.Event.sanitize_valid`), bounded gate admission (`Http.Gate.admit_bounded`), S3
    multipart failure safety (`S3.Multipart.Flow.failed_makes_nothing`), OAuth single-use state
    (`Auth.Rows.OAuthStates.claim_once`), live-route bounded recheck
    (`Db.Live.recheck_notifies_within_interval`), and checker soundness (`Check.search_sound`,
    `Check.live_sound`, `Check.Service.refines_storeAt`).
- **What Lanes exposes to make your app's proofs local and mechanical:**
  - *`lanes_data` macro lenses & instances:* Generates typed `TableRef` handles, `@[simp]`
    projection/update equations, `Tables.Rep`, `Db.Migration.ofSchema`, `Enum`, `Sample`, and
    `LawfulBEq`.
  - *`db_wp` weakest-precondition tactic & `@[db_wp_simps]`:* Mechanically reduces any `QueryM` /
    `TxnM` program (both `wp_*` and `wpResult_*`) into plain pure propositions over `TableMap`
    (`TableMap.get_upsert`, `TableMap.contains_upsert`, `TableRef.get_set`) — agents never unfold
    monad plumbing or SQL.
  - *Closed-alphabet 1-line lifting (`App.Spec.Preserves`, `Check.Service.ofApp_invariant`):* Prove
    one local lemma per command, worker, and pruner on a single typed `S` snapshot; Lanes lifts it
    to both `DbM.Store.sqlSpec` and `Check.Service.ofApp`.
  - *Whole-router & read-confidentiality combinators:* `Http.Router.forall_routes`,
    `Http.Router.decide_of_findEndpoint`, and `Http.Router.commands_allowed` prove security policies
    across mounted `Http.SubRouter`s without brittle case splits;
    `Http.Loopback.runProgram_read_congr`, `TableRef.get_congr`, and `TableRef.scanWhere_congr`
    prove per-route read non-interference (such as `Rookery.profile_confidential`).
  - *Composable external service models (`Lanes.Outside`, `Model.Rpc.Server`):* Reusable models for
    idempotent APIs (`Idempotent.Slotted`), payment/resource lifecycles (`Effects.service`), and
    object stores (`ObjectStore`) for end-to-end theorems like `Shop.charged_at_most_once`.

---

## How Lanes earns your trust

When agents write both application code and proofs, *how do you know a "verified" service actually
proves what it claims and runs what it proved?* Lanes enforces three structural pillars in CI:

1. **Small, auditable TCB & anti-bypass gates:**
   - Lean 4's kernel checks every theorem, and `#guard_msgs in #print axioms` gates in
     `LanesTests/Axioms/` and each app's `Proofs/Axioms.lean` restrict proofs to Lean's three
     standard axioms (`no-sorry` rejects `sorry`, `admit`, and `sorryAx`).
   - `lake exe lanes lint` enforces one-way package layering (`layering`, zero verification/test
     code in production binaries), forbids IO in pure modules (`pure-no-io`), forbids unlisted
     channels or `.dedicated` threads (`concurrency-surface`), forbids catch-all error masking in IO
     seams (`seams`), and checks that every `unsafe`, `partial`, `@[extern]`, and `.c`/`.h` file
     matches its exact line count in `TRUSTED.md` (`trusted-listed`, `trusted-size`).
   - `lake exe lanesReach --app` inspects compiled Lean constants from `main` to verify that every
     definition a theorem proves is actually reached at runtime (`proved-runs`), every reached
     `App.Spec` is covered by at least one gated theorem (`unproved-spec`), and no production code
     bypasses `App.Spec` to call low-level store/serving handles directly.
   - The trusted computing base — per-core event loops, IO shells, SQL text builders, and C bindings
     for epoll/kqueue/TLS/crypto — totals about 14,000 lines as `lake exe lanes stats` prints it,
     itemized with assumptions and test coverage in `TRUSTED.md`.
2. **Grounded against real external authorities (`oracles/`):**
   - Rather than trusting internal models of external protocols on faith, `oracles/README.md` maps
     every protocol codec and service model to differential fuzzing and recorded trace replay
     (`lake exe lanesOracle`, `oracles/{postgres,redis,moto}/run.sh`) against real PostgreSQL,
     SQLite, Redis, Moto/S3, Go, and Python implementations.
3. **Continuous meaningfulness & mutation testing:**
   - Nightly mutation campaigns (`scripts/mutants.py`) inject targeted faults into trusted runtime
     loops, protocol parsers, and security guards to verify that tests and claims fail closed,
     while `docs/CLAIMS.md` pairs every single claim (`proved`, `checked`, `tested`, `trusted`,
     `limit`) with its exact theorem or test.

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

- **Stateless native binary, crash-only recovery:** Multiple instances share only the database
  (`docs/DEPLOY.md`), verify the live SQL catalog against the declared `lanes_data schema` on boot
  (`Postgres.Database.prepareSchema`), and recover in-flight work from durable outbox/lease rows.
- **Pay only for what you import:** Production layers (`LanesLib` → `LanesRuntime` → `LanesDb` →
  `LanesWeb` → `Lanes`) link zero proof or checker code, and service drivers (`Postgres`, `Sqlite`,
  `S3`, `Redis`, `Oidc`) are opt-in (`docs/ARCHITECTURE.md`).
- **Measured v0.1 efficiency (`bench/README.md`):** On the v0.1 per-core `Loop` stack (pure-Lean
  `Postgres.Wire` with pipelined `BEGIN` + prepared statements, `DbM`, and `Http.Router` via
  `Site.serve` against PostgreSQL 16 and Go 1.24 + `pgxpool` at `SERIALIZABLE`; full methodology and
  tables in `bench/README.md`), Lanes cuts server context switches per request by **4–5×** (`0.1–0.3`
  vs `1.3` switches/req on reads, `0.4–0.7` vs `2.0` on writes at 64 connections), reduces
  PostgreSQL CPU on reads by **10%** (`146.7` vs `163.3 µs/req` via `SERIALIZABLE READ ONLY`),
  outperforms Go + `pgxpool` under single-row `SERIALIZABLE` contention (`485` vs `418 req/s`, `238`
  vs `324 ms` p99, `7.5` vs `37.4` ctx switches/req), and retains **70–76%** throughput with
  live-route snapshot/announcement tracking enabled.

---

## Quick start & coding-agent workflow

Prerequisites: [elan](https://github.com/leanprover/elan) (Lean 4 + Lake) and a C compiler
(`build-essential` on Linux, `xcode-select --install` on macOS). OpenSSL ships with Lean's
toolchain.

Add Lanes to a new package's `lakefile.toml` (matching `lean-toolchain`):

```toml
[[require]]
name = "lanes"
git = "https://github.com/tacitresearch/lanes"
rev = "v0.1.0"
```

Fetch Lanes (tagged releases download prebuilt Lake artifact archives automatically) and scaffold a
ready-to-verify starter project (`App`, `Proofs`, `Tests`, migrations, and `Dockerfile`):

```bash
lake update
lake exe lanes new my-app --dir ../my-app
```

### What to import

- `import Lanes` — production umbrella (`Http.Router`, `Http.Loopback`, `Lanes.Html`, `DbM`,
  `App.Spec`, `App.run`, auth, codecs, crypto; zero verification or test code).
- `import Lanes.Services.Postgres` (or `Sqlite`, `S3`, `Redis`, `Oidc`) — opt-in service drivers.
- `import Lanes.Testing` — test fakes, `Testing.Browser`, and `Find.Db` / `Find.Migration`.
- `import Lanes.Proofs` — framework `*Sound` theorems, `db_wp`, `Lanes.Model`, and `Lanes.Check`.

### Built-in workflow for coding agents

`lake update` places `AGENTS.md`, `docs/APP_LAYOUT.md`, and `examples/` inside
`.lake/packages/lanes/`, giving coding agents the full rules and self-check loop out of the box:

```bash
lake test                                    # Loopback tests, Find.Db search, Check.search, live tests
scripts/lean-goals --daemon Proofs/Domain.lean 42   # millisecond LSP proof goals without rebuilding
lake build --wfail                           # compile app + kernel-check Proofs/Axioms.lean
lake exe lanes lint                          # sorry, axioms, layering, seams, trusted-size checks
lake exe lanesReach --app .                  # verify proved code runs from main & writes stay sealed
```

---

## Examples

Each directory in `examples/` is a standalone Lake package with tests and gated proofs
(`examples/README.md`):

| Example | Shape & what it demonstrates |
| :--- | :--- |
| `examples/site` | **Store-less site & static generator** (`App.Spec.unit`, `Db.Choice.none`): typed routes, `Lanes.Html`, static CSS (`405` + ETag), `Auth.box` encrypted session-cookie preferences, and `--export` static HTML |
| `examples/counter` | **Minimal full-stack starter** (generated by `lanes new`): `live table`, `QueryM`/`TxnM`, `Find.Db` counterexample search, `Check.Service` model check, `db_wp` & `App.Spec.invariant_sql` proof |
| `examples/chat` | **Multi-replica live room**: read-your-writes `TxnM`, keyset pagination, stateless `/_lanes/live` SSE + `Check.Service.Live.model` catch-up check |
| `examples/payments` | **Transactional outbox, `--worker-only`, & sealed CLI**: Stripe charging at most once (`Shop.charged_at_most_once`, `Shop.shopInv_ofApp`, `Shop.paid_monotonic_sql`), lease-fenced `onAnswer`, `Keys.once`, scheduled jobs, `App.BoundWorker`, and `App.withStore` |
| `examples/rookery` | **Flagship social app + JSON bot API**: mounted browser & API `Http.SubRouter`s, Argon2id, CSRF, rate limits, `Db.Migration.ofSchema`, per-account write isolation (`Rookery.others_kept`), and read confidentiality (`Rookery.profile_confidential`) on PostgreSQL |

Run any example with `lake build --wfail && lake test` (or `../../scripts/with-postgres lake test`
inside the example directory to include live PostgreSQL suites).

---

## What to read next

| Document | What it covers |
| :--- | :--- |
| `docs/APP_LAYOUT.md` | Directory layout, the four shape axes, what each shape verifies, and scaling from two files to multi-module apps |
| `docs/ARCHITECTURE.md` | Pure core vs. per-core IO runtime, request lifecycle, outbox/live dataflow, and package map |
| `docs/CLAIMS.md` | Every claim (`proved`, `checked`, `tested`, `trusted`) with its theorem or test, plus accepted limits |
| `TRUSTED.md` | Every unproved IO, C, and macro file with exact line counts, assumptions, and audit notes |
| `docs/SCHEMA.md` & `docs/LIVE.md` | `lanes_data` tables/indexes/migrations (`Db.Migration.ofSchema`) and stateless live-updating routes |
| `docs/DEPLOY.md` & `docs/RELEASING.md` | Multi-instance stateless deployment, environment config, health/metrics endpoints, and release process |
| `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md` | Engineering principles, anti-pattern gates, contributor workflow, and security reporting |

## License

Apache 2.0. See `LICENSE`.
