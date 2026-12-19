<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/images/logo-light.svg">
    <img alt="Lean on Lanes" src="docs/images/logo-light.svg" width="100%">
  </picture>
</p>

<p align="center"><strong>Web services built to be proved, in Lean 4.</strong></p>

Lean on Lanes is a web framework, typed database layer, and runtime for [Lean 4](https://lean-lang.org/)
with a functional core and an imperative shell — built for an era where coding agents write
software faster than people can review it, with performance comparable to Go.

Routes, database reads (`QueryM`), `SERIALIZABLE` transactions (`TxnM`), HTML views, and background
workers are pure values with zero IO. Because pure logic decides and a thin runtime shell performs
IO, the **same code you ship** runs through unit tests, property-based tests with fault injection,
an exhaustive model checker, and Lean 4 kernel proofs.

> [!NOTE]
> **Status (`v0.2.0` — early, experimental):** Expect rough edges, breaking API changes before
> `1.0`, and bugs (especially in the unproved runtime and adapter layers). Every verified claim,
> known limit, and unproved file is listed in `TRUST.md`. Lanes targets Linux and macOS (on
> Windows, run Lanes inside WSL2).

---

## Quick start

Requires [elan](https://github.com/leanprover/elan), git, and a C/C++17 compiler (`build-essential` or
`xcode-select --install`).

Install the standalone `lanes` CLI from the latest GitHub Release (into `~/.local/bin` by default;
see `scripts/install.sh`) and scaffold an application directly — no host project required:

```bash
curl -fsSL https://raw.githubusercontent.com/tacitresearch/lanes/main/scripts/install.sh | bash
lanes new my-app
cd my-app

# Run unit, property, live, and model-check suites
lake test

# Serve on --memory, rebuilt and restarted on save
lake exe lanes dev

# List each route (method, path, name, access, CSRF check)
lake exe lanes routes
```

The standalone `lanes` binary pins `lakefile.toml` to its own release tag (`v0.2.0`) by default so
`lake` downloads prebuilt libraries with no build from source (override with `--rev <tag>` or
`--lanes-path <dir>`). To add Lanes to an existing Lean project, add a `[[require]]` entry in
`lakefile.toml` with `git = "https://github.com/tacitresearch/lanes"` and `rev = "v0.2.0"`, then
run `lake update && lake exe lanes new my-app`. For a step-by-step walkthrough of adding a route,
test, and proof, see `docs/TUTORIAL.md`.

- **Imports:** `Lanes` (production, zero proof/checker code),
  `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` (opt-in drivers), `Lanes.Testing` (fakes &
  `Find.Db`), `Lanes.Proofs` (theorems, `db_wp`, `Lanes.Check`).
- **Verification loop** (`docs/COOKBOOK.md` and `Lanes.lean` ship inside `.lake/packages/lanes/`):

```bash
# Fast: Tests/ imports no proofs
lake test

# Build proofs, run static checks, and verify SPEC.md & write-set gates
lake build --wfail && lake exe lanes lint && lake exe lanesReach --app .

# Rewrite SPEC.md when routes, commands, or theorems change
lake exe lanesReach --app . --receipt --write
```

---

## What it looks like

**1. Pure transaction → millisecond counterexample → proof (`examples/counter`):**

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

Write `≤` instead of `<` and `Find.Db` catches it in milliseconds, shrinking to a minimal trace
before anyone attempts a proof:

```text
before:
  main = 2
step: (), at 0 ms, seed 0, ids [0, 1, 2]
after:
  main = 3
broken: every count is within the limit
```

Restore `<`, prove the local lemma `cmd_preserves` with `db_wp` (~15 lines in
`examples/counter/Proofs/Domain.lean`), and lift it to every sequence of SQL commits and crashes
in one theorem:

```lean
theorem within_always (config : Config) : (writes config).Always (Within config.limit) :=
  App.Writes.always CounterDb.stores_empty (first_keeps config.limit)
    (.of_commands rfl rfl (cmd_preserves config))
```

An invariant alone only says what never happens, so `Counter.increment_adds_one` also proves what
the command does when it commits: below the limit it stores `count + 1` and changes no other row.

**2. Fail-closed routes:** `Http.Endpoint.read` cannot write the database by type, `Http.Access`
has no default (every route explicitly chooses `.required`, `.optional`, or `.anon`), handlers
receive one typed record (`r.me`, `r.captures`, `r.params`, `r.env`), and the router handles auth,
CSRF, `405`, and store faults (`503`/`504`):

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

---

## How it works

Most web services are hard to verify because effects (shared memory, threads, crashes, remote
calls) blow up the semantics. Lanes constrains how an app is written so each effect reaches your
proofs in a simple form:

| Effect | What Lanes does instead |
| :--- | :--- |
| **Shared, mutable memory** | Handlers, reads, transactions, views, and workers are pure values with no IO |
| **Concurrent requests** | Every write is one `SERIALIZABLE` transaction, so one proof per transaction covers every interleaving |
| **Crashes and recovery** | Crash-only processes: durable state lives in the database, and every boot is cold |
| **Calls to outside services** | Effects commit as outbox rows in the same transaction, sent later by lease-fenced workers against explicit service models |

## The verification ladder

Every check runs on the **same pure production definitions**. Rungs 2 and 3 run them against a
model of the store and its faults, not against the IO runtime or a real database:

1. **Types & `Http.Loopback` tests (ms):** Compile-time internal links (`Http.Route.link`),
   read-only `GET`s, and socket-free HTTP, cookie, CSRF, and HTML tests via `Http.Loopback.session`,
   `Testing.page`, and `Testing.Browser` (building requests from typed routes with
   `Http.Route.request`, `Http.Route.formRequest`, `Testing.Browser.send`, and
   `Testing.Browser.submit`).
2. **Property search & DST (ms–s):** `Find.Db`, `Find.Migration`, and `Check.dstWithRole` fuzz
   databases, migrations, and seeded fault schedules (store errors, late `COMMIT`s, process
   restarts, PostgreSQL crashes) with trace shrinking.
3. **Model checking (s):** `Check.search`, `Check.live`, and `Check.Service.ofApp` explore
   concurrent request/worker interleavings and check fair lasso liveness (`LeadsTo`, outbox
   completion, live catch-up) directly from your `App.Writes` and `Http.Router`.
4. **Lean 4 kernel proofs (unbounded):** `Lanes.Proofs` (`db_wp`, `*Sound`) proves invariants,
   monotonicity, migration preservation, tenant isolation, at-most-once effects, and read
   confidentiality over all inputs and histories.

---

## Performance

Lanes runs one thread per core, each with its own event loop and slice of the PostgreSQL pool — no
thread hops and no shared reference counts on the request path.

On 32 server cores against Go's `net/http` and `pgx` making the same round trips to PostgreSQL 16
(requests/s at 256 and 1,024 connections; `bench/README.md`, 2026-12-14):

| Workload | Lanes (256) | Go (256) | Lanes (1,024) | Go (1,024) |
| :--- | ---: | ---: | ---: | ---: |
| HTTP through the router (empty txn) | 500,905 | 414,423 | 496,639 | 639,015 |
| `SERIALIZABLE READ ONLY` read of one row | 249,754 | 156,430 | 246,938 | 186,805 |
| Write of one row | 32,515 | 32,632 | 31,904 | 32,277 |

Without the router, Lanes' bare responder serves `1,202,323 req/s` at 256 connections. On writes
both hit PostgreSQL's commit rate. Peak RSS on the read is 74 MB for Lanes vs 37 MB for Go.
Performance and memory are measured, not proved (`bench/README.md`).

---

## What is proved — and what isn't

A property of a deployed app is only as strong as its weakest link (`TRUST.md`):

- **Proved once in Lanes:** Typed route matching (`Http.Router.decide_link`), fail-closed auth and
  CSRF guards (`Http.Router.decide_requires_auth`, `Http.Router.decide_enforces_csrf`), read-only
  `Http.Endpoint.read`, HTML tokenization (`Html.lex_render`), bounded overload admission
  (`Http.Gate.admit_bounded`), SQL-to-map equivalence (`DbM.runViaSql_eq_run`), transaction lifting
  (`App.Writes.invariant_sql`), lease-fenced outbox & idempotency keys, OAuth single-use state, and
  model-checker soundness (`Check.search_sound`).
- **Stated and proved per app:** Data invariants, commit witnesses, tenant isolation, read
  confidentiality, and `Migration.Keeps`. `lake exe lanesReach --app` enforces a closed write set
  (`App.Writes`), a gated commit theorem (`DbM.wpTotal`, `DbM.wpTotalFresh`, or `DbM.commits`) per
  write transaction, and a `Migration.Keeps` theorem per row-changing migration. Every gated
  statement, command, migration, and route is emitted into a reviewed `SPEC.md` receipt that fails
  the build when stale.
- **Tested or assumed, not proved:** The IO shell, TLS, database drivers, C bindings, and unproved
  pure modules like SQL text generation — locked to
  about 16,000 lines as `lake exe lanes stats` prints it (roughly 10,000 core runtime/C, 2,000 pure unproved Lean, and 4,000 optional service adapters)
  in `TRUST.md`. SQL semantics and protocol codecs are differentially tested against PostgreSQL
  16/17/18, SQLite, Redis, Moto/S3, Go, and Python (`oracles/README.md`), and nightly mutation runs
  (`scripts/mutants.py`) verify tests and proofs fail closed.

---

## Shapes & examples

Storage, HTTP interface, external services, and process mode are orthogonal; every application has
the same slots (`docs/APP_LAYOUT.md`). Every package in `examples/` is standalone
(`lake build --wfail && lake test`, or `LANES_REQUIRE=postgres ../../scripts/with-postgres lake test`):

| Shape | What you build & verify | Example |
| :--- | :--- | :--- |
| **Store-less, session-cookie, or static site** | Zero DB (`App.Writes.unit`), typed routes, `Lanes.Html`, AEAD session cookies, static assets, pages cached by a CDN (`RoutePolicy.cache`: `Cache-Control`, ETag, `304`), `--export` HTML parity | `examples/site` |
| **Minimal full-stack starter** | `lanes new` template: `live table`, `QueryM`/`TxnM`, `Find.Db` search, `Check.Service` model check, kernel invariant proof | `examples/counter` |
| **Multi-replica live SSR app** | Read-your-writes `TxnM`, bounded table, stateless `/_lanes/live` SSE + HTMX, multi-replica catch-up model check | `examples/chat` |
| **Transactional outbox, `--worker-only`, & CLI** | Lease-fenced workers, idempotency keys, sealed `App.withStore` CLI, proved at-most-once Stripe charging | `examples/payments` |
| **Full-stack social app + JSON API** | Mounted browser & bearer-API `Http.SubRouter`s, Argon2id, CSRF, migrations, per-account write isolation & read confidentiality | `examples/rookery` |
| **Process memory over an outside service** | A per-instance cache and circuit breaker (`Mem.cache`, `Mem.breaker`) around an S3 `GET`, proved post-states in `Loopback`, bounded memory on every instance of the model, a stateful fake of the bucket from its model (`Model.Rpc.Server.fake`) | `examples/mirror` |
| **OAuth/OIDC + S3 presigned uploads** | `OAuth.subRouter`, direct-to-S3 presigned POST/GET, in-route `HandlerM.call` S3 `HEAD`, `AuthScheme`, per-owner delete proof | `examples/shelf` |
| **Cloud & infra integrations** | Opt-in `Lanes.Services.{Postgres,Sqlite,S3,Redis,Oidc}` with proved S3 presigned/multipart, OAuth state, and wire codecs | `Lanes/Services/README.md` |

---

## Documentation

**API reference: <https://tacitresearch.github.io/lanes/Lanes.html>.** Every module of `import Lanes`,
`Lanes.Testing`, the services, and the proofs has a page with docstrings, rebuilt from `main`.
Before writing a helper, check `docs/COOKBOOK.md`, `Lanes.lean` (locally in `.lake/packages/lanes/`),
or the API docs search.

| Document | Contents |
| :--- | :--- |
| `docs/TUTORIAL.md` | End-to-end walkthrough: install `lanes`, scaffold, add a route & command, test, and prove |
| `docs/COOKBOOK.md` | Copyable idioms: tables, queries, routes, auth, outbox workers, `Loopback` tests, and proofs |
| `docs/APP_LAYOUT.md` | Application slots, import layering rules, and example layouts |
| `docs/SCHEMA.md` & `docs/ROUTES.md` | `lanes_data` schemas, migrations, and typed routes, query params, typed HTTP caching (`Cache-Control`, ETag, `304`) and opt-in public snapshots with per-endpoint reuse windows |
| `docs/FORMS.md` & `docs/LIVE.md` | `<Form>` + CSRF + HTMX, stateless `/_lanes/live` SSE, and WebSocket routes |
| `docs/ARCHITECTURE.md` & `docs/DEPLOY.md` | Per-core event loop architecture, package layers, and production deployment |
| `TRUST.md` & `oracles/README.md` | Complete claims ledger, unproved TCB line counts, assumptions, and differential oracles |
| `bench/README.md` | Benchmark setup, hardware, and full multi-core results |

## License

Apache 2.0. See `LICENSE`.
