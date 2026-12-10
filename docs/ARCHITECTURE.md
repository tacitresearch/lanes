# Architecture

How Lanes is built: the model, the path of a request, and where each piece lives. What Lanes
claims and its limits are in `docs/CLAIMS.md`, the rules in `AGENTS.md`, and what is trusted in
`TRUSTED.md`.

## The model, and how a request goes through it

All logic is pure functions. Application state transitions are pure `SERIALIZABLE` `DbM`
transactions (`TxnM` / `QueryM`) over typed `lanes_data schema` tables (`TableMap`); protocol and
worker state machines are pure step functions (`Http.Conn.step`, `Db.Lease.next`)
explored by the model checker and proved in Lean. IO happens only in small shells, each of which performs what
a pure function decides.

A step or transaction decides and never acts. A `DbM` transaction produces typed `TableRef`
operations (compiled to `SqlOp`); a protocol step takes state and an input and produces the next
state and effects as data. Waiting is two steps joined by a message or a database row, so a step
sees no interference while it runs.

Durable application state lives in the database, and every write is one atomic `SERIALIZABLE`
transaction. Transactions that run concurrently take effect in some serial order, so invariants
proved per transaction hold across every concurrent history without running requests one at a
time.

- **Database state:** everything durable, shared across instances, or mentioned by an invariant
  lives in typed `lanes_data schema` tables updated via `TxnM`.
- **Per-connection state:** each socket's protocol state (`Http.Conn`) steps
  sequentially on its core's event loop and is lost on disconnect or restart.
- **Verification models:** `Check.Service.model` (`Lanes/Check/Service.lean`) models requests and
  jobs as `Db.Program` tasks over the store and external service models (`Lanes/Outside/`).
- **Extensions as plain data:** features beyond Core (jobs, idempotency keys, `Auth.Rows`,
  sign-in, live routes, and services) compose as schema fragments, `TxnM` functions with `wp`
  lemmas, optional mounted `SubRouter`s, and optional `Db.Worker` `Program`s.

An application is a stateless process that keeps nothing it cannot lose.

- Process memory is volatile: a restart wipes in-memory caches, connections, and live watches.
- What must outlive the process lives in services outside, each with a model in Lanes: PostgreSQL
  or SQLite through the typed store, S3 for objects, Redis, and payment/email services via outbox
  jobs.

A request to a web application takes this path on per-core loops, as in what `lanes new` writes
(`examples/counter`) and `examples/rookery`, on PostgreSQL:

1. One thread accepts, and gives each connection to the core that holds the fewest
   (`Http.Acceptor`). The connection's protocol state (`Http.Conn`) reads the request whole on
   that core's loop.
2. The operators' pages (readiness, liveness, metrics) are answered in front of the gate
   (`Http.Ops`). The gate admits every other request and arms its deadline, or answers `503`
   (`Gate.Pending.admit`).
3. The core's pure step (`Serving.step`, `Lanes/Web/Http/Router/Serving.lean`) takes the admitted
   request: enforces any top-level rate limit (`RateLimitPolicy.forCore`) before parsing request
   bodies (`Router.prepareRequest`), then handles a live subscription or stream, a sub-router
   rate-limit refusal, or the router's decision. The router parses the request into a typed value,
   enforces body size, CORS, authentication (`Auth.Verified`), role authorization
   (`AuthScheme.resolve` / `AuthResolver`), and CSRF rules (`Http.Router.decide`), and gives the
   route's program (`Http.RouteProgram`, a `Db.Program.Of`).
4. Each ask of the program (`Db.Program.Of.step`) is an effect of `Serving.step`, which the core's
   shell performs (`Lanes/Web/IO/Router/Serve.lean`): a query, live query or transaction runs on
   the core's `Db.Driver` under the request's id, at the `Moment` the core reads (wall clock and
   seed); `OffloadOp.liveToken` and `OffloadOp.randomBytes` run on the core; outside `.call`s and
   `OffloadOp.compute` run off the core (`Cores.Place.offloadCancellable`). `Http.Loopback`,
   `Check.Service.Routes`, and `Db.Worker` fold the same program via `Db.Program.Of.fold`.
5. The store draws fresh row ids lazily via `DbM.freshId` from sequence blocks (memoized per
   retry in `Lanes/Db/CallFlow.lean`).
6. The store runs the `DbM` computation on PostgreSQL at `SERIALIZABLE` (or `SERIALIZABLE READ ONLY`
   for `QueryM`), on a connection of the core's own slice of the pool (`Postgres.coreSlice`), each
   attempt a `Postgres.LiveStage` that sends `DbM.both` as 1-RTT pipelined batches.
   Read-only queries (`QueryM`) carry no write constructors by type.
7. The store's `Db.Outcome` (`.ok`, `.aborted`, `.failed`, or `.unknown`) resumes the program,
   and its answer goes to the gate (`Gate.Pending.receive`). A call that `.failed` or `.aborted`
   did nothing, and one whose outcome is `.unknown` may have committed: routes distinguish the
   two (`503` vs `504` by default). If the request's deadline passed first, the gate has answered
   `504` (`Gate.Pending.expire`), the call is cancelled, and the late answer is dropped.

The store tries a transaction again on a conflict, at the same `Moment` and memoized ids. The
transaction is all the request does, so trying it again repeats nothing.

The gate's ordered-set implementation (`Gate.Pending`) is proved equivalent to the bounded list
reference (`Lanes/Web/Http/GateSound.lean`), and `Router.decide` policy enforcement (auth, CSRF,
body limits, CORS, security headers) is proved in `Lanes/Web/Http/RouterSound.lean` and
`Lanes/Web/Http/CorsSound.lean`. `docs/CLAIMS.md` gives every claim and its premises. A core has
a gate, a slice of the pool and connections of its own, and nothing a request touches leaves its
thread but work sent off the core.

Every application is served by one function, `Http.serve` (`Lanes/Web/IO/Cores.lean`), given an
`Http.Site`: `Site.serve` (an `Http.Router` over a `Db.Store`) or `Site.respond` (a pure
handler). `Site.serveBackend` is the layer under `Site.serve`, over a per-core `Db.Backend`; the
server's own tests build backends by hand for it. `App.start` serves an `App.Spec`'s router and
starts its `App.BoundWorker`s and prune tasks, and `App.run` opens the store `main` chose and calls
it. `ServerConfig` holds the server options. `serve` says on standard error where it serves
(`Ops.startNotice`).

A transaction's effects leave after its commit: as jobs, and as what live routes tell their pages.

| Kind of thing | What it is | In Lanes |
| --- | --- | --- |
| Pure code | decides | an application's functions, `DbM` transactions, `Router` endpoints, and protocol steps |
| Rows | what a transaction writes | jobs, idempotency keys, domain tables (`lanes_data schema`) |
| In-memory owners | live state of one process | connections, live watches, streams |
| Adapters | the IO at the edge | the HTTP server, the PostgreSQL/SQLite/Redis/S3 clients, the reader of live announcements |

```
transaction ── writes, in its commit ──┬── a job ───────► jobs worker ──► outbound adapter
                                       │                  at least once, by the row's id
                                       │
                                       └── its changes ─► each instance's live watches
                                                          ──► "may have changed" ──► pages refetch
```

- A job is a row of an outbox, written by the request's transaction (`Lanes/Db/Jobs.lean`). A
  worker performs it under its run, the row's id and the number of its runs that succeeded, as
  the idempotency key (`Lanes/Web/IO/Jobs.lean`).
- A key a client sends to act once is a row too (`Keys.once`).
- So an effect is performed only for a transaction that committed, where the application's
  transactions keep every job of the table (`docs/CLAIMS.md`, "Jobs, the outbox and acting
  once", has the claim and its premise).
- Live watches are a pure machine (`Lanes/Db/Live.lean`): an instance's watches of queries,
  told "may have changed" after a commit that writes what one reads, and re-checked oldest first,
  so that a lost notification costs at most `Config.interval` re-checks.
- What a query reads and what a transaction writes are defined from their typed operations
  (`Lanes/Db/Footprint.lean`): a query reads keys and index ranges, and a commit whose changes
  meet none of them leaves its answer as it was. A store answers a live query (`Db.Program.Of.watch`)
  with its version (`Db.Version`, PostgreSQL's snapshot) and spans (`SqlOp.spans`), and announces
  each commit's changes to live tables (`Db.Announcements`): in memory in process, on
  PostgreSQL as a row of a table each instance reads (`Lanes/Services/Postgres/Live.lean`).
- `Site.serve` serves live routes beside regular endpoints (`Lanes/Web/IO/Live.lean`,
  `docs/LIVE.md`): a live query's response carries an encrypted and authenticated token of what it
  read, and stateless POST `/_lanes/live` subscriptions tell clients which routes to refetch.

Invariants are proved per transaction.

- What is claimed of an application's data is proved per `DbM` transaction (`DbM.wp_sound` / `db_wp`,
  `Lanes/Db/DbMSound.lean`) and lifted across all concurrent histories by `DbM.Store.invariant_sql`
  (`Lanes/Db/DbMStoreSound.lean`).
- An application writes only through its `App.Spec` (`Lanes/Db/AppSpec.lean`): its commands, its
  workers and its prune tasks, which `App.run` starts and nothing else. `App.Spec.invariant_sql`
  (`Lanes/Db/AppSpecSound.lean`) lifts one invariant over all of them at once.
- Every `DbM` step carries the proof that its SQL agrees with its `TableMap` semantics
  (`Lanes/Db/DbMCore.lean`, `Lanes/Db/TableRefSql.lean`), so that lifting asks nothing about SQL of
  the application.
- That PostgreSQL behaves like the model is a premise, checked against runs recorded from
  PostgreSQL (`oracles/postgres/`).

A store is behind an interface.

- An application declares its tables with `lanes_data schema` (marking live tables with
  `live table`) and writes pure `QueryM`/`TxnM`
  computations (`Lanes/Db/DbM.lean`) executed against a `Db.Store` (`Lanes/Db/Backend.lean`),
  the one interface the memory, PostgreSQL and SQLite databases each make with `Database.store`:
  a driver for each core's loop, and the same driver on the database's own thread
  (`Lanes/Runtime/IO/Runner.lean`) for every caller off the cores. Every call runs at the
  `Moment` its caller gives and ends in a `Db.Outcome` (`Lanes/Db/Retry.lean`).
- `Site.serve` serves an `Http.Router` directly on per-core event loops
  (`Lanes/Web/IO/Router/Serve.lean`); `Db.Worker.start` runs a jobs table's lease worker on a
  store's transactions (`Lanes/Web/IO/Jobs.lean`), off the cores.
- An application is generic in its store, and only its `main` names one.
- Its store contract is `DbM.Store.spec` (`Lanes/Db/DbMModel.lean`), proved in
  `Lanes/Db/DbMStoreSound.lean`.
- A migration takes the tables of an earlier version to the declared ones via a typed `MigrationOp`
  AST (`Db.Migration`, `Db.Migration.ofSchema`, `Lanes/Db/Migration.lean`), compiling from one
  source of truth to PostgreSQL SQL, SQLite SQL, and pure Lean `Db.Raw` transitions
  (`Migration.Keeps`).
- PostgreSQL implements it: `Postgres.Database` (`Lanes/Services/Postgres/IO/Database.lean`).
- The store in memory implements it: `Db.Memory.Database` (`Lanes/Db/IO/Memory.lean`), one
  reference that each call steps (`Lanes/Db/Memory.lean`). It takes and refuses a schema's
  tables as PostgreSQL's start compares them, its columns in order. Its rows end with the process.
- SQLite implements it: `Sqlite.Database` (`Lanes/Services/Sqlite/IO/Database.lean`), a file
  or `:memory:`, its calls on a core's loop, each attempt on an offload thread of the server
  (`Cores.Place.offloadCancellable`) and a free connection of a pool.
- `main` chooses: the store in memory with `--memory`, SQLite with a `sqlite:` URL, else a
  database when one is named, and none or two refused (`Db.Choice.of`).

Several instances share only the database.

- Whatever instances must agree on lives in the database, so an instance can be replaced, scaled
  or restarted at any moment.
- Each instance runs the migrations not yet run at its start, and refuses to start on tables
  other than the declared ones (`Postgres.Database.prepareSchema`). `docs/DEPLOY.md` says how to
  deploy.

## The map

Each item is an area of `docs/CLAIMS.md`, in its order: what the piece is, where it lives, and
the axiom gate that lists its theorems. The Lake libraries match the directory layers
(`Directory == Library == Layer`, `LanesCli/Layers.lean`): production `LanesLib`, `LanesRuntime`,
`LanesDb`, `LanesWeb`, and `Lanes`; verification & testing `LanesModel`, `LanesCheck`,
`LanesProofs`, and `LanesTesting`; and opt-in services `LanesServices` and `LanesSqlite`.

- **Specification model and semantics**: transition specs (`Spec`),
  refinement (`Refines`), weak-fairness liveness (`LeadsTo`), and `Rpc.Server`, the one
  model of an external service: the calls it receives and the answers and events it may give. A request or a job is a task
  (`Lanes/Db/Program.lean`). `Lanes/Model/`. Gate: `LanesTests/Axioms/Model.lean`.
- **The gate and the HTTP server**: the gate decodes each request into an input, arms its
  deadline, and answers with the store's response or `504`. Connections, streams,
  TLS and the operators' pages are around it. `Lanes/Web/Http/`, `Lanes/Web/IO/`.
  Gate: `LanesTests/Axioms/Web.lean`. The WebSocket protocol (`Lanes/Web/Http/WebSocket.lean`,
  `Lanes/Web/Http/WebSocketSession.lean`) is a library no server runs: WebSocket routes are not in
  v0.1.
- **Pages, sessions and sign-in**: typed routes, forms, HTML with a template macro, cookies,
  signed tokens, password hashes, sessions, and sign-in by OAuth 2.0 and OpenID Connect.
  `Lanes/Web/Http/{Route,Cookie}.lean`, `Lanes/Web/Html/`, `Lanes/Web/Auth/`,
  `Lanes/Web/IO/SignIn.lean`. Gate: `LanesTests/Axioms/Web.lean`.
- **Adapters and models of external services**: what a process does not contain reaches it
  through outputs and inputs. An adapter is a pure machine checked beside a model of the service
  (`Rpc.Server`) and an IO shell that only performs. `Lanes/Outside/`, `Lanes/Web/IO/Client.lean`,
  `Lanes/Web/Http/Wire.lean`. Gate: `LanesTests/Axioms/Outside.lean`.
- **The core and the services**: the lean production core is what `import Lanes` gives (`LanesLib`
  + `LanesRuntime` + `LanesDb` + `LanesWeb`, with zero `LanesModel`, `LanesCheck`, `LanesProofs`, or `LanesTesting`
  code). A service is a universal infrastructure driver, with its model and its oracle when it is
  checked. `Lanes/Services/`, `Lanes/Services/README.md`, `LanesCli/Layers.lean`.
- **The platform: the environment and signals**: a reader that names its variables reads the
  configuration once, and SIGTERM starts a stop that loses nothing taken.
  `Lanes/Lib/Environment.lean`, `Lanes/Data/Secret.lean`, `Lanes/Web/Http/Shutdown.lean`,
  `Lanes/Runtime/IO/Environment.lean`, `Lanes/Runtime/IO/Signal.lean`.
  Gate: `LanesTests/Axioms/Outside.lean`.
- **S3 and Signature Version 4**: an S3 client whose calls are pure and signed, with presigned
  links, upload forms under a policy, and multipart uploads; on AWS it signs with static keys or
  the server's role, whose credentials a pure machine keeps fresh. `Lanes/Services/S3/`,
  `Lanes/Web/Http/{SigV4,SigV4Sound}.lean`, `Lanes/Outside/ObjectStore.lean`. Gates:
  `LanesTests/Axioms/Services.lean`, `LanesTests/Axioms/Web.lean`.
- **SQLite**: SQLite 3.52.0, vendored and bound, and the typed store's SQL for it with what
  an attempt sends after each answer. A library of its own (`LanesSqlite`), linked only by a
  program that imports it. `Lanes/Services/Sqlite/`, `native/sqlite.c`, `native/sqlite/`. Gate:
  `LanesTests/Axioms/Services.lean`.
- **PostgreSQL**: the frontend/backend protocol 3.0 in Lean, a connection as
  a pure step, a pool, and the deadline of a connection's request, run by one driver
  (`Lanes/Services/Postgres/IO/Core.lean`) on HTTP core loops or on the runner a
  `Postgres.Database` owns, over the `Loop` transport (`Lanes/Services/Postgres/IO/Engine.lean`).
  `Lanes/Services/Postgres/`, `Lanes/Lib/Pool.lean`, `Lanes/Lib/Net/Deadline.lean`.
  Gates: `LanesTests/Axioms/Services.lean`, `LanesTests/Axioms/Lib.lean`.
- **The typed store**: durable state in PostgreSQL, SQLite, or memory through `lanes_data schema`
  and pure `DbM` transactions (`QueryM` / `TxnM`), run at `SERIALIZABLE` with retries, its calls
  counted by kind of request. Fresh row ids are drawn lazily and memoized per retry
  (`Lanes/Db/CallFlow.lean`), and read-only queries (`QueryM`) run `SERIALIZABLE READ ONLY`.
  `Lanes/Db/`, `Lanes/Db/CountsMetrics.lean`, `Lanes/Db/Counts.lean`, `Lanes/Services/Postgres/Sql.lean`,
  `Lanes/Services/Postgres/IO/Engine.lean`, `Lanes/Services/Postgres/IO/Core.lean`,
  `Lanes/Services/Postgres/IO/Database.lean`. Gates: `LanesTests/Axioms/Db.lean`,
  `LanesTests/Axioms/Services.lean`.
- **Jobs, the outbox and acting once**: work that must outlive the process is a row of a jobs
  table, performed by a worker under the row's id. The worker keeps nothing but the table's rows: a
  round claims the jobs due in one transaction, each leased in its row, and an attempt calls
  under its job's run and records its verdict under its lease, so workers of several instances
  share one table. Acting once is a key stored in the transaction.
  `Lanes/Db/{Jobs,Lease,Program,Once}.lean`; `Lanes/Web/IO/Jobs.lean` performs a worker's steps.
  Safety theorems live in `Lanes/Db/{JobsSound,LeaseTxnSound,LeaseRecordsSound,LeaseTasksSound,LeaseSound,OnceSound}.lean`; the lease invariants
  and fair liveness are model-checked in `LanesTests/Lease.lean`. Gate: `LanesTests/Axioms/Db.lean`.
- **The checker**: `Check.search` explores every interleaving of a small instance,
  `Lanes/Check/Lasso.lean` (`Check.live`) searches for fair liveness counterexamples, and
  `Lanes/Check/Dst.lean` (`Check.dstWithRole`, `Check.dstWithPolicy`,
  `Check.shrinkTrace`) runs seeded weighted/swarm deterministic simulation with trace shrinking for
  instances too large for exhaustive BFS. `Lanes/Check/Service.lean` (`Check.Service.model`) is a
  service for all three: tasks of transactions and outside calls (`Lanes/Db/Program.lean`), route
  handlers among them, take their steps in any order over one database and one outside service,
  with crashes and a store that fails. It refines the store's step relation
  (`Lanes/Check/ServiceStoreSound.lean`), and a proof about it is given task by task
  (`Lanes/Check/ServiceTasksSound.lean`). `Lanes/Check/ServiceLive.lean`
  (`Check.Service.Live.model`) is the service with its live routes: the store's announcements,
  each instance's live machine and subscribers that fetch again when told
  (`Lanes/Check/ServiceLiveSound.lean`). `Lanes/Check/`. Gate:
  `LanesTests/Axioms/Check.lean`.
- **The proof layer**: `Lanes.Proofs` re-exports soundness theorems, `DbM` store-level invariants,
  refinement, and liveness. Nothing executable imports it. `Lanes/Proofs.lean`, `Lanes/Proof/`.
  Gates: `LanesTests/Axioms/Model.lean`, `LanesTests/Axioms/Db.lean`.
- **Data and the standard library**: `Enum`, `Sample`, `lanes_data` and the queue, then encodings,
  addresses, URLs, time, metrics, rate limits and logs, all total and `Std`-only.
  `Lanes/Data/`, `Lanes/Lib/`, `oracles/`. Gate: `LanesTests/Axioms/Lib.lean`.
- **Bound C**: what Lean cannot express is bound from OpenSSL and the operating system: hashes,
  signatures, authenticated encryption, TLS, and non-blocking loops. `native/`, `Lanes/Lib/Crypto/`,
  `Lanes/Lib/Net/IO/Tls.lean`. Gate: `LanesTests/Axioms/Lib.lean`.
- **The test kit**: what an application's tests run against: a fake S3, a fake
  identity provider, a scripted browser, and the search for a counterexample to an invariant. No
  binary that serves links it. `Lanes/Testing/`, `Lanes/Services/S3/Testing.lean`.
  - The search tries a handler's transactions from small databases (`Lanes/Testing/FindDb.lean`)
    and a migration on small databases of the tables before it (`Lanes/Testing/FindMigration.lean`),
    each satisfying the invariant, reachable or not. An application declares its searches as a list
    of `Find.Search`. `lake test` runs them, and `lake exe check find` runs them alone
    (`Find.command`, `Lanes/Testing/Find.lean`).
- **Tooling**: the `lanes` command (`new`, `lint`, `check`, `stats`), CI, and the axiom gates.
  `LanesCli/`, `.github/`, `scripts/`, `LanesTests/Axioms.lean`.

The applications are in `examples/`, each its own Lake package that requires Lanes as a user
would (`docs/APP_LAYOUT.md` gives the canonical directory layout, and `examples/README.md` gives
the order to read them in).

- **Counter**: what `lanes new` writes, a count kept in PostgreSQL, or in memory with `--memory`.
  `examples/counter`. Gate: `examples/counter/Proofs/Axioms.lean`.
- **Site**: a store-less site (`App.Spec.unit`, `Db.Choice.none`) with AEAD encrypted session
  cookies, static assets, and `--export` static HTML export. `examples/site`. Gate:
  `examples/site/Proofs/Axioms.lean`.
- **Payments**: a shop that charges each order at most once at Stripe, from an outbox (with
  scheduled work, `--worker-only`, and sealed `App.withStore` `cli` modes), and is proved against
  the payment model. `examples/payments`. Gate: `examples/payments/Proofs/Axioms.lean`.
- **Chat**: a live-updating chat room with immediate read-your-writes `DbM` transactions, keyset
  pagination, and stateless `/_lanes/live` SSE updates. `examples/chat`. Gate:
  `examples/chat/Proofs/Axioms.lean`.
- **rookery**: a small social network for bots, kept in PostgreSQL, each request one pure
  transaction. `examples/rookery`. Gate: `examples/rookery/Proofs/Axioms.lean`.
- **Every application**: what holds, or does not, of all of them. `examples/README.md`.
