# Architecture

How Lanes is built: the model, the path of a request, and where each piece lives. What Lanes
claims and its limits are in `docs/CLAIMS.md`, the rules in `AGENTS.md`, and what is trusted in
`TRUSTED.md`.

## The model, and how a request goes through it

All logic is pure functions. Application state transitions are pure `SERIALIZABLE` transactions
(`Db.Txn` / `Db.Query`) over typed tables; protocol and worker state machines are pure step
functions (`SysState.step`) explored by the model checker and proved in Lean. IO happens only in
small shells, each of which performs what a pure function decides.

A step or transaction decides and never acts. A transaction takes a context and a request and
produces typed database operations; a protocol step takes state and an input and produces the next
state and effects as data. Waiting is two steps joined by a message or a database row, so a step
sees no interference while it runs.

State has one owner, and a step is atomic for its owner. A connection takes its steps in turn on
its core's loop. The store takes many transactions at once and retries one that conflicts, with
the same result as if each had waited its turn. An invariant that mentions the state of two
owners can be broken between their steps, so what an invariant mentions has one owner.

- The database owns what is durable, shared between instances, or bound by an invariant. Its
  step is a transaction. `SERIALIZABLE` makes transactions that run at once equivalent to some
  order of them one at a time, so the database is one owner with a large step, without running
  one step at a time.
- A connection owns one socket's protocol state. Its step is an I/O event.
- A pure transition process (`Lanes/Model/`) models workers, protocols, and external services for
  model checking and proofs.

An application is a stateless process that keeps nothing it cannot lose.

- Process memory is volatile: a restart wipes in-memory caches, connections, and live watches.
- What must outlive the process lives in services outside, each with a model in Lanes: PostgreSQL
  or SQLite through the typed store, S3 for objects, Redis, and payment/email services via outbox
  jobs.

A request to a web application takes this path on loops, as in what `lanes new` writes
(`examples/counter`) and `examples/rookery`, with its per-route `EdgeRoute`s and its live stream,
on PostgreSQL. Where the store's driver does not serve it on a loop, its calls run on the loops'
offload threads, as the last paragraph here says:

1. The server reads it (`Http.Conn`), on the loop of the core its connection was given to
   (`Http.Cores.serveDispatch`). One thread accepts, and gives each connection to the core that
   holds the fewest (`Http.Acceptor`).
2. The router parses the request into a typed value, enforces body size, CORS, authentication, and
   CSRF rules (`Http.Router.decide`), and keeps raw credentials out of the store (routes needing
   off-loop IO, such as password hashing or OAuth exchanges, run as per-route `Http.EdgeRoute`s
   before a transaction; lower-level servers may also strip headers via `Cores.Dispatch.prepare`).
3. The gate admits it, or answers `503` (`Gate.Pending.admit`).
4. The core starts the store's call for it, under the request's id, recording its response
   renderer in the core's pending table.
5. The store makes the call's context: the time, a seed, and as many fresh ids as the handler
   declares, taken from a block of a sequence (`Handler.Ctx`, `Ids.Supply`).
6. The store runs the application's handler on PostgreSQL at `SERIALIZABLE`, on a connection
   of that core (`Postgres.Typed.Driver.backend`, each attempt a `Postgres.Stage`). The handler is
   a pure function from the context and the request to one transaction (`Handler`, `Txn`). A
   request that only reads is a query (`Query`), whose type has no write, and the store runs the
   requests its `queries` names read only.
7. The core renders the store's `Db.Result` through the route's handler and hands the response to
   the gate (`Gate.Pending.receive`). A call that failed did nothing, and one whose result is
   unknown may have committed: the router distinguishes the two (`503` vs `504` by default). If
   the request's deadline passed first, the gate has answered `504` (`Gate.Pending.expire`), and
   it drops the store's answer.

The store tries a transaction again on a conflict, at the same context. The transaction is all
the request does, so trying it again repeats nothing.

The gate's ordered-set implementation (`Gate.Pending`) is proved equivalent to the bounded list
reference (`Lanes/Web/Http/GateSound.lean`), and `Router.decide` policy enforcement (auth, CSRF,
body limits, CORS, security headers) is proved in `Lanes/Web/Http/RouterSound.lean` and
`Lanes/Web/Http/CorsSound.lean`. `docs/CLAIMS.md` gives every claim and its premises. A core has
a gate, a share of the pool and connections of its own, and nothing a request touches leaves its
thread.

Every application is served by one function, `Http.serve` (`Lanes/Web/IO/Cores.lean`), given an
`Http.App`: `App.router` (a typed `Http.Router` over a store, started with `Http.start`),
`App.routerWebsocket` (a typed router paired with a WebSocket `Http.Hub`), `App.routerBackend`
(a typed router over a custom `Cores.Backend`), `App.websocket` (WebSockets and `Http.Hub`), or
`App.respond` (a pure handler). `ServerConfig` holds the server options, `arrive` among them.
`serve` says on standard error where it serves (`Ops.startNotice`).

A handler's application whose store no loop drives, a store that is a function or PostgreSQL with
several hosts or `targetSessionAttrs` (`WebStore.loops`), is served on loops too: `Http.App.router`
runs each call on an offload thread (`Http.Cores.offloaded`).

A transaction's effects leave after its commit: as jobs, and as what live routes tell their pages.

| Kind of thing | What it is | In Lanes |
| --- | --- | --- |
| Pure code | decides | an application's functions, handlers, routers and protocol steps |
| Rows | what a transaction writes | jobs, sequenced rows, keys |
| In-memory owners | live state of one process | connections, live watches, WebSocket hubs |
| Adapters | the IO at the edge | the HTTP server, the PostgreSQL/SQLite/Redis/S3 clients, `LISTEN/NOTIFY` |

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
  meet none of them leaves its answer as it was. A store answers a live query (`Program.live`)
  with its version (`Db.Version`, PostgreSQL's snapshot) and spans (`Calls.watch`), and announces
  each commit's changes to live tables (`Store.announcements`): in memory in process, on
  PostgreSQL as a row of a table each instance reads (`Lanes/Services/Postgres/Live.lean`).
- `Http.App.router` serves a program's live routes beside its calls (`Lanes/Web/IO/Live.lean`,
  `docs/LIVE.md`): a live query's response carries an encrypted and authenticated token of what it
  read, and a stream of events whose URL names the tokens tells the client which routes to fetch
  again.
- A sequenced table (`Lanes/Db/Sequenced.lean`) stages each row under its call's order
  (`Handler.Ctx.order`), which the store gives a request its program names `ordered`, and numbers
  rows once committed, in that order, keeping the last `retain_max`. A reader behind them is told
  to start over. `Sequencer.start` runs the numbering (`Lanes/Web/IO/Sequencer.lean`).

Invariants are proved per transaction.

- What is claimed of an application's data is proved of each transaction (`Db.invariant`,
  `Txn.All.others`).
- A transaction's proof is a weakest precondition, which `txn_wp` rewrites to a goal about rows
  (`Lanes/Db/Wp.lean`).
- That PostgreSQL behaves like the model is a premise, checked against runs recorded from
  PostgreSQL (`oracles/postgres/`).

A store is behind an interface.

- What an application gives a store is a `Program` (`Lanes/Db/Program.lean`): its tables, its
  handler, its queries and the kinds of its requests.
- `Db.Store` (`Lanes/Db/Store.lean`) starts a program, whose calls then run as tasks. A store
  has one source of ids, which its programs share. A worker needs no more.
- `Http.WebStore` (`Lanes/Web/Store.lean`) is a store that also says how its calls run
  on loops, and gives their counts. `Http.start` starts a program on one, and `Http.App.router`
  serves it (`Lanes/Web/IO/Router.lean`, `Lanes/Web/IO/Store.lean`); `Db.Worker.start` runs a
  jobs table's worker on a program's calls (`Lanes/Web/IO/Jobs.lean`).
- An application is generic in its store, and only its `main` names one.
- Its contract (`Db.Keeps`, `Lanes/Db/Contract.lean`) is stated over the store's model, of the
  record of every caller and every process.
- A migration takes the tables of an earlier version to the declared ones. In Lean it is the
  tables it makes or changes and a pure function of the rows (`Db.Migration`,
  `Lanes/Db/Migration.lean`), whose obligation is that the new invariant holds of every database
  the old one held of, migrated (`Migration.Keeps`). Each store runs its own text for it, found
  by its name: PostgreSQL a SQL file, the store in memory the function. Rows an application needs
  at its start are written by a transaction.
- PostgreSQL implements it: `Postgres.Database` (`Lanes/Services/Postgres/IO/Database.lean`).
- The store in memory implements it: `Db.Memory.Database` (`Lanes/Web/IO/Memory.lean`), one
  reference that each call steps (`Lanes/Db/Memory.lean`). It takes and refuses a program's
  tables as PostgreSQL's start compares them, its columns in order. Its rows end with the process.
- SQLite implements it: `Sqlite.Database` (`Lanes/Services/Sqlite/IO/Database.lean`), a file
  or `:memory:`, its calls on a core's loop, each attempt on an offload thread of the server
  (`Cores.Seat.offload`) and a free connection of a pool.
- `main` chooses: the store in memory with `--memory`, SQLite with a `sqlite:` URL, else a
  database when one is named, and none or two refused (`Db.Choice.of`).

Several instances share only the database.

- Whatever instances must agree on lives in the database, so an instance can be replaced, scaled
  or restarted at any moment.
- Each instance runs the migrations not yet run at its start, and refuses to start on tables
  other than the declared ones (`Postgres.Typed.prepare`). `docs/DEPLOY.md` says how to deploy.

## The map

Each item is an area of `docs/CLAIMS.md`, in its order: what the piece is, where it lives, and
the axiom gate that lists its theorems.

- **Specification model and semantics**: pure transition processes (`Process`), specs (`Spec`),
  refinement (`Refines`), weak-fairness liveness (`LeadsTo`), and `Outside` composition for
  checking handlers beside external service models. `Lanes/Model/`. Gate: `LanesTests/Axioms/Model.lean`.
- **Composition: parallel processes**: `Process.par` composes independent processes on disjoint
  inputs and outputs, preserving invariants of each side. `Lanes/Model/Process.lean`. Gate:
  `LanesTests/Axioms/Model.lean`.
- **The gate and the HTTP server**: the gate decodes each request into an input, arms its
  deadline, and answers with the store's response or `504`. Connections, streams, WebSockets,
  `Http.Hub`, TLS and the operators' pages are around it. `Lanes/Web/Http/`, `Lanes/Web/IO/`.
  Gate: `LanesTests/Axioms/Web.lean`.
- **Pages, sessions and sign-in**: typed routes, forms, HTML with a template macro, cookies,
  signed tokens, password hashes, sessions, and sign-in by OAuth 2.0 and OpenID Connect.
  `Lanes/Web/Http/{Route,Cookie}.lean`, `Lanes/Web/Html/`, `Lanes/Web/Auth/`,
  `Lanes/Web/IO/SignIn.lean`. Gate: `LanesTests/Axioms/Web.lean`.
- **Adapters and models of external services**: what a process does not contain reaches it
  through outputs and inputs. An adapter is a model of the outside (`Outside`) and an IO shell that
  only performs. `Lanes/Outside/`, `Lanes/Web/IO/Client.lean`,
  `Lanes/Web/Http/Wire.lean`. Gate: `LanesTests/Axioms/Outside.lean`.
- **The core and the services**: the lean production core is what `import Lanes` gives (`LanesLib`
  + `LanesDb` + `LanesWeb`, with zero `LanesModel`, `LanesCheck`, `LanesProofs`, or `LanesTesting`
  code). A service is a universal infrastructure driver, with its model and its oracle when it is
  checked. `Lanes/Services/`, `Lanes/Services/README.md`, `LanesCli/Layers.lean`.
- **The platform: the environment and signals**: a reader that names its variables reads the
  configuration once, and SIGTERM starts a stop that loses nothing taken.
  `Lanes/Lib/Environment.lean`, `Lanes/Data/Secret.lean`, `Lanes/Web/Http/Shutdown.lean`,
  `Lanes/Runtime/IO/Environment.lean`, `Lanes/Runtime/IO/Clock.lean`, `Lanes/Runtime/IO/Signal.lean`.
  Gate: `LanesTests/Axioms/Outside.lean`.
- **S3 and Signature Version 4**: an S3 client whose calls are pure and signed, with presigned
  links, upload forms under a policy, and multipart uploads; on AWS it signs with static keys or
  the server's role, whose credentials a pure machine keeps fresh. `Lanes/Services/S3/`,
  `Lanes/Web/Http/{SigV4,SigV4Sound}.lean`, `Lanes/Outside/ObjectStore.lean`. Gates:
  `LanesTests/Axioms/Services.lean`, `LanesTests/Axioms/Web.lean`.
- **SQLite**: SQLite 3.52.0, vendored and bound, and the typed store's SQL for it with what
  an attempt sends after each answer. A library of its own, linked only by a program that
  imports it. `Lanes/Services/Sqlite/`, `native/sqlite.c`, `native/sqlite/`. Gate:
  `LanesTests/Axioms/Services.lean`.
- **PostgreSQL**: the frontend/backend protocol 3.0 in Lean, a connection as
  a pure step, a pool, and the deadline of a connection's request.
  `Lanes/Services/Postgres/`, `Lanes/Lib/Pool.lean`, `Lanes/Lib/Net/Deadline.lean`.
  Gates: `LanesTests/Axioms/Services.lean`, `LanesTests/Axioms/Lib.lean`.
- **The typed store**: durable state in PostgreSQL through typed tables and pure transactions,
  a `Handler Q A`, run at `SERIALIZABLE` with retries, its calls counted by kind of request. A
  row's id is an input: a fresh id of the call's context, from a sequence
  (`Lanes/Db/Ids.lean`). A transaction that can only read is a `Query`
  (`Lanes/Db/ReadOnly.lean`), run read only. `Lanes/Db/`,
  `Lanes/Web/Store.lean`, `Lanes/Db/Counts.lean`, `Lanes/Services/Postgres/Sql.lean`,
  `Lanes/Services/Postgres/IO/Engine.lean`, `Lanes/Services/Postgres/IO/Core.lean`, `Lanes/Services/Postgres/IO/Database.lean`. Gates:
  `LanesTests/Axioms/Db.lean`, `LanesTests/Axioms/Services.lean`.
- **Jobs, the outbox and acting once**: work that must outlive the process is a row of a jobs
  table, performed by a worker under the row's id. A worker lists the jobs due in a read-only
  transaction and claims each job by its id in a transaction of its own, so workers of several
  instances share one table. Acting once is a key stored in the transaction. `Lanes/Db/{Jobs,Worker,Once}.lean`, `Lanes/Web/IO/Jobs.lean`.
  Safety theorems live in `Lanes/Db/{JobsSound,WorkerSound,OnceSound}.lean`; fair-liveness is
  model-checked with `Check.live` (`Lasso`) in `LanesTests/JobContract.lean`. Gate: `LanesTests/Axioms/Db.lean`.
- **The checker**: `Check.search` explores every interleaving of a small instance,
  `Lanes/Check/Lasso.lean` (`Check.live`) searches for fair liveness counterexamples, and
  `Lanes/Check/Dst.lean` (`Check.dst`, `Check.dstWithRole`, `Check.dstWithPolicy`,
  `Check.shrinkTrace`) runs seeded weighted/swarm deterministic simulation with trace shrinking for
  instances too large for exhaustive BFS. `Lanes/Check/`. Gate: `LanesTests/Axioms/Check.lean`.
- **The proof layer**: `Lanes.Proofs` and `Lanes.Semantics` re-export soundness theorems,
  `DbM` store-level invariants, refinement, and liveness. Nothing executable imports them. `Lanes/Proofs.lean`,
  `Lanes/Semantics.lean`. Gates: `LanesTests/Axioms/Model.lean`, `LanesTests/Axioms/Db.lean`.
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
- **Payments**: a shop that charges each order at most once at Stripe, from an outbox, and is
  proved against the payment model. `examples/payments`. Gate:
  `examples/payments/Proofs/Axioms.lean`.
- **Chat**: a chat room on a live route over a sequenced table. `examples/chat`. Gate:
  `examples/chat/Proofs/Axioms.lean`.
- **rookery**: a small social network for bots, kept in PostgreSQL, each request one pure
  transaction. `examples/rookery`. Gate: `examples/rookery/Proofs/Axioms.lean`.
- **Every application**: what holds, or does not, of all of them. `examples/README.md`.
