# Architecture

How a request and its side effects move through Lanes, and how the repository's Lake libraries are
layered. Why it is built this way, each constraint with what a proof may assume of it and what it
costs, is in `README.md` ("Why it is built this way"). Verified claims, limits and every unproved
runtime or C file live in `TRUST.md`, and engineering rules in `AGENTS.md`.

## Request & execution lifecycle

Every service rests on four pure abstractions: (1) bidirectional `Http.Route` values that parse incoming URLs once at the edge and print links guaranteed to round-trip and dispatch without shadowing (`Http.Route.match?_link`, `Http.Router.routesDisjoint`, `Http.Router.decide_link`); (2) declarative per-endpoint `Http.Access`, `Http.RoutePolicy`, and `Http.AuthScheme` rules enforced in one place by `Http.SubRouter.mount` and `Http.Router.decide`; (3) pure `Db.Workflow.Of` (`Http.RouteM`) effect trees returned by handlers and folded identically by the live server, `Http.Loopback` tests, `Db.Worker` outbox loops, and `Check.Service` model checking; and (4) a closed `App.Writes` write set (`TxnM`) whose per-command proofs lift across every reachable `SERIALIZABLE` SQL history (`App.Writes.invariant_sql`). Thin IO shells only perform what those pure functions decide. On the per-core runtime, an HTTP request takes seven steps:

1. **Accept (`Http.Acceptor`):** One thread accepts TCP sockets and hands each connection to the
   core loop holding the fewest connections, where `Http.Conn.step` frames the request.
   With reusePort, each loop can instead accept directly. Each descriptor has an independent
   mutable slot on its owning core. An ordered deadline index holds at most one timer per
   active generation. A tick visits the due prefix, while shutdown enumerates all connections.
2. **Ops & admission gate (`Http.Ops`, `Http.Gate.Pending.admit`):** `/healthz`, `/readyz`, and
   `/metrics` are answered ahead of the gate. Every other request is admitted with a deadline or
   refused `503` when `pending_max` is full.
3. **Pure routing & policy (`Http.Serving.step`, `Lanes/Web/Http/Router/Serving.lean`):** Top-level
   rate limits (shared 64-shard cross-core table via `RateLimit.shardConfig` and
   `Serving.Effect.checkLimit`) run before body/form preparation
   (`Http.Router.prepareRequest`), followed by `/_lanes/live` handling, sub-router rate limits, and
   `Http.Router.decide` — parsing typed paths/queries and enforcing body size, CORS, authentication
   (`Auth.Verified`), authorization (`AuthScheme.resolve` / `AuthResolver`), and CSRF to produce an
   `Http.RouteM` (`Db.Workflow.Of`).
4. **Task folding (`Db.Workflow.Of.step`, `Lanes/Web/IO/Router/Serve.lean`):** The core shell runs
   `QueryM`, live `watch`, and `TxnM` steps on its `Db.Driver` at a captured `Moment`; runs
   `OffloadOp.liveToken`, `OffloadOp.randomBytes`, and steps of the process memory
   (`OffloadOp.mem`, one atomic update of the reference every core shares) inline; and dispatches external `.call`s and
   `OffloadOp.compute` to `Cores.Place.offloadCancellable`. `Http.Loopback`,
   `Check.Service.Routes`, and `Db.Worker` fold the same `Db.Workflow.Of` AST.
5. **Retry-memoized IDs (`DbM.freshId`, `Lanes/Db/CallFlow.lean`):** Sequence blocks are drawn
   lazily and memoized across serialization retries so retries allocate no extra IDs.
6. **Per-core SQL execution (`Postgres.coreSlice`, `Postgres.LiveStage`):** PostgreSQL runs
   `TxnM` at `SERIALIZABLE` and `QueryM` at `SERIALIZABLE READ ONLY` on the core's dedicated pool
   slice, pipelining `DbM.both` in 1 RTT and retrying serialization conflicts at the same `Moment`.
7. **Outcome & deadline (`Db.Outcome`, `Http.Gate.Pending.receive` / `expire`):** `.failed` and
   `.aborted` did nothing (`503` / domain response), whereas `.unknown` may have committed (`504`).
   A handler (`Http.HandlerM`) tracks its steps' effects: once a command committed or may have, or
   an outside call was made, a later fault is answered `504`, never a `503` that says a retry is safe.
   If the deadline expired first, the gate already answered `504`, cancels in-flight work, and drops
   the late reply.

Every server runs through `Http.serve` (`Lanes/Web/IO/Cores.lean`) over `Http.Site.serve` (router +
`Db.Store`), `Http.Site.serveBackend` (per-core `Db.Backend`), or `Http.Site.respond` (pure
handler). `App.run` (`Lanes/Web/IO/App.lean`) opens the configured store, verifies the SQL catalog,
serves `App.Writes`'s router, and starts its `App.BoundWorker`s and `Db.PruneTask`s.

## Post-commit dataflow & store drivers

```text
transaction commit ──┬── outbox row (Lanes/Db/Jobs.lean) ──► lease worker ──► external adapter
                     ├── live footprint (Lanes/Db/Footprint.lean) ──► live watches ──► SSE refetch
                     └── announcement ──► each open WebSocket's `watch` query ──► messages
```

- **Outbox & leases (`Lanes/Db/{Jobs,Lease,Idempotency}.lean`, `Lanes/Web/IO/Jobs.lean`):** External side
  effects are committed as job rows in the same `TxnM` transaction and executed off-core under
  run-numbered idempotency keys (`Jobs.Run.key`) and row leases.
- **Live watches (`Lanes/Db/Live.lean`, `Lanes/Web/IO/Live.lean`, `docs/LIVE.md`):** Live queries
  return a snapshot `Db.Version` and read spans (`Sql.Op.spans`). Commits touching `live table`s
  announce changed footprints (`Db.Announcements` — in-process on Memory, via `lanes_announced` rows
  on PostgreSQL in `Lanes/Services/Postgres/Live.lean`) so watching clients refetch.
- **Store engines (`Db.Store`, `Lanes/Db/Backend.lean`):** Applications are generic over the store
  (`DbM.Semantics.spec`, `Lanes/Db/DbMModel.lean`) and bind a concrete engine only in `main`
  (`Db.Choice.of`): `Postgres.Database` (`Lanes/Services/Postgres/IO/Database.lean`),
  `Sqlite.Database` (`Lanes/Services/Sqlite/IO/Database.lean`, executed via offload pool),
  `Db.Memory.Database` (`Lanes/Db/IO/Memory.lean`), or `Db.Choice.none` (`App.Writes.unit`). Schema
  evolution compiles one `Db.Migration` AST (`Db.Migration.ofOps` for the pinned Day-1 tables, then
  `addColumn` or `ofRawSql`; `Lanes/Db/Migration.lean`) to
  PostgreSQL DDL, SQLite DDL, and pure `Db.Sql.State` transitions (`Migration.Keeps`).

## Package & layer map

Imports flow strictly top-to-bottom within each group, enforced by `lanes lint` (`layering`,
`LanesCli/Layers.lean`). Production umbrellas link zero verification or test modules. Every module has a
page in the API docs (<https://tacitresearch.github.io/lanes/Lanes.html>):

| Layer / Lake target | Directories & entrypoints | Role |
| :--- | :--- | :--- |
| `lib` (`LanesLib`) | `Lanes/Data/`, `Lanes/Lib/`, `native/` | `lanes_data`, codecs, URLs/IPs, rate limits, process memories (`Mem`, `Mem.cache`, `Mem.breaker`), outside-call fakes (`Rpc.Fake`), env, OpenSSL/OS C bindings |
| `runtime` (`LanesRuntime`) | `Lanes/Runtime/`, `native/loop.c` | `Offload` queue/cancellation model and `Runner` epoll/kqueue loop |
| `db` (`LanesDb`) | `Lanes/Db/` (core) | `TableMap`, `DbM` (`QueryM`/`TxnM`), `Sql.Op`, `Migration`, `Footprint`, `Live`, `Memory` |
| `web` (`LanesWeb`) | `Lanes/Web/` (core) | `Http` wire/conn/gate/router/loopback, `Html`, `Auth`, `SigV4`, per-core `Cores` |
| `ext` & `lanes` (`Lanes`) | `Lanes/Db/{AppWrites,Jobs,Lease,Idempotency,Prune}.lean`, `Lanes/Web/Auth/OAuth.lean`, `Lanes/Web/IO/{App,SignIn}.lean`, `Lanes.lean` | Closed `App.Writes`, outbox/leases/keys, OAuth/OIDC sign-in, `App.run`, production umbrella |
| `services` (`LanesServices`, `LanesSqlite`) | `Lanes/Services/{Postgres,Sqlite,S3,Redis,Oidc}/` | Opt-in protocol drivers and service umbrellas (`Lanes/Services/README.md`) |
| `model` → `check` → `proofs` | `Lanes/Model/`, `Lanes/Outside/`, `Lanes/Check/`, `Lanes/Proof/`, `Lanes/Proofs.lean` | Transition specs, `Rpc.Server`, outside models, BFS/lasso/DST checker, `db_wp`, `*Sound` theorems |
| `testing` (`LanesTesting`) | `Lanes/Testing/`, `Lanes/Services/S3/Testing.lean` | Fakes, `Testing.Browser`, live subscriptions (`Testing.Live`), `Find.Db` / `Find.Migration`, test runner |
| `LanesCli` & `LanesReach` | `LanesCli/`, `LanesReach/` | `lanes` CLI (`new`, `dev`, `routes`, `lint`, `check`, `stats`, `receipt`, `schema`) and compiled module reachability gate |
