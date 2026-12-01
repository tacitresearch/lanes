# Architecture

How Lanes is built: the model, the path of a request, and where each piece lives. What Lanes
claims and its limits are in `docs/CLAIMS.md`, the rules in `AGENTS.md`, and what is trusted in
`TRUSTED.md`.

## The model, and how a request goes through it

All logic is pure step functions. The semantics is one executable function over them,
`SysState.step`. The code that runs, the checker that explores and the proofs are all about that
function. IO happens only in a few small shells, each of which performs what a pure function
decides.

A step decides and never acts. It takes some state and an input, and gives the new state and
its effects as data. Waiting is two steps joined by a message, so a step sees no interference
while it runs, and what may change between two steps is all there is to reason about.

State has one owner, and a step is atomic for its owner. An actor and a connection take their
steps in turn. The store takes many at once and runs again one that conflicts, with the same
result as if each had waited its turn. An invariant that mentions the state of two owners can be
broken between their steps, so what an invariant mentions has one owner.

- The database owns what is durable, shared between instances or bound by an invariant. Its
  step is a transaction. `SERIALIZABLE` makes transactions that run at once equivalent to some
  order of them one at a time, so the database is one owner with a large step, without running
  one step at a time.
- An actor owns state that lives with the process. Its step is a message.
- A connection owns one socket's protocol state. Its step is an I/O event.

An application is a process that keeps nothing it cannot lose.

- Its actors are volatile: a restart puts every one back at its initial state.
- What must outlive the process lives in services outside, each with a model in Lanes: PostgreSQL
  through the typed store, S3 for objects, email and payments.

A request to a web application whose logic is a handler takes this path where loops serve it,
as in what `lanes new` writes (`examples/counter`) and `examples/rookery`, with its `arrive` and
its stream, on PostgreSQL. Where the store's driver does not serve it on a loop, its calls run
on the loops' offload threads, as the last paragraph here says:

1. The server reads it (`Http.Conn`), on the loop of the core its connection was given to
   (`Http.Cores.serveRelay`). One thread accepts, and gives each connection to the core that holds
   the fewest (`Http.Acceptor`).
2. The bridge takes out what must not enter the system and parses the rest into an input
   (`Bridge.prepare`, `Bridge.decode`).
3. The gate admits it, or answers `503` (`Gate.admit`).
4. The core starts the store's call for it, under the request's id (`Direct.admitted`). No
   actor is stepped and no task is started: such an application runs no runtime.
5. The store makes the call's context: the time, a seed, and as many fresh ids as the handler
   declares, taken from a block of a sequence (`Handler.Ctx`, `Ids.Supply`).
6. The store runs the application's handler on PostgreSQL at `SERIALIZABLE`, on a connection
   of that core (`Postgres.Typed.Driver.backend`, each attempt a `Postgres.Stage`). The handler is a pure function from the context and the
   request to one transaction (`Handler`, `Txn`). A request that only reads is a query
   (`Query`), whose type has no write, and the store runs the requests its `queries` names
   read only.
7. The core gives the gate the answer, which the bridge renders (`Direct.replied`). A call that failed did nothing, and one whose result is unknown may have
   committed: the bridge answers the two apart. If the request's deadline passed first, the gate
   has answered `504`, and it drops the store's answer.

The store tries a transaction again on a conflict, at the same context. The transaction is all
the request does, so trying it again repeats nothing.

The specification of steps 3 to 7 is the gate joined to the relay (`Http.fronted`, `Db.Relay`),
an actor that keeps nothing and sends each request to the store. Every run of the path is a run
of it (`Http.Direct.World.refines`). A request the gate admits is answered with the store's
reply, or with `504` when its deadline passes first (`Http.Direct.World.Run.pending_answered`,
`Http.Direct.World.Run.admitted_replied`, and `Lanes/Semantics/Relay.lean` of the
specification). `docs/CLAIMS.md` gives the premises. A core has a gate, a share of the pool and connections of
its own, and nothing a request touches leaves its thread.

Every application is served by one function, `Http.serve` (`Lanes/Web/IO/Cores.lean`), given an
`Http.App` of one of the two owners of state: `App.actors`, a system with actors of its own, or
`App.store`, a program over a store, which `main` starts first (`Http.start`, or `Http.startHot`
for hot rows), where a store's refusal is reported, and which a jobs worker may share.
`App.backend` and `App.hotBackend` serve a driver of one's own. Each takes the options of its
kind; `ServerConfig` holds the rest, `arrive` among them. `serve` says on standard error where it serves (`Ops.startNotice`).

An application whose system is more than the relay runs its actors on the same cores
(`Http.App.actors`): each loop's thread is also a core of
`Lanes/Runtime/IO/Cores.lean`, each actor lives on one core, and a message, an input or a
response for another core crosses through that core's bounded mailbox (`Lanes.Mailbox`). A
request may switch protocols on loops too (WebSockets, `Http.Upgrade`), and a request its `view` names is answered
there from a peek each core reads of its own actors (`Cores.Shared.tryPeek`). A handler's application whose store no loop drives, a store that is a function or
PostgreSQL with several hosts or `targetSessionAttrs` (`WebStore.loops`), is served on loops
too: `Http.App.store` runs each call on an offload thread (`Http.Cores.offloaded`).

A transaction's effects leave after its commit, as jobs or broadcasts.

| Kind of thing | What it is | In Lanes |
| --- | --- | --- |
| Pure code | decides | an application's functions, handlers and steps |
| Rows | what a transaction writes | jobs, feed events, keys |
| In-memory owners | live state of one process | actors, the hub |
| Adapters | the IO at the edge | the HTTP server, the PostgreSQL client, `LISTEN/NOTIFY`, mail and payment clients |

```
transaction ── writes, in its commit ──┬── a job ───────► jobs worker ──► outbound adapter
                                       │                  at least once, by the row's id
                                       │
                                       └── a broadcast ─► fan-out numbers it after commit
                                                          ──► hub ──► each server's sockets
```

- A job is a row of an outbox, written by the request's transaction (`Lanes/Db/Jobs.lean`). A
  worker performs it under its run, the row's id and the number of its runs that succeeded, as
  the idempotency key (`Lanes/Web/IO/Jobs.lean`).
- A key a client sends to act once is a row too (`Keys.once`).
- So an effect is performed only for a transaction that committed, where the application's
  transactions keep every job of the table (`docs/CLAIMS.md`, "Jobs, the outbox and acting
  once", has the claim and its premise).
- A broadcast is an event a transaction stages under an id of its own in a feed
  (`Lanes/Db/Feed.lean`). Each instance's fan-out numbers staged events in the order of their ids, one
  batch a turn, and its hub pushes them to the connections that follow the feed
  (`Lanes/Web/IO/Fanout.lean`, `Lanes/Db/Hub.lean`). PostgreSQL's `LISTEN/NOTIFY` only wakes the
  other instances (`Lanes/Services/Postgres/IO/Listen.lean`); a client that missed events reads
  every event after the last number it saw.
- Live watches are a pure machine (`Lanes/Db/Live.lean`): an instance's watches of queries,
  told "may have changed" after a commit that writes what one reads, and re-checked oldest first,
  so that a lost notification costs at most `Config.interval` re-checks.
- What a query reads and what a transaction writes are defined from their typed operations
  (`Lanes/Db/Footprint.lean`): a query reads keys and index ranges, and a commit whose changes
  meet none of them leaves its answer as it was. A store answers a live query (`Program.live`)
  with its version (`Db.Version`, PostgreSQL's snapshot) and spans (`Calls.watch`), and announces
  each commit's changes to live tables (`Store.announcements`): in memory in process, on
  PostgreSQL as one `NOTIFY` before `COMMIT` (`Lanes/Services/Postgres/Live.lean`).
- `Http.App.store` serves a program's live routes beside its calls (`Lanes/Web/IO/Live.lean`,
  `docs/LIVE.md`): a live query's response carries a signed token of what it read, and a stream
  of events whose URL names the tokens tells the client which routes to fetch again.
- A sequenced table (`Lanes/Db/Sequenced.lean`) stages each row under its call's order
  (`Handler.Ctx.order`), which the store gives a request its program names `ordered`, and numbers
  rows once committed, in that order, keeping the last `retain_max`. A reader behind them is told
  to start over.
- An actor's effects need no commit and go to the adapters at once.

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
  on loops, and gives their counts. `Http.start` starts a program on one, and `Http.App.store` serves it
  (`Lanes/Web/IO/Store.lean`); `Db.Worker.start` runs a jobs table's worker on a program's
  calls (`Lanes/Web/IO/Jobs.lean`).
- Hot rows (`Lanes/Db/HotRows.lean`, issue #545) is a pure machine by which a process runs the
  calls of one key one at a time and the calls queued behind them as one transaction, and the
  program of batches a store runs for it (`HotRows.program`). `Http.startHot` starts a
  program so, given the key of each request (`HotRows.Config`): on loops each key belongs to the
  core its hash names (`HotRows.owner`), and a call for another core's key, and its answer back,
  cross through the cores' mailboxes (`Lanes.Mailbox`). `Lanes/Web/IO/HotRows.lean`.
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

Actors with state of their own are the tool for what lives in one process: a cache, a protocol in
progress, a coordination (`examples/bank`, `examples/kv-cache`).

## The map

Each item is an area of `docs/CLAIMS.md`, in its order: what the piece is, where it lives, and
the axiom gate that lists its theorems.

- **Actors and the semantics**: an actor is `init`, `step` and `recover`, and one function,
  `SysState.step`, says what a system of actors does under an environment model. `Lanes/Core/`,
  `Lanes/Proof/`. Gates: `Tests/Axioms/Core.lean`, `Tests/Axioms/Proof.lean`.
- **The kernel and the runtime**: a system runs in one process, its actors on cores, each
  actor on one (`Lanes/Runtime/Cores.lean`, `Lanes/Runtime/IO/Cores.lean`). The scheduler's
  decisions are pure functions, and the kernel is the same decisions on one thread. `Lanes/Runtime/`. Gate:
  `Tests/Axioms/Runtime.lean`.
- **Composition: joins**: `System.join` makes two systems one, routing an output of one to the
  other as a message. `Lanes/Core/Join.lean`, `Lanes/Proof/{JoinSound,MapIOSound}.lean`,
  `Lanes/Semantics/FairJoin.lean`. Gates: `Tests/Axioms/Proof.lean`,
  `Tests/Axioms/Semantics.lean`.
- **The gate and the HTTP server**: the gate decodes each request into an input, arms its
  deadline, and answers with the system's response or `504`. Connections, streams, WebSockets,
  TLS and the operators' pages are around it. `Lanes/Web/Http/`, `Lanes/Web/IO/`,
  `Lanes/Semantics/{Front,Relay}.lean`. Gates: `Tests/Axioms/Web.lean`,
  `Tests/Axioms/Semantics.lean`.
- **Observability**: W3C trace context, read once at the edge into typed ids and written back,
  spans, metrics and log records written as OTLP in Protocol Buffers, and the exporter's queue as a pure machine; the server's span of each request
  (`Lanes/Web/Http/Trace.lean`), and the exporter that sends them to a collector
  (`Lanes/Web/IO/Otel.lean`). `Lanes/Lib/Trace/`, `Lanes/Lib/Otlp/`,
  `Lanes/Lib/Encoding/Protobuf.lean`. Gates: `Tests/Axioms/Lib.lean`, `Tests/Axioms/Web.lean`.
- **Pages, sessions and sign-in**: typed routes, forms, HTML with a template macro, cookies,
  signed tokens, password hashes, sessions, and sign-in by OAuth 2.0 and OpenID Connect.
  `Lanes/Web/Http/{Route,Cookie}.lean`, `Lanes/Web/Html/`, `Lanes/Web/Auth/`,
  `Lanes/Web/IO/SignIn.lean`. Gate: `Tests/Axioms/Web.lean`.
- **Adapters and models of external services**: what a system does not contain reaches it
  through outputs and inputs. An adapter is a model of the outside (`Outside`) and a handler that
  only performs. `Lanes/Outside/`, `Lanes/Web/IO/Client.lean`,
  `Lanes/Web/Http/{Wire,SharedCache}.lean`. Gate: `Tests/Axioms/Outside.lean`.
- **The core and the services**: the core is what `import Lanes` gives. A service is a vendor's
  client, with its model and its oracle when it is checked. `Lanes/Services/`,
  `Lanes/Services/README.md`, `LanesCli/Layers.lean`.
- **The platform: the file system**: a pure model of a file system with crash semantics, and two
  patterns proved on it: replacing a file whole, and an append-only log.
  `Lanes/Outside/FileSystem/`, `Lanes/Outside/IO/FileSystem.lean`, `Lanes/Lib/File.lean`. Gate:
  `Tests/Axioms/Outside.lean`.
- **The platform: the environment and signals**: a reader that names its variables reads the
  configuration once, and SIGTERM starts a stop that loses nothing taken.
  `Lanes/Outside/Environment.lean`, `Lanes/Data/Secret.lean`, `Lanes/Web/Http/Shutdown.lean`,
  `Lanes/Runtime/IO/Signal.lean`. Gate: `Tests/Axioms/Outside.lean`.
- **S3 and Signature Version 4**: an S3 client whose calls are pure and signed, with presigned
  links, upload forms under a policy, and multipart uploads; on AWS it signs with static keys or
  the server's role, whose credentials a pure machine keeps fresh. `Lanes/Services/S3/`,
  `Lanes/Web/Http/{SigV4,SigV4Sound}.lean`, `Lanes/Outside/ObjectStore.lean`. Gates:
  `Tests/Axioms/Services.lean`, `Tests/Axioms/Web.lean`.
- **Anthropic**: a client of the Messages API that streams, reads a stream into a reply, and
  tries again only after a limit or a failure, with a model, a fake, and a job of an outbox that
  calls the model and writes its reply back. `Lanes/Services/Anthropic/`.
  Gate: `Tests/Axioms/Services.lean`.
- **Stripe**: a client that makes a PaymentIntent under an idempotency key and reads its
  webhooks, with the payment model it is read by and a fake for tests.
  `Lanes/Services/Stripe/`, `Lanes/Outside/Effects/Basic.lean`, `Lanes/Outside/Idempotent.lean`.
  Gate: `Tests/Axioms/Services.lean`.
- **Mail and SMTP**: messages written as RFC 5322 and MIME say, mailboxes read with their names,
  and an SMTP client that is a pure state machine for one session, which reaches any provider
  with an SMTP endpoint (Amazon SES, Postmark, SendGrid, Mailgun). `Lanes/Lib/Mail.lean`,
  `Lanes/Lib/Mail/`. Gate:
  `Tests/Axioms/Lib.lean`.
- **SQLite**: SQLite 3.52.0, vendored and bound, and the typed store's SQL for it with what
  an attempt sends after each answer. A library of its own, linked only by a program that
  imports it. `Lanes/Services/Sqlite/`, `native/sqlite.c`, `native/sqlite/`. Gate:
  `Tests/Axioms/Services.lean`.
- **PostgreSQL and the store model**: the frontend/backend protocol 3.0 in Lean, a connection as
  a pure step, a pool, the deadline of a connection's request, and a model of a transactional
  store at read committed and serializable.
  `Lanes/Services/Postgres/`, `Lanes/Lib/Pool.lean`, `Lanes/Lib/Net/Deadline.lean`,
  `Lanes/Outside/Store/`. Gates: `Tests/Axioms/Services.lean`, `Tests/Axioms/Lib.lean`,
  `Tests/Axioms/Outside.lean`.
- **The typed store**: durable state in PostgreSQL through typed tables and pure transactions,
  a `Handler Q A`, run at `SERIALIZABLE` with retries, its calls counted by kind of request. A
  row's id is an input: a fresh id of the call's context, from a sequence
  (`Lanes/Db/Ids.lean`). A transaction that can only read is a `Query`
  (`Lanes/Db/ReadOnly.lean`), run read only. `Lanes/Db/`,
  `Lanes/Web/Store.lean`, `Lanes/Db/Counts.lean`, `Lanes/Services/Postgres/Sql.lean`,
  `Lanes/Services/Postgres/IO/Db.lean`, `Lanes/Services/Postgres/IO/Database.lean`. Gates:
  `Tests/Axioms/Db.lean`, `Tests/Axioms/Services.lean`.
- **Jobs, the outbox and acting once**: work that must outlive the process is a row of a jobs
  table, performed by a worker under the row's id. A worker lists the jobs due in a read-only
  transaction and claims each job by its id in a transaction of its own, so workers of several
  instances share one table. Acting once is a key stored in the transaction. `Lanes/Db/{Jobs,Worker,Once}.lean`, `Lanes/Web/IO/Jobs.lean`.
  The contract of jobs, that a job committed is attempted at least once, is
  `Lanes/Semantics/JobContract.lean`. Gates: `Tests/Axioms/Db.lean`, `Tests/Axioms/Semantics.lean`.
- **Leases and semaphores**: a key's slots held in rows, each hold with a fencing token that
  only grows, and a queue of waiters served in order: instances coordinate by transactions on
  rows, not by consensus. `Lanes/Db/{Leases,LeasesSound}.lean`. Gate: `Tests/Axioms/Db.lean`.
- **Behaviours: servers and acting once**: `Server.system` runs a service's spec as one actor,
  and `Once.actor` acts once on a request its client names. `Lanes/Behaviours/`,
  `Lanes/Semantics/{Service,Once}.lean`. Gate: `Tests/Axioms/Semantics.lean`.
- **The checker**: `Check.system` explores every interleaving of a small instance under an
  environment model, running the actors' own `step`. `Check.systemLive` searches the same
  states for a fair run in which a leads-to never comes true (`Lanes/Check/Lasso.lean`). `Lanes/Check/`,
  `Lanes/Semantics/{Monitor,MonitorSound}.lean`. Gate: `Tests/Axioms/Check.lean`.
- **The proof layer**: refinement to a spec, linearizability stated as refinement, and liveness
  over fair runs. Nothing executable imports it. `Lanes/Semantics/`. Gate:
  `Tests/Axioms/Semantics.lean`.
- **Data and the standard library**: `Enum`, `Sample`, `lanes_data` and the queue, then encodings,
  addresses, URLs, time, metrics, rate limits, logs and compression, all total and `Std`-only.
  `Lanes/Data/`, `Lanes/Lib/`, `oracles/`. Gate: `Tests/Axioms/Lib.lean`.
- **Bound C**: what Lean cannot express is bound from OpenSSL and the operating system: hashes,
  signatures, authenticated encryption, key agreement, TLS, and the file calls `IO.FS` lacks. `native/`, `Lanes/Lib/Crypto/`,
  `Lanes/Lib/Net/IO/Tls.lean`. Gate: `Tests/Axioms/Lib.lean`.
- **The test kit**: what an application's tests run against: a fake S3, a fake Stripe, a fake
  identity provider, a scripted browser, and the search for a counterexample to an invariant. No
  binary that serves links it. `Lanes/Testing/`, `Lanes/Services/S3/Testing.lean`,
  `Lanes/Services/Stripe/Testing.lean`.
  - The search tries a handler's transactions from small databases (`Lanes/Testing/FindDb.lean`),
    a migration on small databases of the tables before it (`Lanes/Testing/FindMigration.lean`),
    and an actor's steps and restarts from small states (`Lanes/Testing/FindActor.lean`), each
    satisfying the invariant, reachable or not. An application declares its searches as a list
    of `Find.Search`. `lake test` runs them, and `lake exe check find` runs them alone
    (`Find.command`, `Lanes/Testing/Find.lean`).
- **Tooling**: the `lanes` command (`new`, `lint`, `check`, `stats`), CI, and the axiom gates.
  `LanesCli/`, `.github/`, `scripts/`, `Tests/Axioms.lean`.

The applications are in `examples/`, each its own Lake package that requires Lanes as a user
would. `examples/README.md` gives the order to read them in.

- **Counter**: what `lanes new` writes, a count kept in PostgreSQL, or in memory with `--memory`.
  `examples/counter`. Gate:
  `examples/counter/Counter/Proofs/Axioms.lean`.
- **Bank**: accounts as actors that move money, also served over HTTP. `examples/bank`. Gate:
  `examples/bank/Bank/Proofs/Axioms.lean`.
- **Key-value store**: a store with front ends, whose read cache breaks refinement.
  `examples/kv-cache`. Gate: `examples/kv-cache/KV/Proofs/Axioms.lean`.
- **Watchdog**: a dog that barks unless its keeper pings. `examples/watchdog`. Gate:
  `examples/watchdog/Watchdog/Proofs/Axioms.lean`.
- **Payments**: a shop that charges each order at most once at Stripe, from an outbox, and is
  proved against the payment model. `examples/payments`. Gate:
  `examples/payments/Shop/Proofs/Axioms.lean`.
- **Reminders**: reminders over HTTP, each a job of a jobs table, for members who sign in.
  `examples/reminders`. Gate: `examples/reminders/Reminders/Proofs/Axioms.lean`.
- **Uploads**: uploads of any size, handed to the system in pieces of 64 KiB.
  `examples/upload`. Gate: `examples/upload/Upload/Proofs/Axioms.lean`.
- **Sign-in**: members of a site signed in with Google or GitHub, with sessions.
  `examples/sign-in`. Gate: `examples/sign-in/SignIn/Axioms.lean`.
- **Chat**: a chat room over WebSockets. `examples/chat`. Gate:
  `examples/chat/Chat/Proofs/Axioms.lean`.
- **rookery**: a small social network for bots, kept in PostgreSQL, each request one pure
  transaction. `examples/rookery`. Gate: `examples/rookery/Rookery/Proofs/Axioms.lean`.
- **Shared expenses**: groups that share costs. Its proofs use Mathlib and its program does not.
  `examples/expenses`. Gate: `examples/expenses/Expenses/Proofs/Axioms.lean`.
- **Every application**: what holds, or does not, of all of them. `examples/README.md`.
