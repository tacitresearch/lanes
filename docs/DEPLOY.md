# Deploying an application

A Lanes application is a stateless process: one binary, no disk of its own, its data in
PostgreSQL. It is deployed as any stateless container is: several instances behind a load
balancer, replaced, scaled or restarted at any moment. This page is what is particular to Lanes.
What `lanes new` writes (`examples/counter`) follows it; so does `examples/rookery`.

## The rule for several instances

Memory is for state you can lose; what invariants mention lives in the database. A restart wipes
in-memory state, and another instance has memory of its own.
So anything that must outlive the process, or that the instances must agree on, lives in the
database: a count, a session, a failed log-in, an idempotency key, a job, an effect still to
perform. Each request does what it does to it in one pure transaction, which the store runs at
`SERIALIZABLE`, so requests served by different instances
at once still take effect in some serial order. What a process may keep in memory is what is safe
to lose and to differ between instances: a cache, a connection, a live watch, a request in
progress.

Each instance may run a worker of the same jobs table (`Lanes/Db/Lease.lean`). A round claims
the jobs due in one transaction and leases each in its row, so a job is one worker's until its
lease runs out. A worker keeps nothing between steps: one that stops or dies leaves its jobs
leased, and they are due again when their leases run out.

An attempt's idempotency key is the name the worker's adapter is given, the job's id and the
run's number, with colons: `outbox:7:0` (`Jobs.Run.key`). A release that changes the name, or
the key's form, sends a new key for a job whose attempt was not yet answered, and a receiver
may then take it twice.

`Jobs.http` puts its key in the header in place of any the call carries, unless `named` gives
the application's own key, which is sent as it is at a job's first run and with `:` and the
run's number at a later one.

## Finished jobs and idempotency keys are pruned periodically

A worker's round claims and finishes, and `Keys.once` only adds. To bound table growth, list
`PruneTask.jobs` and `PruneTask.keys` in the application's `App.Spec.prunes`; `App.run` runs them
on `Db.Pruner.start` (`Lanes/Db/IO/Prune.lean`) beside the server:

- `Queue.pruneTerminalBefore ref cutoff_ms` deletes the jobs done, failed or cancelled whose
  `due_ms` is before `cutoff_ms`, and no pending job.
- `Keys.pruneBefore ref cutoff_ms` deletes the keys recorded before `cutoff_ms`, and none
  recorded at or after it. A request repeated under a pruned key runs again, so keep keys for
  longer than a client retries.
- Prune a jobs table only when no invariant needs its finished rows. `examples/payments` keeps
  every charge row, since each order has its charge, and prunes only its keys
  (`Shop.pruneTasks`, proved by `Shop.pruneTasks_preserve`). A charge row cannot go with its
  order either: the order's id could then be placed and charged again.
- A prune task is a transaction of the application's `App.Spec`, so `App.Spec.invariant_sql`
  asks that it keep the invariant beside every command and worker transaction.

`Db.Pruner.start` is crash-only (holds no durable state in memory) and runs each task in its own
`SERIALIZABLE` transaction on `interval_ms` with `cutoff_ms = now_ms - retention_ms`.

## Live features reach every instance through the store

What a page on another instance must see goes through the database, never from instance to instance.

- **Live routes.** A page that shows a query stays current on a live route (`docs/LIVE.md`).
  Each write to a table a live query may read announces its changes, which every instance hears
  and tells the pages whose last read they touch. The page fetches the route again, through the
  same handler and session check. Nothing is pushed but "may have changed".
- **Order.** Rows that readers must see in one order, such as a room's lines, are numbered directly
  inside the writer's `SERIALIZABLE` `DbM` transaction (as `examples/chat/Chat/Domain.lean` does by
  reading the current maximum id and inserting the next in one transaction), giving immediate
  read-your-writes and keyset pagination without staging tables or background sequencers.
- **Example.** `examples/chat` writes each line in one `SERIALIZABLE` transaction and pushes updates
  to every page showing the room over `data-lanes-live`. `examples/rookery`'s timeline is a live
  route over posts and follows.
- **Cost.** Each write to a live table inserts one row into `lanes_announced` before `COMMIT`
  (polled by each instance every `Reader.Config.poll_ms`, with no `NOTIFY` lock serialization).
  A page told refetches its route: one read-only `QueryM`.

## Live routes need one key on every instance

A live route's watch tokens and stateless `/_lanes/live` subscription cookies are encrypted and
authenticated with `Auth.box` by whichever instance answers the request and decrypted by whichever
instance takes `POST /_lanes/live` or `GET /_lanes/live` (`docs/LIVE.md`).

- `Live.Options.keys` (`RouterOptions.live`) comes from the secret store, the same on every instance, like a
  cookie's key.
- `App.run` reads it from `LANES_LIVE_KEY` (deriving `App.Config.liveTables` automatically from
  tables declared with `live table`). On PostgreSQL with `liveTables` watched, it refuses to start
  without one and says so (`Live.startKey`). On the store in memory or SQLite, which one process
  serves, it makes a key at start when none is given.
- To rotate, put the new key first under a new id, and keep the old one after it under its own
  id for a day (`Live.Options.token_s`): a token names the id of the key that encrypted it.
- Watch tokens ride in `POST /_lanes/live` bodies and an `HttpOnly`, `SameSite=Lax`,
  `Path=/_lanes/live`-scoped cookie (`__lanes_live`) rather than URL query strings, keeping tokens
  out of proxy access logs and letting any replica hydrate `GET /_lanes/live?sub=<handle>` without
  sticky sessions (while an in-place `POST /_lanes/live` `upsert`/`remove` on another replica
  answers `404` so `live.js` re-subscribes cleanly).
- **HTTP/1.1 SSE connection limit and proxy buffering:** Lanes serves HTTP/1.1 only, and each
  browser tab with live routes holds one open `EventSource` connection. Browsers cap HTTP/1.1
  connections per origin at 6, so terminating HTTP/2 at the load balancer or reverse proxy in front
  of Lanes is required for multi-tab live-route usage (multiplexing SSE streams and fetches over
  one HTTP/2 connection). Disable response buffering on `/_lanes/live` (for example,
  `proxy_buffering off` in nginx) so events flush immediately, and keep the proxy's upstream read
  timeout above `ServerConfig.heartbeat_ms` (15 s).
- On PostgreSQL each write to a live table inserts a row of `lanes_announced` before `COMMIT`,
  and each instance polls it on its own schedule without holding a `LISTEN` connection
  (`docs/LIVE.md`, "On PostgreSQL").

## Supported platforms

- **Linux and macOS** are primary deployment and development platforms (full pure, PostgreSQL,
  SQLite, TLS, and Redis suites run in CI).
- **Windows (`wepoll`) is experimental:** Lanes builds and passes its pure suite plus a live
  HTTP/SSE smoke test on Windows CI, while PostgreSQL, TLS, and SQLite live suites are tested on
  Linux and macOS. Deploy production services on Linux containers.

## The image

The binary links only the C library: build it with Lake in one stage, and copy it, with the
migrations, into a small one.

```dockerfile
FROM debian:bookworm AS build
RUN apt-get update && apt-get install -y curl git clang && \
    curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /app
COPY . .
RUN lake build

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y ca-certificates && rm -rf /var/lib/apt/lists/*
COPY --from=build /app/.lake/build/bin/myapp /usr/local/bin/myapp
COPY --from=build /app/migrations /app/migrations
WORKDIR /app
ENV LANES_HOST=0.0.0.0
ENV LEAN_NUM_THREADS=2
EXPOSE 8080
ENTRYPOINT ["myapp", "8080"]
```

- `ca-certificates` is for TLS to the database and other services (`Tls.Trust.system`).
- `LANES_ORIGIN` must be set at deploy time (e.g. `https://example.com`) whenever
  `LANES_HOST=0.0.0.0` or the app sits behind a TLS-terminating load balancer: without it, the
  generated app defaults its CSRF origin to `http://<LANES_HOST>:<port>` (`http://0.0.0.0:8080`),
  causing browser `POST` same-origin CSRF checks to fail with `403`.
- `LEAN_NUM_THREADS` is the number of Lean's worker threads. Lean starts one for each core of
  the machine unless it is set, whatever CPUs the container is given. Set it to the container's
  CPUs: 2 here, for a container of 2 CPUs ("Cores, processes and connections to PostgreSQL" below).

## TLS: at the load balancer, or in the application

Behind a load balancer, let the balancer terminate TLS (an ALB or an NLB with a TLS listener and
a certificate it renews, Cloudflare, a platform's router) and send HTTP to the instances on the
private network: it renews the certificate, speaks HTTP/2 to browsers, and is where readiness is
read. That is the case this page describes, and `ServerConfig.tls` stays `none`.

Terminate TLS in the application when nothing stands in front of it: one instance on a machine
of its own, reached from the internet on port 443, or an NLB that passes TCP through to an
instance that must hold the certificate. Set `ServerConfig.tls` to the certificate chain and its
key, PEM files, the key unencrypted:

```lean
server ← Http.serve (Http.Site.serve router store run (opts := opts))
  { host := "0.0.0.0", port := 443,
    tls := some { cert := "/etc/myapp/tls/fullchain.pem", key := "/etc/myapp/tls/privkey.pem" } }
```

- **The certificate**: from an ACME client (certbot, lego) or the platform's secret store. Give
  the chain with the server's certificate first (Let's Encrypt's `fullchain.pem`). Mount the key
  readable by the application's user only; Lanes reads it once at the start and at each reload,
  and never writes it anywhere.
- **Renewal**: certificates last 60 to 90 days. `Running.stopOnSignal` reads the files again on
  SIGHUP, so the ACME client's deploy hook sends `kill -HUP` to the process
  (`certbot renew --deploy-hook 'pkill -HUP myapp'`); a program that does not wait in
  `stopOnSignal` calls `Running.reloadTls`. Open connections keep the certificate they began
  with, and a reload that fails leaves the old one and says why on stderr.
- **Port 443** needs the capability to bind a low port (`CAP_NET_BIND_SERVICE`, systemd's
  `AmbientCapabilities=`), or a redirect from 443 to the application's port.
- **What it does not do**: HTTP/2, several certificates chosen by SNI, OCSP stapling, client
  certificates, and a listener on port 80 that redirects to HTTPS. A client that speaks HTTP to
  the TLS port is closed without an answer.

## Configuration, from the environment

What `lanes new` writes reads its variables once, at the start, with `setup` in `Main.lean`, a
reader of the environment (`Lanes/Lib/Environment.lean`). A variable that is not valid, or
required and unset, stops the start, and every such variable is listed at once; a secret's
value is never shown. `Environment.describe setup` lists the variables, each with its text and its default.

- **The store**: a deploy names a database. The flag `--memory` asks for the store in memory,
  whose rows end with the process and which no other instance shares, for a trial or a test; it
  says so on standard error at the start. Given neither, or both, the application refuses to
  start and names both (`Db.Choice.of`), so a misspelt variable never gives a store that loses
  everything. A `DATABASE_URL` of `sqlite:PATH` asks for SQLite (`Sqlite.Database`), which an
  application serves only if it imports `Lanes.Services.Sqlite`: a file one machine's
  instances share, or `sqlite::memory:`.
- **The database**: `DATABASE_URL`, a `postgresql://` URI or libpq's `keyword=value` pairs,
  which what `lanes new` writes passes to `Postgres.Client.fromEnv`; for what it leaves out,
  libpq's variables (`PGHOST`, `PGPORT`, `PGUSER`, `PGPASSWORD`, `PGDATABASE`, `PGSSLMODE`, …),
  then a deploy's (`LANES_DB_HOST`, `LANES_DB_PORT`, `LANES_DB_USER`, `LANES_DB_NAME`,
  `LANES_DB_PASSWORD_FILE`, `LANES_DB_CA`, `LANES_DB_PREPARED_MAX`), as `Lanes/Services/Postgres/README.md` says. Give the
  password as a file the platform mounts from its secret store (`LANES_DB_PASSWORD_FILE`), not in
  the URL or a variable a process listing shows. TLS is verified to the host's name unless the
  host is this machine.
- **Where to listen, origin, and how to stop**: `LANES_HOST` (`0.0.0.0` in a container),
  `LANES_ORIGIN` (the public origin for same-origin CSRF checks, e.g. `https://example.com` —
  required when `port` is `0`, and needed whenever `LANES_HOST=0.0.0.0` or behind a load balancer
  so CSRF checks do not compare against `http://0.0.0.0:<port>`), `LANES_IDLE_MS`, and `LANES_DRAIN_MS`, how long SIGTERM waits for the requests in
  flight.
- **Secrets of the application** (a key that signs cookies, a pepper), the same for every
  instance: from the secret store, as a file. A key made by one instance at its start would be
  another instance's stranger.

## Cores, processes and connections to PostgreSQL

- **On the loops** (every application `Http.serve` serves), one process uses the
  CPUs it is given: a loop a core (`ServerConfig.cores`, or every CPU when `0`), each pinned to
  one CPU. Give two processes on one machine different CPUs (`taskset`, or a container's CPU set).
- **SQLite** is served on the loops, each attempt on one of the server's offload threads
  (`ServerConfig.offloadThreads`; at `0`, the default, started as needed up to `max 4 cores`).
- The process says how many loops on standard error at its start: `lanes: serving on 8 loops`.
- **Connections**: a `Postgres.Database` opens at most `Pool.Config.max` connections (10 by
  default), split once at start, with no connection moving between holders afterwards:
  - The database's runner holds `Database.Config.runner_max` (1 by default). It is one `Loop`
    thread started by `Postgres.Database.open`, used by migrations, the live poller, jobs workers,
    and every `Db.Store.txn` and `Db.Store.query` called off the HTTP cores.
  - Each of `cores` HTTP loops holds `(max - runner_max) / cores`, and the first
    `(max - runner_max) % cores` loops one more (`Postgres.coreSlice`, adding up to `max` by
    `Postgres.slices_sum`).
  - `Database.open` refuses a `runner_max` of 0 or above `max`, and the server refuses to start
    when `max < runner_max + cores`, saying so (`Postgres.sliceProblem`). So `max` must be at least
    `runner_max + cores`: 10 serves at most 9 loops.
  - What `lanes new` writes (`App.run` with `Postgres.App.store`) serves a loop on every CPU
    the process may use (`Cores.count`: on Linux its affinity mask, not a CPU quota) and opens
    the pool with `max` raised to `1 + cores` when 10 is too few (`Postgres.fitMax`). On a large
    host, that many connections per process count against `max_connections`: give the process
    fewer CPUs (`taskset`, `docker run --cpuset-cpus`), or fewer cores (below).
  - A loop whose slice is busy makes a call wait for it (`waiting_max / cores` calls at most,
    each for `checkout_ms`), even while another loop has a connection idle.
  - Keep `processes × Pool.Config.max` under PostgreSQL's `max_connections` (100 by default),
    with room for whatever else connects.
- **An application on `App.run`** sets its server's bounds in `App.Config.server`, starting from
  `App.serverConfig` (which turns on `/readyz`, `/healthz`, `/metrics` and the access log), and
  its pool in `Postgres.App.store`. The environment still sets `host` and `idle_ms`, and the
  arguments the port:

  ```lean
  App.run
    { name := "shop", schema := ShopDb.schema, spec, router := Web.router
      stores := [Postgres.App.store (pool := { max := 20, waiting_max := 200 })]
      server := { App.serverConfig with
        cores := 4, gate := { pending_max := 2048 }, offload_max := 128 } }
    args
  ```

- PostgreSQL is reached directly on the loops in the clear or with TLS, at an address or a name
  (refreshed every `Client.Config.resolve_ms` off the loops, sharing one resolver thread per host),
  including multi-host failover and `targetSessionAttrs`.

`bench/README.md` has what one process serves on each, against Go, with the machine and the
settings measured.

## A pooler in transaction mode needs `LANES_DB_PREPARED_MAX=0`

A connection keeps each of the typed store's statements parsed on its PostgreSQL session, under
a name (`Lanes/Services/Postgres/README.md`). A pooler in transaction mode gives each
transaction whichever backend is free, so the session a name was parsed on is not the one the
next transaction runs on.

- **PgBouncer in transaction mode without `max_prepared_statements`, and RDS Proxy without
  pinning**: set `LANES_DB_PREPARED_MAX=0`. Every statement is then parsed at its use.
- **PgBouncer 1.21 or later with `max_prepared_statements` above 0, session mode, or no
  pooler**: leave it unset. PgBouncer then follows the names itself.
- **Left unset behind a pooler that does not follow names**: no wrong answer. A name is a
  digest of its text, so a backend that holds the name holds that text. A backend that lacks
  it answers `26000`; the attempt is tried again on a new connection, and each such miss costs
  one attempt and one connection.
- **`ALTER TABLE … ALTER COLUMN … TYPE` under running instances**: a connection that held a
  statement over the column is answered `0A000` once, closes, and the attempt is tried again.

Not measured: Lanes behind a pooler.

## Migrations, at the start

Migrations are structured `Db.Migration` definitions (such as `Db.Migration.ofSchema` for Day-1
tables and indexes) or plain SQL files in `migrations/` (`<Schema>.postgresDdl`), applied in the
order of their names. At its start every instance runs `Postgres.Database.prepareSchema`, which:

1. runs the migrations that the table `lanes_migrations` does not record, in one transaction
   under an advisory lock, and records each with the SHA-256 of its text: instances started at
   once run each migration once, and a migration that fails leaves nothing of the run;
2. compares the tables the application declares (`lanes_data schema`) with the database's
   catalog: columns, types, nullability, text's collation, primary keys, and declared secondary
   and unique indexes;
3. compares the sequence its ids come from, if it declares one (`Postgres.Sql.Sequence`), with
   the catalog: it is there, its increment is its block, and it does not cycle.

On any difference the instance refuses to start and says what differs. So a deploy whose
migrations and code disagree fails at its first instance, before it serves a request on tables
its transactions were not written for. Give each application a database of its own:
`lanes_migrations` names migrations by file, for every application that shares it.

An application that calls `DbM.freshId` creates the sequence in a migration:
`CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;`. Each instance
takes 1024 ids in one round trip and gives them lazily to its calls (memoized per retry in
`Lanes/Db/CallFlow.lean`), so instances share no row for ids.

A migration that ran may not change. If the text of a recorded migration is not the text that
ran, by its SHA-256, every instance refuses to start, names the migration and runs nothing
(`Db.Migration.plan`): make the change a new migration. The text is compared byte for byte, so
a file whose line endings or whitespace changed is a changed migration. A `lanes_migrations` from before the
hash records each migration's hash at its next start.

A change to a table is a new migration and the same change to its declaration, deployed
together. A change the running instances cannot work with (a column renamed, dropped, made `NOT
NULL`) needs two deploys: one that adds and copies, and one, once no old instance runs, that
removes.

## Health

The server answers `ServerConfig.ops`'s paths: `/readyz` for the load balancer, which answers
`503` from SIGTERM on so that the balancer stops sending requests while those in flight finish,
`/healthz` for the platform's liveness check, and `/metrics` to this machine only. The access
log goes to stderr.

The metrics page shows which requests conflict in the database when the store counts its calls.
`App.run` counts them. A `main` of its own makes the counts with `Db.Counts.new`, passes them as
`Database.Config.counts`, and sets `RouterOptions.metrics := counts.metrics`. The page then holds,
for each kind:

- `lanes_store_calls_total`: calls begun.
- `lanes_store_attempts_total`: attempts, each a transaction.
- `lanes_store_conflicts_total`: attempts rolled back by a serialization failure, a deadlock or
  a unique violation.
- `lanes_store_calls_ended_total`: calls ended, by `outcome`. `conflict` is a call that failed
  at `attempts_max`.

`Counts.new` takes `kinds_max`, 32 by default. Calls of a kind past it are counted under
`other`.
