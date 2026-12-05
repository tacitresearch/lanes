# Deploying an application

A Lanes application is a stateless process: one binary, no disk of its own, its data in
PostgreSQL. It is deployed as any stateless container is: several instances behind a load
balancer, replaced, scaled or restarted at any moment. This page is what is particular to Lanes.
What `lanes new` writes (`examples/counter`) follows it; so does `examples/rookery`.

## The rule for several instances

Process memory is a cache. A restart wipes in-memory state, and another instance has memory of
its own.
So anything that must outlive the process, or that the instances must agree on, lives in the
database: a count, a session, a failed log-in, an idempotency key, a job, an effect still to
perform. Each request does what it does to it in one pure transaction, which the store runs at
`SERIALIZABLE`, so requests served by different instances
at once still take effect in some serial order. What a process may keep in memory is what is safe
to lose and to differ between instances: a cache, a connection, a live watch, a request in
progress.

Each instance may run a worker of the same jobs table (`Lanes/Db/Worker.lean`). A job is leased
to one worker at a time (`Queue.claim_stale`), and each worker claims a part of the jobs due
that its own salt names, so the workers seldom claim the same job. A worker records the answers
of a round in one transaction, and keeps them until it commits.

An attempt's idempotency key is the name the worker's adapter is given, the job's id and the
run's number, with colons: `outbox:7:0` (`Jobs.Run.key`). A release that changes the name, or
the key's form, sends a new key for a job whose attempt was not yet answered, and a receiver
may then take it twice.

`Jobs.http` puts its key in the header in place of any the call carries, unless `named` gives
the application's own key, which is sent as it is at a job's first run and with `:` and the
run's number at a later one.

## Live features reach every instance through the store

What a page on another instance must see goes through the database, never from instance to instance.

- **Live routes.** A page that shows a query stays current on a live route (`docs/LIVE.md`).
  Each write to a table a live query may read announces its changes, which every instance hears
  and tells the pages whose last read they touch. The page fetches the route again, through the
  same handler and session check. Nothing is pushed but "may have changed".
- **Order.** Rows that readers must see in one order, such as a room's lines, go in a sequenced
  table (`Db.Sequenced`). A writer stages its row under its call's order, sharing no row with
  another writer, and `Sequencer.start` (`Lanes/Web/IO/Sequencer.lean`) numbers committed rows
  one after another, woken by a hint and every `wake_ms`:
  - On PostgreSQL, the staged table carries a rule, and each instance listens on a session of
    its own (`Postgres.Listen`), as `examples/chat/migrations/0001_lines.sql` and
    `examples/chat/Main.lean` do:

    ```sql
    CREATE RULE lines_staged_notify AS ON INSERT TO lines_staged DO ALSO NOTIFY lines_staged;
    ```

  - On the store in memory, `Database.written` hints it after each call that commits and is not
    a query.
  - At least one instance runs a sequencer, or nothing is numbered.
- **Example.** `examples/chat` does both: a line said is staged, numbered by the sequencer, and
  the commit that numbers it tells every page showing the room. `examples/rookery`'s timeline is
  a live route over posts and follows.
- **Cost.** Each write to a live table inserts one row into `lanes_announced` before `COMMIT`
  (polled by each instance every `Reader.Config.poll_ms`, with no `NOTIFY` lock serialization);
  a write to a sequenced table's staged table sends one `NOTIFY` by its rule.
  A page told refetches its route: one query. Sequencers of several instances take turns at the
  table's last number, and all but one find nothing or are tried again.

## Live routes need one key on every instance

A live route's token is encrypted and authenticated with `Auth.box` by the instance that answered
the route and decrypted by whichever instance takes the stream (`docs/LIVE.md`).

- `App.Store.live.keys` comes from the secret store, the same on every instance, like a cookie's
  key.
- To rotate, put the new key first under a new id, and keep the old one after it under its own
  id for a day (`Live.Options.token_s`): a token names the id of the key that encrypted it.
- A stream's URL holds its tokens, up to 8 KB. A proxy in front needs a request line at least
  that long (nginx's default `large_client_header_buffers` is 8 KB), and should keep the query
  of `/_lanes/live` out of its access log: while `Auth.box` keeps the payload (route, version,
  and read spans) encrypted, public-route tokens remain bearer credentials until they expire
  (`docs/LIVE.md`).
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
server ← Http.serve (.router started router)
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
reader of the environment (`Lanes/Outside/Environment.lean`). A variable that is not valid, or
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
  so CSRF checks do not compare against `http://0.0.0.0:<port>`), `LANES_MIGRATIONS` (`migrations`
  by default), `LANES_IDLE_MS`, and `LANES_DRAIN_MS`, how long SIGTERM waits for the requests in
  flight.
- **Secrets of the application** (a key that signs cookies, a pepper), the same for every
  instance: from the secret store, as a file. A key made by one instance at its start would be
  another instance's stranger.

## Cores, processes and connections to PostgreSQL

- **On the loops** (every application `Http.serve` serves), one process uses the
  CPUs it is given: a loop a core, at most as many loops as the pool has connections
  (`Pool.Config.max`, 10 by default), each pinned to one CPU. Give two processes on one machine
  different CPUs (`taskset`, or a container's CPU set).
- **SQLite** is served on the loops, each attempt on one of the server's offload threads
  (`ServerConfig.offloadThreads`, 1 by default): give it as many as queries should run at once.
- The process says which on standard error at its start: `lanes: serving on 8 loops`, and if
  the store's calls run on offload threads, why.
- **Connections**: a `Postgres.Database` keeps two pools when serving on per-core loops alongside
  task-based callers: the per-core loop pools (`Lanes/Services/Postgres/IO/Core.lean`, totaling up
  to `Pool.Config.max` connections across the cores) and the shared task-based `Postgres.Pool`
  (`Lanes/Services/Postgres/IO/Db.lean`, up to `Pool.Config.max` connections, used by live-route
  polling, jobs workers, sequencers, `EdgeRoute`s, and offloaded stores), plus one dedicated
  connection per `Postgres.Listen` session (e.g. for `Db.Sequenced` `NOTIFY`). Each process can
  therefore open up to `2 × Pool.Config.max + listeners` connections; keep
  `processes × (2 × Pool.Config.max + listeners)` under PostgreSQL's `max_connections` (100 by
  default), with room for whatever else connects. With the default `max` of 10, a process using
  both pools can open up to 20 connections (plus listeners), so 8 processes can open 160.
- PostgreSQL is reached in the clear or with TLS, at an address or a name, which is looked up
  again every `Client.Config.resolve_ms` off the loops (sharing one resolver thread per host
  across the cores). With several hosts or `targetSessionAttrs`, each call runs on an offload
  thread, and the server starts at least `offload_max` of them (64 by default).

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

Migrations are plain SQL files in `migrations/`, applied in the order of their names. At its
start every instance runs `Postgres.Typed.prepare`, which:

1. runs the migrations that the table `lanes_migrations` does not record, in one transaction
   under an advisory lock, and records each with the SHA-256 of its text: instances started at
   once run each migration once, and a migration that fails leaves nothing of the run;
2. compares the tables the application declares (`lanes_data … table …`) with the database's
   catalog: columns, types, nullability, text's collation, primary keys, and declared secondary
   and unique indexes;
3. compares the sequence its ids come from, if it declares one (`Postgres.Sql.Sequence`), with
   the catalog: it is there, its increment is its block, and it does not cycle.

On any difference the instance refuses to start and says what differs. So a deploy whose
migrations and code disagree fails at its first instance, before it serves a request on tables
its transactions were not written for. Give each application a database of its own:
`lanes_migrations` names migrations by file, for every application that shares it.

An application whose handler asks for ids (`Handler.ids`) creates the sequence in a migration:
`CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;`. Each instance
takes 1024 ids in one round trip and gives them to its calls, so instances share no row for ids.
It holds what is left of as many blocks as its pool has connections, and its calls take from
them in turn (`Lanes/Db/Ids.lean`).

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
Make the counts with `Db.Counts.new` and give them to `Postgres.Database` as `counts`:
`Http.App.router` adds them to the metrics page. The program's `kind` names each request,
with a name of the application's and never the request's data. The page then holds,
for each kind:

- `lanes_store_calls_total`: calls begun.
- `lanes_store_attempts_total`: attempts, each a transaction.
- `lanes_store_conflicts_total`: attempts rolled back by a serialization failure, a deadlock or
  a unique violation.
- `lanes_store_calls_ended_total`: calls ended, by `outcome`. `conflict` is a call that failed
  at `attempts_max`.

`Counts.new` takes `kinds_max`, 32 by default. Calls of a kind past it are counted under
`other`.
