# Deploying an application

A Lanes application is a stateless process: one binary, no disk of its own, its data in
PostgreSQL. It is deployed as any stateless container is: several instances behind a load
balancer, replaced, scaled or restarted at any moment. This page is what is particular to Lanes.
What `lanes new` writes (`examples/counter`) follows it; so does `examples/rookery`.

## The rule for several instances

An actor's state is a cache of its process. A restart puts every actor back at its initial
state, and another instance has actors of its own.
So anything that must outlive the process, or that the instances must agree on, lives in the
database: a count, a session, a failed log-in, an idempotency key, a job, an effect still to
perform. Each request does what it does to it in one pure transaction, which the store runs at
`SERIALIZABLE`, so requests served by different instances
at once still take effect in some serial order. What an actor may keep is what is safe to lose
and to differ between instances: a cache, a connection, a request in progress.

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

An event that a connection on another instance must see goes through the database, never from
actor to actor.

- **Write.** The request's transaction writes the event to the feed's staged table, under a
  fresh id of its own (`Feed.publish`, `Lanes/Db/Feed.lean`), so the event exists exactly when
  what caused it does, and writers share no row.
- **Number.** Each instance's fan-out numbers what was staged, after the last event, in a
  transaction of its own (`Feed.sequence`, run by `Fanout.sequencer` when the fan-out is hinted
  or woken), a batch a turn. Only sequencers take turns at the feed's last row, at most one an
  instance. At least one instance runs a fan-out, or nothing is numbered.
- **Learn.** Each instance runs one hub over the feed (`Fanout.start`,
  `Lanes/Web/IO/Fanout.lean`), whose program is the application's handler beside the feed's
  calls, with the feed's reads among its queries (`Jobs.beside app feed.handler`,
  `Jobs.besideQueries`, `Fanout.reads`). The hub reads the events after the last it has, in
  batches of `batch_max`, when it is hinted or woken:
  - On PostgreSQL, the feed's two tables carry a rule each, and each instance listens on a
    session of its own (`Postgres.Listen`):

    ```sql
    CREATE TABLE events (seq bigint NOT NULL PRIMARY KEY, id bigint NOT NULL, body text COLLATE "C" NOT NULL);
    CREATE TABLE events_staged (id bigint NOT NULL PRIMARY KEY, body text COLLATE "C" NOT NULL);
    CREATE RULE events_notify AS ON INSERT TO events DO ALSO NOTIFY events;
    CREATE RULE events_staged_notify AS ON INSERT TO events_staged DO ALSO NOTIFY events;
    ```

  - On the store in memory, `Database.written` hints it after each call that commits and is
    not a query; the application hands `db.written.wait` to `Fanout.start`.
  - Either way, a timer (`wake_ms`) wakes it too: a notification is a hint, and the rows are
    the truth.
- **Deliver.** The hub hands each event to the instance's connections through a `Delivery`
  the application gives. A client that connects again with the last sequence it has is given
  what it lacks from the rows. A connection that cannot keep up past `queue_max` is closed, and
  a client more than `replay_max` behind is told to start again from the present. A `Delivery`
  for streams of events and WebSockets, with `Last-Event-ID` as the last sequence, is not
  provided yet (issue #543).
- **Example.** `examples/chat` runs its room this way. A line said is written to the feed. A
  member that joins is connected to the hub from the feed's head, read for it. The hub hands each
  line back to the room through the input `onStart` gives (`Http.App.actors`), and the room sends
  it to the member's socket.
- **Cost.** Every instance reads every event. Writers insert into one table, so at
  `SERIALIZABLE` two whose ids fall on one page of its index may conflict, and the store tries one
  again, as for any table. Events written at once are numbered in the order of their ids, which
  is not the order they committed in. Each write wakes every instance's sequencer, and all but
  one find nothing or are tried again. Latency, with no backlog, is two commits and two wakes.

## Live routes need one key on every instance

A live route's token is signed by the instance that answered the route and verified by whichever
instance takes the stream (`docs/LIVE.md`).

- `App.Store.live.keys` comes from the secret store, the same on every instance, like a cookie's
  key.
- To rotate, put the new key first under a new id, and keep the old one after it under its own
  id for a day (`Live.Options.token_s`): a token names the id of the key that signed it.
- A stream's URL holds its tokens, up to 8 KB. A proxy in front needs a request line at least
  that long (nginx's default `large_client_header_buffers` is 8 KB), and should keep the query
  of `/_lanes/live` out of its access log: a token reveals what its route read (`docs/LIVE.md`).
- On PostgreSQL each instance listens on a session of its own outside the pool, and each write to
  a live table sends one `NOTIFY` before `COMMIT`, which takes a lock that serializes the commits
  that notify.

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
server ← serve sys bridge
  { host := "0.0.0.0", port := 443,
    tls := some { cert := "/etc/myapp/tls/fullchain.pem", key := "/etc/myapp/tls/privkey.pem" } }
```

- **The certificate**: from an ACME client (certbot, lego) or the platform's secret store. Give
  the chain with the server's certificate first (Let's Encrypt's `fullchain.pem`). Mount the key
  readable by the application's user only; Lanes reads it once at the start and at each reload,
  and never writes it anywhere.
- **Renewal**: certificates last 60 to 90 days. `Server.stopOnSignal` reads the files again on
  SIGHUP, so the ACME client's deploy hook sends `kill -HUP` to the process
  (`certbot renew --deploy-hook 'pkill -HUP myapp'`); a program that does not wait in
  `stopOnSignal` calls `Server.reloadTls`. Open connections keep the certificate they began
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
- **Where to listen and how to stop**: `LANES_HOST` (`0.0.0.0` in a container), `LANES_IDLE_MS`,
  and `LANES_DRAIN_MS`, how long SIGTERM waits for the requests in flight.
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
- **Connections**: every process opens at most `Pool.Config.max` connections, so keep processes
  × `max` under PostgreSQL's `max_connections` (100 by default), with room for whatever else
  connects. With the default of 10, 16 processes would open 160.
- PostgreSQL is reached in the clear or with TLS, at an address or a name, which is looked up
  again every `Client.Config.resolve_ms` off the loops. With several hosts or
  `targetSessionAttrs`, each call runs on an offload thread, and the server starts at least
  `offload_max` of them (64 by default).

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
   catalog: columns, types, nullability, text's collation and primary keys;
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
`Http.App.store` adds them to the metrics page. The program's `kind` names each request,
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

## Traces, metrics and logs to an OpenTelemetry collector

Set `OTEL_EXPORTER_OTLP_ENDPOINT` to a collector's origin, `http://host:4318`, and the server
exports OTLP/HTTP in Protocol Buffers there: a span for each request, the metrics page's counts
every `Otel.Config.metrics_ms`, and the log lines of `Exporter.sink`. Unset, nothing is
exported and no thread runs.

- `Otel.reader` reads it with `OTEL_SERVICE_NAME`, `OTEL_RESOURCE_ATTRIBUTES` and
  `OTEL_EXPORTER_OTLP_HEADERS`, a collector's key, which is a secret. `main` serves inside
  `Otel.Exporter.withConfig`, which stops the exporter however serving ends, and gives
  `exporter.telemetry` to `OpsConfig.telemetry`.
- A request's span continues the trace of the client's `traceparent`, or starts one. The request
  handed on carries a `traceparent` naming the server's span; `Exporter.call` makes a call out as
  its child and records the client's span.
- A store's call is a span, a child of its request's. A job is one too when its work holds the
  `traceparent` of the request that wrote it and `Db.Worker.start` is given `telemetry` and the
  function that reads it (`trace`); its attempt is then a child of the request's span.
- The queues are bounded (`Otlp.Batch.Limits`): spans and log records past them are dropped and
  counted (`Exporter.dropped`), and no request waits for an export.
