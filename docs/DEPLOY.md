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
run's number at a later one. Before keys named runs it kept a key the call carried.

### Moving to keys that name runs

Keys used to be of the job's id alone (`outbox-7`, Stripe's `shop:7`); they are now
`outbox:7:0` and `shop:7:0`.

- A jobs table needs the column `runs`, and an application refuses to start without it
  (`Postgres.Typed.prepare`). A second migration adds it, as the examples' do
  (`examples/reminders/migrations/0002_runs.sql`), with `Jobs.Queue.addRuns` as its function and
  `Jobs.Queue.addRuns_keeps` for its obligation. Its `ADD COLUMN IF NOT EXISTS` also serves a
  database whose first migration was edited to declare `runs` and then ran: that edit is
  recorded without a hash, so its first start records the hash of today's text, unchecked.
- A database that a build from between the hash check and the second migration started has the
  hash of the edited first migration, and every instance refuses to start, naming it. Forget that
  hash, so that the next start records today's: `UPDATE lanes_migrations SET sha256 = NULL WHERE
  name = '0001_shop.sql'` (or the application's first migration's name).
- 0 is right for every row: a job's next attempt is then of run 0, under a key of two colons,
  which no old key (a prefix with fewer than two colons and the id, or `name:id`) equals.
- Deploy with no attempt in flight and no one-shot job pending: an old key not yet answered is
  sent again under the new form, and a receiver may take it twice. A job with a schedule stays
  pending, so it cannot wait for the table to empty.
- A schedule whose calls carry a key `k` the application names (`named`) sends `k` as it is at
  its first run after the move. Every earlier run carried `k` under the old `Call.keyed`, so a
  receiver that still holds `k` answers that run as a repeat, and it takes no effect.

## Live features reach every instance through the store

An event that a connection on another instance must see goes through the database, never from
actor to actor.

- **Write.** The request's transaction writes the event to a feed (`Feed.publish`,
  `Lanes/Db/Feed.lean`), numbered after the last, so the event exists exactly when what caused
  it does.
- **Learn.** Each instance runs one hub over the feed (`Fanout.start`,
  `Lanes/Web/IO/Fanout.lean`), whose program is the application's handler beside the feed's
  reads, with the feed's reads among its queries (`Jobs.beside app feed.handler`,
  `Jobs.besideQueries`, `Fanout.reads`). The hub reads the events after the last it has, in
  batches of `batch_max`, when it is hinted or woken:
  - On PostgreSQL, the feed's table carries a rule, and each instance listens on a session of
    its own (`Postgres.Listen`):

    ```sql
    CREATE TABLE events (seq bigint NOT NULL PRIMARY KEY, body text COLLATE "C" NOT NULL);
    CREATE RULE events_notify AS ON INSERT TO events DO ALSO NOTIFY events;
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
- **Cost.** Every instance reads every event. Writers of one feed take turns at its last row,
  so a feed is for events that are few, such as a room's lines: publishing each write of a hot
  table to a feed serializes those writes (issue #585). Latency is a commit and a wake.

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
  CPUs: 2 here, for a container of 2 CPUs ("One process for every 2 cores" below).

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

## A handler's application uses its cores in one process

An application whose logic is a handler, served by `Http.serveProgram` on `Postgres.Database`, runs on loops: one
thread a core, each with its own connections from clients and to PostgreSQL
(`ServerConfig.cores`).

- PostgreSQL is reached in the clear or with TLS, at an address or a name. A name is looked up
  as each loop starts, and again every `Client.Config.resolve_ms` (30 s by default) on a thread
  of its own. A lookup that fails keeps the address found before; while none was found, every
  call fails.
- A deployment whose PostgreSQL has several hosts or `targetSessionAttrs` runs on tasks. A
  server with TLS, with `arrive` or with streams is served on loops. A stream's head, pieces and
  pulls do not pass through `arrive` or the operators' counts and access log, as on tasks. A stream holds one part at
  most for a client that reads slowly, and closes when its client has taken nothing for
  `write_ms`, so the client reconnects with `Last-Event-ID`. The next section applies to it.
- The process says which on standard error at its start: `lanes: serving on 8 loops`, or
  `lanes: serving on tasks, the relay on a runtime:` and why.
- The loops are as many as the CPUs the process may use, and at most as many as the pool has
  connections (`Pool.Config.max`, 10 by default). Each loop has an equal share of the pool, of
  `waiting_max` and of the gate's `maxPending`.
- One more thread accepts. It gives a connection to the loop that holds the fewest, and closes
  it when the loops hold `connections_max` between them.
- Each thread pins itself to one of the process's CPUs, the first loop to the first. Give two
  processes on one machine different CPUs (`taskset`, or a container's CPU set).
- Measured on 32 cores (`bench/README.md`, "On loops one process serves what Go serves, on
  fewer cores"): 122,933 database reads a second on 11 cores at 256 connections, where Go
  serves 130,396 on 25, and 32,024 writes, where Go serves 32,552.

## One process for every 2 cores, for an application on tasks

Run one process for every 2 cores of the machine. Pin each to its 2 cores (`taskset`, or a
container's CPU set), give it `LEAN_NUM_THREADS=2`, and spread connections evenly over the
processes. A process holds no state, so the processes of one machine are instances like any
others.

Lean starts one worker thread for each core of the machine unless `LEAN_NUM_THREADS` is set,
whatever CPUs the process is given. Every task goes through one lock, and every socket is on
one event-loop thread, so one process does not use a large machine.

### What the figures were measured on

`bench/README.md`, "Sixteen processes of 2 threads serve the most on 32 cores", has the run: a
c7a.16xlarge, the server on 32 cores, 2026-11-29. The application is `bench/LanesDb.lean`. It
differs from what `lanes new` writes:

| Setting | Measured | What `lanes new` writes |
| --- | --- | --- |
| `ServerConfig.ioThreads` | 0 | 4, the default |
| `Pool.Config.max` | 4 a process, 64 over 16 | 10 a process, the default |
| `Pool.Config.waiting_max` | 1,024 | 100, the default |
| The store's `queries` and `counts` | none | both |
| Access log, request ids, `/metrics` | off | on |

- Each process was reached on its own port. A balancer in front of them is not measured.
- PostgreSQL was on the same machine, on 16 cores of its own, over loopback without TLS.
- A generated app as `lanes new` writes it is not measured.

### What a generated app sets to run as measured

- In `Main.lean`, add `ioThreads := 0` to `server : Http.ServerConfig`. With the default, each
  process runs 4 threads for its connections beside its 2 worker threads.
- In `<Name>/Web.lean`, give `Postgres.Pool.new` its bounds:
  `Postgres.Pool.new postgres { max := 4, waiting_max := 1024 }`. `max` is the measurement's 64
  connections over 16 processes.
- In the environment, `LEAN_NUM_THREADS=2`, as the image above sets it.

### Connections to PostgreSQL

A process opens at most `Pool.Config.max` connections (`Lanes/Lib/Pool.lean`), so the processes
of a deployment open at most their number times `max`. PostgreSQL refuses a connection past its
`max_connections`, 100 by default.

- With the default `max` of 10, 16 processes open up to 160 connections, 60 more than
  PostgreSQL's default allows.
- With `max := 4`, 16 processes open up to 64.
- Keep processes × `max` under `max_connections`, with room for whatever else connects: every
  instance of every machine counts.
- 16 pools of 4 served as many writes as Go with one pool of 64.

### The figures

- 16 processes of 2 threads serve 113,378 to 120,047 database reads a second. Go serves 124,685
  to 134,283.
- One process serves 3,172 to 7,690 reads a second with 32 threads and 3,303 to 10,392 with 8.
- Eight processes of 4 threads serve 94,628 to 102,177 reads. A process of 4 or 8 cores serves
  at most 13,849 reads a second.
- One process alone on a machine: set `LEAN_NUM_THREADS` to 8, or to the machine's cores if it
  has fewer. At 64 connections it serves 10,392 reads a second with 8 threads and 6,696 with
  32. At 256 connections it serves 5,814 with 8 and 7,690 with 32.
- Keep a process under about 64 connections. One process serves 30,132 hello-world requests a
  second at 64 connections and 2,986 at 1,024.
- Allow 100 MB a process. A process of 2 threads peaked at 18 to 22 MB with 4 connections and at
  85 MB with 64.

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
a file whose line endings or whitespace changed is a changed migration. A `lanes_migrations`
from before the hash was recorded gets the column at the first start, which needs the role that
owns the table; later starts need only to read and write it. Each migration recorded without a
hash, there or by an instance of the earlier version still running, is recorded with the hash
of its file's text at the next start, unchecked. A recorded migration with no file keeps no
hash.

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
`Http.serveProgram` adds them to the metrics page. The program's `kind` names each request,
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
