# Deploying an application

Every Lanes application compiles to a single native binary linking only libc (OpenSSL is statically
bundled with Lean's toolchain), or exports static files at build time. How you deploy depends on
which shape you built (`README.md`, "Shapes & examples"):

| Shape | Runtime topology | State & required config |
| :--- | :--- | :--- |
| **Static site export** (`examples/site --export`) | Build step only — upload output directory to any CDN or object store | No running server or database |
| **Stateless API, S3/Redis service, or session-cookie site** (`App.Writes.unit`, `Db.Choice.none`) | 1+ stateless or scale-to-zero containers behind a load balancer or direct TLS | No `DATABASE_URL` and no `--memory`; optional `Lanes.Services.{S3,Redis,Oidc}` / upstream HTTP credentials; share cookie signing/AEAD keys across replicas if using `Auth.sign` / `Auth.box` |
| **Single-host SQLite service** (`Lanes.Services.Sqlite`) | Single container or VM with a mounted local disk (never NFS/SMB) | `DATABASE_URL=sqlite:/data/app.db`; queries run on the server's offload thread pool |
| **Multi-replica PostgreSQL API or web app** (`Lanes.Services.Postgres`) | 1+ stateless (or scale-to-zero) replicas behind a load balancer sharing PostgreSQL | `DATABASE_URL` / `PG*` / `LANES_DB_*` (`SERIALIZABLE`); add `LANES_ORIGIN` for browser CSRF routes and `LANES_LIVE_KEY` for `live table` SSE routes |
| **Background workers & admin CLIs** (`examples/payments`) | Dedicated `--worker-only` containers (`App.Args.parse`: no route of the router and no live updates, so neither `LANES_ORIGIN` nor `LANES_LIVE_KEY`; no public ingress) or one-shot `cli` commands (`App.Config.cli`, on a sealed `App.withStore` handle) | Same database env vars as the API; workers coordinate via row leases and expose `/healthz`, `/readyz`, and `/metrics` internally |

Across every running shape, **process memory is only for state you can lose** (caches, socket state,
rate-limit buckets, open SSE handles): restarts wipe RAM, and anything durable or shared across
replicas lives in the database (`SERIALIZABLE`) or encrypted client cookies.

## Supported platforms

- **Linux and macOS** are the supported development and production platforms (full pure,
  PostgreSQL, SQLite, TLS, and Redis suites run in CI). Deploy production services on Linux
  containers.
- **Windows:** Native Windows is not supported; run Lanes inside **WSL2** (Linux).

## Container image

`lake exe lanes new` writes the image's `Dockerfile` (`LanesCli/templates/app/Dockerfile.tmpl`;
`examples/counter/Dockerfile` is it filled in) and a `.dockerignore` that keeps `.lake` out of the
build context, along with local SQLite files and `.env`. Build it from the app's directory once
`lake build` has written `lake-manifest.json`, which pins the commit of Lanes the image builds. It
assumes a `lakefile.toml` that requires Lanes by `git`: an app that requires it by a `path` outside
its directory, as `examples/counter` does, has no Lanes in the build context.

- **Layers:** the builder installs the toolchain `lean-toolchain` names, then copies `lakefile.toml`
  and `lake-manifest.json` and builds the Lanes libraries the app links (`import Lanes` and the
  PostgreSQL and SQLite stores), and only then copies the app's sources and builds its binary. A
  change to a source file builds the app again, not Lanes; a change to `lean-toolchain`,
  `lakefile.toml` or `lake-manifest.json` builds both.
- **Runtime:** `debian:bookworm-slim` with the binary, run as the user `app`, listening on
  `0.0.0.0:8080`, with a `HEALTHCHECK` on `/healthz`.
- **Store:** the image names none, and an app with a store refuses to start without one (a
  store-less app picks `Db.Choice.none`; see "Configuration, from the environment" below). Give
  `DATABASE_URL` (`postgresql://...`, or `sqlite:/var/lib/<name>/<name>.db` with a named volume
  at `/var/lib/<name>`, a directory the user `app` owns; a bind-mounted directory keeps its host
  owner, so make it writable by `app`), or append `--memory` to `docker run` for a trial whose
  data ends with the container.
- `ca-certificates` provides the root bundle for outbound TLS to PostgreSQL, S3, OIDC, or webhooks
  (`Tls.Trust.system`).
- **`LEAN_NUM_THREADS`:** Lean defaults to the host machine's physical core count rather than the
  container's cgroup CPU quota; set it to match the container's allocated CPUs (the image sets
  `2`; see "Cores, processes and connections to PostgreSQL" below).
- **`LANES_ORIGIN` (browser/cookie routes behind a proxy):** The image sets
  `http://localhost:8080`; set `LANES_ORIGIN` to the public origin (e.g. `https://example.com`)
  whenever `LANES_HOST=0.0.0.0` or TLS terminates upstream; otherwise
  `App.run` defaults its same-origin CSRF check to `http://<LANES_HOST>:<port>`
  (`http://127.0.0.1:8080` unless set; a wildcard host is read as `localhost`) and rejects browser
  `POST`s from any other origin, the public one or `http://localhost:8080` on a `127.0.0.1` host,
  with `403`. The runner resolves the listener, public origin and store before opening it.
  An application that needs those inputs for OAuth redirects or signing keys can set
  `App.Config.prepare`. It receives the actual store choice and the resolved origin
  (none on a worker). Its `App.Preparation` selects the acquisition, builds the
  router and call adapter from the result, and releases the resource after closing
  the store. Before closing that store, `App.run` stops the server and its workers
  even if the startup announcement or `App.Config.waitForStop` callback throws.
  See `examples/shelf` and `examples/rookery`.
  CLI commands skip HTTP preparation. Pure bearer-token APIs (`defaultPolicy := some .api`), store-less read-only sites, and
  `--worker-only` containers do not use browser CSRF checks.

## Configuration, from the environment

`Environment.Reader` (`Lanes/Lib/Environment.lean`) parses and validates environment variables once
at startup, reporting every missing or malformed variable together without printing secret values
(`Environment.describe` lists the variables and defaults). A program reads its environment once,
with one reader, through `Environment.load`: `App.run` does so with `App.envReader` unless
`App.Config.env` is given, and a `main` with settings of its own reads them with one reader that
includes `App.envReader uses` (`examples/payments/Shop/Config.lean`). `App.Uses` says what the app reads
beyond its server's settings: nothing (`.server`, no store), `DATABASE_URL` (`.store`), or that and
`LANES_LIVE_KEY` (`.live`, a table is live), so `--env-example` lists no variable the app ignores.
`App.run` refuses to start when the environment it is given was read for other `Uses` than its
`App.Config` is (`App.Config.uses`, `App.Config.checkEnv`).

- **What a value must be:** say it in the reader, not in hand-written checks after it. Where the
  application relies on a bound, read the value into a refined type with `Value.refine`, so the
  bound is in the type the domain receives (the limit in `examples/counter/Counter/Config.lean`,
  or a parse such as `Shop.Name.of?` in `examples/payments/Shop/Config.lean`). A `Rule` bounds a
  number that only the reader checks (`get "ROOKERY_LOCKOUT_S" 300 (rules := [.atLeast 1])`): it
  is printed, but the value read carries no proof of it. `distinct` refuses two secrets set to the
  same bytes (a signing key and a pepper) without showing either, and `pairOrNeither` reads two
  variables set together or not at all (an OAuth client's id and secret). Every problem is
  reported at once, and each rule is printed in `.env.example`.
- **`.env`:** `Environment.load` also reads a `.env` file in the working directory when there is
  one. A variable set in the process wins over the file's, even set to the empty text, which
  unsets it (`Dotenv.get_append`). At start a line on stderr says how many of the variables read
  came from the file and names any the file sets that the program does not read (a typo, or
  libpq's `PG*`, see below); no value is ever logged. The file is bounded (64 KiB, lines of
  4 KiB; `Environment.DotenvFile`), and a file too large, not a regular file, not UTF-8, or with a line that is not
  `NAME=value`, a comment or blank stops the start with the file's path and the line's number,
  never its text. Its grammar is in `Lanes/Lib/Dotenv.lean`: `KEY=value`, `export KEY=value`,
  `#` comments, single quotes (literal), double quotes (`\n`, `\"`, `\\`), and a comment after an
  unquoted value; nothing is interpolated, and a name set twice is refused.
- **`.env` in production:** the file is a convenience for development. Set production
  configuration in the process (the orchestrator's environment or secret store) and do not ship a
  `.env` in the image (the `lanes new` template's `.dockerignore` excludes it): a stray `.env` in
  the working directory is read for every variable the process does not set, and the line on
  stderr is the sign of it.
- **Only the reader's variables:** the file feeds what `Environment.load` reads. Lean cannot set a
  process variable, so what is read from the process directly is not taken from `.env`: libpq's
  `PG*` and `LANES_DB_*` variables (`Postgres.Client.fromEnv`; set `DATABASE_URL` instead), the
  AWS credential chain (`Environment.vars`), and `HTTPS_PROXY`/`NO_PROXY`.
- **`.env.example`:** `<app> --env-example` prints the variables its reader asks for, each with
  its doc text, whether it is required or secret, and its default, and ends without reading
  either source (`Dotenv.exampleFile`). Copy it to `.env` and fill it in. An application commits
  the printed file as `.env.example`, and `lake exe lanesReach --app <dir>` fails with
  `stale-env-example` when the committed file is not what the built binary prints. A reader that
  asks for a variable only under another's value lists it only under the values `describe` gives
  (none set).

- **Store selection (`Db.Choice.of`):**
  - *Store-less apps (`stores := []`, `App.Writes.unit`):* `App.run` selects `Db.Choice.none`
    automatically — neither `--memory` nor `DATABASE_URL` is passed.
  - *Store-backed apps:* Must select exactly one engine — `--memory` (ephemeral single-process
    trial, logged to stderr), `DATABASE_URL=sqlite:PATH` (or `sqlite::memory:`, requires importing
    `Lanes.Services.Sqlite`), or PostgreSQL (`DATABASE_URL=postgresql://...`, libpq `PG*` variables,
    or `LANES_DB_{HOST,PORT,USER,NAME,PASSWORD_FILE,CA,PREPARED_MAX}` via
    `Postgres.Client.fromEnv`). Passing neither or two fails closed at startup so a typo never falls
    back to an ephemeral store. Mount database passwords via `LANES_DB_PASSWORD_FILE` rather than
    process-visible URLs; outbound PostgreSQL TLS verifies hostnames automatically for non-loopback
    hosts (`Lanes/Services/Postgres/README.md`).
- **Arguments:** after the store's flag, `App.run` takes one argument, the port. It reads them
  before it opens the store: a port that is none, or an argument after the port, ends with `2`.
- **Listener & drain:** `LANES_HOST` (`0.0.0.0` in containers), `LANES_ORIGIN` (required when `port`
  is `0` or behind a reverse proxy for CSRF), `LANES_IDLE_MS`, and `LANES_DRAIN_MS` (how long
  `SIGTERM` waits for in-flight requests).
- **Shared secrets:** Mount cookie-signing keys, AEAD keys, or password peppers from your secret
  store identically on every replica. Read a signing key with `Environment.key` (required) or
  `Environment.key?` (optional): the key is the UTF-8 bytes of the variable's text and must be at
  least 32 bytes, so give 32 random bytes as text (`openssl rand -hex 32`). A shorter value is
  reported at start as shorter than 32 bytes, without being shown. A secret that is no signing
  key, such as a password pepper, is read the same way with `Environment.secretBytes` or
  `Environment.secretBytes?`. Where a key is optional because one process may serve
  alone, `App.keyOrFresh` makes one at start and says on stderr that what it signs ends at
  restart and differs between replicas (`examples/site`); `examples/rookery` refuses to start on
  SQLite or PostgreSQL without its key and its password pepper.

## TLS: at the load balancer, or in the application

- **Behind a load balancer or reverse proxy (recommended for multi-replica & live-SSE apps):**
  Terminate TLS and HTTP/2 at the load balancer (ALB, Cloudflare, nginx, Caddy) and forward HTTP/1.1
  over the private network (`ServerConfig.tls := none`).
- **Direct TLS in the binary (single host or TCP pass-through NLB):** Pass PEM certificate chain
  (`fullchain.pem`, server leaf first) and unencrypted private key (readable only by the app user)
  in `ServerConfig.tls`:

  ```lean
  App.run
    { Serve.app s with
      stores := [Postgres.App.store]
      server := { App.serverConfig with
        tls := some { cert := "/etc/myapp/tls/fullchain.pem", key := "/etc/myapp/tls/privkey.pem" } } }
    args
  ```

  `LANES_HOST` and the port argument still say where it listens (`LANES_HOST=0.0.0.0`, port
  `443`), and `LANES_ORIGIN` is its `https://` origin.

  - **Zero-downtime renewal:** `Running.stopOnSignal` reloads TLS files on `SIGHUP`
    (`certbot renew --deploy-hook 'pkill -HUP myapp'`), or call `Running.reloadTls` directly; active
    connections keep their existing session and failed reloads keep the previous certificate.
  - **Port 443 & scope:** Binding `443` requires `CAP_NET_BIND_SERVICE` (or port forwarding).
    Built-in TLS serves HTTP/1.1 with a single certificate (no HTTP/2, multi-cert SNI, OCSP
    stapling, mTLS, or port-80 redirect listener; plain HTTP sent to the TLS port closes
    immediately).

## Health & metrics

Every `App.run` server (including `--worker-only`) serves `ServerConfig.ops` ahead of the admission
gate and logs access lines to stderr:

- `/readyz` — returns `200`, switching to `503` immediately on `SIGTERM` so the load balancer drains
  traffic while in-flight requests finish.
- `/healthz` — process liveness probe.
- `/metrics` — answered to loopback (`127.0.0.1` / `::1`) only, and not to a request a proxy
  passed on (one with `X-Forwarded-For`, `Forwarded`, `X-Real-IP` or `Via`): a reverse proxy on
  the same host reaches the app from loopback for every client. A proxy that adds none of those
  headers (nginx's `proxy_pass` by default) must refuse the path itself, or set
  `metricsAccess := .token …`. When a store is attached, `App.run`
  wires `Db.Counts.new` (`kinds_max := 32`, overflow bucketed under `other`), exposing per-kind
  `lanes_store_calls_total`, `lanes_store_attempts_total`, `lanes_store_conflicts_total`, and
  `lanes_store_calls_ended_total` (by `outcome`, with `conflict` counting exhausted `attempts_max`).

---

### Thread and memory diagnostics

Each authorized scrape of a core server includes these gauges when the OS exposes them.

| Metric | Meaning |
|---|---|
| `lanes_process_threads`, `lanes_process_threads_peak` | OS threads now and highest count observed on a scrape since server start. Short spikes between scrapes can be missed. |
| `lanes_process_resident_memory_bytes`, `lanes_process_virtual_memory_bytes` | Resident memory and virtual address space, including reserved stacks. |
| `lanes_process_nproc_limit`, `lanes_process_address_space_limit_bytes`, `lanes_process_stack_limit_bytes` | Finite soft limits for the real user's processes, address space and main stack. |
| `lanes_cgroup_pids_current`, `lanes_cgroup_pids_limit` | Linux cgroup v2 task count and finite local limit, including other processes in the group. |
| `lanes_cgroup_memory_bytes`, `lanes_cgroup_memory_limit_bytes` | Current cgroup charge and finite local memory cap. Ancestors can impose tighter limits. |
| `lanes_http_offload_workers_active`, `lanes_http_offload_workers_idle`, `lanes_http_offload_workers_limit`, `lanes_http_offload_queued` | Workers outside the idle wait, workers waiting, configured pool cap and queued jobs. Rendering this page usually occupies one worker. |

The counter `lanes_http_offload_workers_created_total` counts actual starts in the shared HTTP
offload pool. It excludes core loops, database listeners and Lean scheduler workers. Compare its
growth with the OS thread count. Unavailable or unlimited values are omitted. The Linux adapter
reads procfs and the current unified cgroup under `/sys/fs/cgroup`. macOS reports process metrics.

Serving via `App.run` installs a process-wide C++ termination reporter before opening the store.
It writes a resource snapshot and, on glibc Linux and macOS, up to 48 native frames to stderr,
then calls the previous terminate handler. Diagnostics can be dropped if stderr fills or closes.
Use a regular file or nonblocking pipe. Linux can also reopen a blocking pipe through procfs
with independent nonblocking flags. macOS skips blocking pipes and terminals.
The reporter cannot report an OS kill, a failure before installation
or every fatal signal. Keep stderr private and retain the exact unstripped executable and debug
symbols for each build. For a Linux PIE executable, look up a logged module offset with
`addr2line -Cf -e ./app 0xOFFSET`.

`LEAN_NUM_THREADS` controls the regular Lean task pool. Dedicated Lanes loops and workers have
separate stacks. On Lean 4.37.0-rc1, `LEAN_STACK_SIZE_KB=32768` requests a 32 MiB stack plus the
runtime buffer per Lean thread. Exercise deep recursion and representative traffic before reducing
the stack size. A smaller stack reduces virtual reservations and can cause stack overflow in code
that previously required a larger stack.

## PostgreSQL, outbox, & live-SSE specifics

The sections below apply only to shapes using PostgreSQL, SQL migrations, outbox/idempotency tables,
or live SSE routes.

### Cores, processes and connections to PostgreSQL

- **Per-core event loops:** `Http.serve` pins one event loop per CPU (`ServerConfig.cores`, or
  `Cores.count` from the Linux CPU affinity mask when `0`), logging `lanes: serving on N loops`. Pin
  co-located processes to disjoint CPU sets (`taskset` / `--cpuset-cpus`). SQLite apps dispatch
  attempts from those loops onto `ServerConfig.offloadThreads` (defaulting to up to `max 4 cores`).
- **Static PostgreSQL pool slicing (`Postgres.coreSlice`):** `Postgres.Database` opens at most
  `Pool.Config.max` connections (default `10`), partitioned once at boot with zero cross-thread
  sharing:
  - `Database.Config.runner_max` (default `1`) belongs to the database's own `Loop` thread
    (`Postgres.Database.open`) for migrations, the live poller, outbox workers, and off-core
    `Db.Store.{txn,query}` calls.
  - The remaining `max - runner_max` connections divide evenly across the `cores` HTTP loops
    (`Postgres.slices_sum`). Startup fails closed if `runner_max == 0` or `max < runner_max + cores`
    (`Postgres.sliceProblem`). `Postgres.App.store` automatically raises `max` to `1 + cores` when
    `10` is too small (`Postgres.fitMax`) — cap `cores` or `--cpuset-cpus` on wide hosts so
    `replicas × Pool.Config.max` stays below PostgreSQL's `max_connections` (`100` by default):

  ```lean
  App.run
    { Serve.app s with
      stores := [Postgres.App.store (pool := { max := 20, waiting_max := 200 })]
      server := { App.serverConfig with
        cores := 4, gate := { pending_max := 2048 }, offload_max := 128 } }
    args
  ```

- Connections speak PostgreSQL wire protocol v3 directly on the loops (cleartext or TLS), refreshing
  DNS every `Client.Config.resolve_ms` off-loop with multi-host failover and `targetSessionAttrs`
  (throughput numbers in `bench/README.md`).

### A pooler in transaction mode needs `LANES_DB_PREPARED_MAX=0`

Connections cache prepared statements per PostgreSQL backend under content-digest names
(`Lanes/Services/Postgres/README.md`). Transaction-mode poolers reassign backends between
transactions:

- **PgBouncer (< 1.21 or `max_prepared_statements = 0`) and unpinned RDS Proxy:** Set
  `LANES_DB_PREPARED_MAX=0` to use unnamed statements (if left unset, digest names prevent wrong
  queries, though `26000` cache misses cost a retry and reconnect).
- **PgBouncer 1.21+ (`max_prepared_statements > 0`), session mode, or direct PostgreSQL:** Leave
  unset. (`ALTER COLUMN … TYPE` triggers `0A000` once per cached connection, which reconnects and
  retries automatically.)
- **Scale-to-zero containers (Cloud Run, Fly Machines):** Pair a small per-instance pool
  (`cores := 1..2`, `Pool.Config.max := 2..4`) with a transaction pooler (PgBouncer / RDS Proxy) and
  `LANES_DB_PREPARED_MAX=0` (when the pooler does not track prepared statements) so burst scaling
  cannot exhaust PostgreSQL `max_connections`.

### Migrations, at the start

Store-backed apps apply their `Db.Migration` list (`Db.Migration.ofOps` for the pinned Day-1
tables, then `Migration.addColumn` or `Migration.ofRawSql`; `docs/SCHEMA.md`) at startup via
`Postgres.Database.prepareSchema` (and SQLite's equivalent):

1. Acquires an advisory lock, runs unrecorded migrations in order, and records in
   `lanes_migrations` the SHA-256 of the SQL each migration compiles to for that engine
   (`Db.Migration.postgresFiles`, `Db.Migration.sqliteFiles`). A migration that ran is immutable:
   one whose SQL now compiles differently refuses boot via `Db.Migration.plan`; give each app its
   own database.
2. Verifies the live catalog (columns, types, nullability, collation, primary keys, secondary/unique
   indexes, and any `Postgres.Sql.Sequence` increment/no-cycle settings) against `lanes_data schema`,
   refusing to listen on any mismatch. Apps calling `DbM.freshId` create
   `CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;` in a migration
   (blocks of `1024` are memoized per retry in `Lanes/Db/CallFlow.lean`).
3. **Rolling schema changes:** Deploy additive changes (migration + updated `lanes_data schema`) in
   one release; deploy breaking column drops/renames/`NOT NULL` tightenings in two releases (add &
   backfill first, remove after old replicas stop).

### Finished jobs and idempotency keys are pruned periodically

For outbox (`Lanes/Db/Lease.lean`) and `IdempotencyKeys.once` shapes:

- **Keep active worker key prefixes stable across rolling deploys:** Each attempt sends
  `<name>:<id>:<run>` (`Jobs.Run.key`, or `<key>:<run>` via `Jobs.http`). Changing an adapter's
  `name` while unanswered attempts are in flight changes the idempotency key on retry and can
  execute the external call twice.
- **Periodic pruning (`Db.Pruner.start`, `Lanes/Db/IO/Prune.lean`):** Register `PruneTask.jobs`
  (`Queue.pruneTerminalBefore`, deleting only terminal jobs before `now_ms - retention_ms`) and
  `PruneTask.keys` (`IdempotencyKeys.pruneBefore`; keep `retention_ms` longer than client retry windows) in
  `App.Writes.prunes`, and `Auth.Rows.Sessions.pruneTask` for row sessions. Each runs at
  `PruneTask.cutoff?`, `retention_ms` before the wall clock, and not while the clock reads less than
  `retention_ms`. Every prune task is part of `App.Writes` and carries a preservation proof in
  `App.Writes.invariant_sql` — omit `PruneTask.jobs` when an invariant references historical job rows
  (as `examples/payments` does in `Shop.pruneTasks` / `Shop.pruneTasks_preserve`).

### Live routes need one key on every instance

Only apps declaring `live table`s and `HandlerM.live` enable `/_lanes/live`
(`docs/LIVE.md`):

- **Shared `LANES_LIVE_KEY`:** Watch tokens and the `Path=/_lanes/live`-scoped `HttpOnly`
  `__lanes_live` subscription cookie are AEAD-encrypted (`Auth.box`) so any replica can hydrate
  `GET /_lanes/live?sub=<handle>` without sticky sessions (`POST /_lanes/live` `upsert`/`remove` on
  a non-owning replica returns `404` so `live.js` re-subscribes). `App.run` requires a live key on
  PostgreSQL whenever `liveTables` is non-empty (`Live.startKey`): `LANES_LIVE_KEY`, or keys the
  app's `App.Config.options` gives (`examples/rookery` signs with its own key). It generates an
  ephemeral key on single-process `--memory` / SQLite when there is none. The key is the UTF-8
  bytes of the variable's text and must be at least 32 bytes (`openssl rand -hex 32` gives 64); a
  shorter one is refused at start, said to be short and not shown, as every signing key read with
  `Environment.key` or `Environment.key?` is (`Hmac.Key`). Rotate keys by prepending a new
  key ID in `Live.Options.keys` while retaining the previous key ID for `Live.Options.token_s` (24 h).
- **Use an HTTP/2 reverse proxy with unbuffered SSE:** Lanes speaks HTTP/1.1, and browsers cap
  HTTP/1.1 connections per origin at 6 (one `EventSource` per tab). Terminate HTTP/2 upstream so
  tabs multiplex over a single connection, disable proxy buffering on `/_lanes/live` (e.g. nginx
  `proxy_buffering off`), and keep upstream read timeouts above `ServerConfig.heartbeat_ms` (15 s).
- **List the proxy as trusted (`Router.proxy`), and have it forward `X-Forwarded-For`:** each
  client holds at most `conns_per_session_max` (16) live streams by its session, or else
  `conns_per_peer_max` (64) by its address (`docs/LIVE.md`), read from `X-Forwarded-For` as rate
  limits read it. `TrustedProxyConfig.trustedCidrs` lists no proxy by default, so forwarded
  headers are believed of none. List the proxy, a proxy on the same host by `127.0.0.1` (or
  `Ip.Prefix.loopback`, also `::1`), and have it set the header itself, appending the address it
  was reached from: the server takes the first address from the right that is not listed, so what
  a client wrote before it is never read. nginx does not set it by default: it passes on the
  client's own `X-Forwarded-For`, so a client could choose the address its rate limits and live
  share are counted by. A tunnel to the host's own address (ssh, cloudflared, ngrok) is a proxy
  there too, and listing loopback believes it.

  ```lean
  def served := { router with proxy := { trustedCidrs := [⟨Ip.Addr.localhost, 32, by decide⟩] } }
  ```

  ```nginx
  location / {
    proxy_pass http://127.0.0.1:8080;
    proxy_set_header X-Forwarded-For $proxy_add_x_forwarded_for;
    proxy_set_header X-Forwarded-Proto $scheme;
    proxy_set_header Host $host;
  }
  location /_lanes/live {
    proxy_pass http://127.0.0.1:8080;
    proxy_set_header X-Forwarded-For $proxy_add_x_forwarded_for;
    proxy_set_header X-Forwarded-Proto $scheme;
    proxy_set_header Host $host;
    proxy_buffering off;
    proxy_read_timeout 60s;
  }
  ```

  A proxy on another host (a load balancer, a CDN) is listed by its addresses, and must append to
  the header as well. A request that a peer not listed says it passed on is counted by that peer's
  address, its headers not believed, and the server warns once; and a stream counted by its peer's
  own address, the peer on the host or a private network, refused at `conns_per_peer_max`, is
  warned of once, naming the setting: until the proxy is listed and sets the header, all its
  clients share one `conns_per_peer_max`.
- **WebSocket routes behind a proxy:** forward the `Upgrade` and `Connection` headers on HTTP/1.1,
  keep the proxy's idle timeout above `WebSocket.Session.Config.ping_ms` (20 s), and set
  `LANES_ORIGIN`: a browser's upgrade from another origin is refused (`docs/LIVE.md`).

## Monitoring serializable transactions

Use `scripts/postgres-pressure.sql` from a read-only monitoring session while exercising
a workload. Compare the age of the oldest transaction, idle transactions, and SIReadLock
counts by relation with the store conflict and unavailable counters. A sample can miss a
short peak. SIReadLocks can survive commit while overlapping transactions finish. A count
of visible locks is not a direct measurement of bytes left in the shared lock table.

For a separate local comparison, set `LANES_TEST_PREDICATE_LOCKS=256` when running
`scripts/with-postgres`. The fixture otherwise uses 64. This changes only the disposable
cluster. Check slow transactions and retry rates before increasing shared memory.
