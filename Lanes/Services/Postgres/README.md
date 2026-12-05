# PostgreSQL

Status: **checked: model plus oracle**.

- **Client**: the frontend/backend protocol 3.0 in Lean.
  Pure: the messages (`Message.lean`, `Bytes.lean`), the connection (`Conn.lean`), SCRAM
  (`Scram.lean`), libpq's connection strings, URIs and service file (`ConnInfo.lean`), libpq's
  settings, which source wins and what the client refuses (`Settings.lean`), and the typed store's
  SQL (`Sql.lean`). IO, which only
  performs: `IO/Client.lean`, `IO/Pool.lean` (over the core's pool policy, `Lanes/Lib/Pool.lean`),
  the listener on a session outside the pool `IO/Listen.lean` (when it probes its session, `Probe.lean`), the typed store's driver `IO/Db.lean` (with
  `prepare`: the migrations not yet run, once each, then the declared tables compared with the
  database's), the same driver on a core's loop `IO/Core.lean` (an attempt is `Attempt.lean`'s
  `Stage` for both), and `IO/Database.lean`, `Postgres.Database`: PostgreSQL as the store an
  application's `main` chooses (`Http.WebStore`, `Lanes/Web/Store.lean`). Its `start` runs
  `prepare` and gives the program's calls on tasks; its `loops` gives them on a core's loop
  (`Driver.backend`) for a single host (in the clear or over TLS, by address or hostname) without
  `targetSessionAttrs`.
- **Model**: the typed store, `Lanes/Db/Model.lean`, for `Postgres.Database`. An application keeps
  its state in the typed store, one pure transaction per request (`AGENTS.md`).
- **Oracle**: PostgreSQL itself. `oracles/postgres/run.sh` starts a PostgreSQL of its own and
  compares the models with it: every operation on every column type one call at a time,
  transactions open at once in chosen interleavings, and calls whose connection is lost
  (`oracles/README.md`, "The typed store against PostgreSQL"). The first runs are recorded in
  `oracles/postgres/`, which
  `lake test` checks again; CI runs it nightly on the distribution's PostgreSQL 16 and on
  16.16, 17.12 and 18.7 built from pinned source (`oracles/postgres/build.sh`). The messages and the connection are also tested
  against sessions recorded from PostgreSQL 16 and psql 16 (`LanesTests/Postgres.lean`). The
  connection strings and service files are compared with libpq 18 on generated ones
  (`oracles/libpq`, `LanesTests/Oracle/Libpq.lean`).
  The client, its TLS, its pool and the jobs worker are tested live against a PostgreSQL 16
  with TLS that `scripts/with-postgres --tls` makes (`LanesTests/PostgresLive.lean`,
  `LanesTests/PostgresTls.lean`, `LanesTests/Worker.lean`), nightly in `.github/workflows/services.yml`.

## What is assumed of PostgreSQL

The oracles compare the model of the typed store with PostgreSQL (`oracles/README.md`, "The
typed store against PostgreSQL"). Nothing tests these:

- A committed call survives PostgreSQL crashing, stopping or failing over to a replica.
- The server has no trigger, rule, constraint, default or generated column the schema does
  not declare (declared secondary and unique indexes are compared with the catalog, excluding
  partial, expression, and `INCLUDE` non-key index columns).
- A backend ended inside the processing of `COMMIT` leaves the transaction committed or not,
  and never half of it.
- The driver's IO (`IO/Client.lean`, `IO/Db.lean`) under a lost connection: the faults run on
  the oracle's own connection, with one attempt a call.
- `SERIALIZABLE` holds for more than three transactions open at once.
- `SERIALIZABLE` holds for scans by an index and for keys that are not integers beyond the
  shapes that name them: on tables of several pages only integer keys are run.
- PostgreSQL's predicate locks stay sound when it promotes them for want of memory
  (`max_pred_locks_per_transaction`), and when autovacuum runs during a transaction.
- Server settings other than the database's encoding and `bytea_output`: an application that
  sets `default_transaction_read_only`, `transaction_deferrable` or a `search_path` runs on
  what was not compared.
- `synchronous_commit` is on.

## The typed store's statements are parsed once a connection

- The driver marks each operation's statement `prepare`. A connection sends its text once, under
  a name, and binds the name at each later use (`Conn.lean`), so PostgreSQL parses and plans the
  text once a connection.
- The name is `lanes_` and 24 bytes of the text's SHA-256 (`Conn.statementName`). A name can
  hold only its own text, so a connection that is wrong about what the server holds gets an
  error, never another statement's answer.
- A connection holds at most `Conn.Config.prepared_max` texts (128). When the cache is full (and
  `prepared_max > 0`), the oldest entry is evicted with `Close` before `Parse` (FIFO); when
  `prepared_max` is `0` or another request is in flight, an uncached statement is parsed at its
  use. A scan's `LIMIT` is parameterized (`LIMIT $n::bigint`), so calls with different limits
  share one prepared statement.
- A statement sent with `prepare` off (a migration, a catalog query) is parsed at its use.
- When the server says a name is not its statement, the request is answered `stale`, the
  connection closes, and the driver tries the attempt again on another connection. The cases:
  `26000` after `DISCARD ALL` or a pooler's reset, `0A000` after `ALTER TABLE … ALTER COLUMN …
  TYPE`, `42P05` for a name the session held already.
- Behind a pooler that gives one session's statements to another connection, set
  `LANES_DB_PREPARED_MAX=0` (`docs/DEPLOY.md`, "A pooler in transaction mode needs
  `LANES_DB_PREPARED_MAX=0`").
- Measured: `bench/README.md`, "Prepared statements cost PostgreSQL 40% less a read and 38% less a write".

## Connecting

`Client.fromEnv conninfo` takes each option from the connection string (`keyword=value` pairs or
a `postgresql://` URI), else from the service it or `PGSERVICE` names, else from libpq's
variable, else from a deploy's (`LANES_DB_*`), else libpq's default (`Settings.read`). It takes
`host` (several, tried in order, with `target_session_attrs`), `port`, `dbname`, `user`,
`password`, `passfile`, `sslmode`, `sslrootcert`, `sslnegotiation`, `channel_binding`,
`application_name`, `fallback_application_name`, `connect_timeout` and `options`. Where it
differs from libpq, it is stricter:

- No TLS only to this machine; elsewhere `verify-full` unless asked. `require` checks the chain,
  as libpq's `verify-ca`; `allow` and `prefer`, which give TLS up, are refused.
- The authorities are `sslrootcert`, else `~/.postgresql/root.crt`, else the deploy's bundle
  (`/etc/lanes/db-ca.pem`, RDS's), else the system's. `sslrootcert=system` asks for
  `verify-full`, as libpq 16 does.
- A password file others may read, or that is not a plain file, is an error, where libpq warns
  and skips it. Its mode comes from `stat`.
- An option libpq knows that the client does not support (Unix sockets, client certificates,
  `hostaddr`, GSSAPI, `load_balance_hosts`, `require_auth`, replication) is refused by name;
  TCP keepalives, `gssencmode` short of `require`, `sslsni=1` and `client_encoding=UTF8` are
  taken and change nothing.
- `connect_timeout` of `0` or less is the client's own deadline, never none.
