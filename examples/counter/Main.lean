import Counter.Web
import Lanes.Services.Postgres

/-!
`counter [--memory] [port]`. With `--memory` the count is in the store in memory, and is lost
when the process ends. Else it is in PostgreSQL, so the process can be stopped, replaced or run
as several instances behind a load balancer at any moment. Given neither `--memory` nor a
database, it refuses to start and says both (`Db.Choice.of`). A `sqlite:` URL is refused: the
app does not link SQLite (`Lanes/Services/Sqlite/README.md`).

Everything else comes from the environment, so that a deployment sets it without a change here.
`setup` reads it once, at the start, and the app refuses to start with a list of every
variable that is not valid. It refuses to start when the store's tables differ from the ones
`Counter.schema` declares. This is the one file that names the stores: the store in memory
(`Db.Memory.Database`) and PostgreSQL (`Postgres.Database`). The server answers `/readyz` and
`/healthz`, which a load balancer asks, `/metrics` to this machine only, with the store's calls
by kind of request, and writes an access log to stderr (`ServerConfig.ops`). With
`OTEL_EXPORTER_OTLP_ENDPOINT` set it exports a span for each request and each store call, the
metrics and the log lines to that OpenTelemetry collector (`Otel.reader`).
-/

open Lanes Counter

structure Setup where
  host : String
  idle_ms : Nat
  drain_ms : Nat
  database : Option Secret
  migrations : String
  otel : Option Otel.Config

open Environment in
def setup : Environment.Reader Setup := do
  let host ← get "LANES_HOST" "127.0.0.1"
    (doc := "The address to listen on: 0.0.0.0 behind a load balancer.")
  let idle_ms ← get "LANES_IDLE_MS" 10000 (doc := "How long an idle connection is kept.")
  let drain_ms ← get "LANES_DRAIN_MS" 10000
    (doc := "How long SIGTERM or SIGINT waits for the requests in flight.")
  let database ← secret? "DATABASE_URL"
    (doc := "A postgresql:// URI or libpq's keyword=value pairs. For what it leaves out, libpq's \
      variables (PGHOST, PGUSER, PGPASSWORD, …), then a deploy's (LANES_DB_HOST, \
      LANES_DB_PASSWORD_FILE, …): Postgres.Client.fromEnv.")
  let migrations ← get "LANES_MIGRATIONS" "migrations"
    (doc := "The directory of the .sql files each run once, in the order of their names, at the start.")
  let otel ← Otel.reader
  return { host, idle_ms, drain_ms, database, migrations, otel }

def serve {S : Type} [Http.WebStore S] (c : Setup) (args : List String) (store : S) :
    IO UInt32 := do
  let port := (args.head? >>= String.toNat?).getD 8080
  let exporter ← c.otel.mapM Otel.Exporter.start
  let server : Http.ServerConfig :=
    { host := c.host, port := port.toUInt16, idle_ms := c.idle_ms
      ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
               metricsPath := some "/metrics", requestIds := true
               accessLog := (exporter.map (·.sink)).getD .stderr
               telemetry := exporter.map (·.telemetry) } }
  match ← (Web.start store server).block with
  | .error problems =>
    IO.eprintln "counter: not started: the store is not ready, or its tables are not as declared:"
    for p in problems do IO.eprintln s!"  {p}"
    return 1
  | .ok running =>
    IO.println s!"counter listening on http://{c.host}:{running.port.getD 0}"
    (← IO.getStdout).flush
    Lanes.block (running.stopOnSignal c.drain_ms)
    if let some e := exporter then e.stop
    return 0

def main (args : List String) : IO UInt32 := do
  let c ← Environment.load setup "counter"
  let conninfo := (c.database.map (·.reveal)).getD ""
  let named ← Postgres.Client.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
  match Db.Choice.of args conninfo named Postgres.Client.naming with
  | .error why =>
    IO.eprintln s!"counter: not started: {why}"
    return 1
  | .ok (.sqlite _, _) =>
    IO.eprintln "counter: not started: this app does not link SQLite; to serve on it, import \
      Lanes.Services.Sqlite here and give `serve` a `Sqlite.Database.open path`"
    return 1
  | .ok (.memory, rest) => serve c rest (← Db.Memory.Database.new (counts := some (← Db.Counts.new)) (migrations := migrations))
  | .ok (.database, rest) =>
    let database : Postgres.Database :=
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo)
        migrations := ← Postgres.Typed.readMigrations c.migrations
        counts := some (← Db.Counts.new) }
    serve c rest database
