import Counter.Web
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.IO.Database

/-!
`counter [--memory] [port]`. Serves on `--memory`, `DATABASE_URL=sqlite:PATH`, or PostgreSQL
(`DATABASE_URL` / `PG*` / `LANES_DB_*`), verifying `CounterDb.schema` before listening.
-/

open Lanes Counter

structure Setup where
  host : String
  origin : Option String
  idle_ms : Nat
  drain_ms : Nat
  database : Option Secret
  liveKey : Option Secret

open Environment in
def setup : Environment.Reader Setup := do
  return {
    host := ← get "LANES_HOST" "127.0.0.1" (doc := "Listen address (0.0.0.0 behind a load balancer).")
    origin := ← opt "LANES_ORIGIN" (doc := "Public origin for same-origin CSRF checks.")
    idle_ms := ← get "LANES_IDLE_MS" 10000 (doc := "Idle connection timeout in ms.")
    drain_ms := ← get "LANES_DRAIN_MS" 10000 (doc := "Graceful shutdown drain timeout in ms.")
    database := ← secret? "DATABASE_URL" (doc := "postgresql:// URI, libpq conninfo, or sqlite:PATH.")
    liveKey := ← secret? "LANES_LIVE_KEY" (doc := "Shared HMAC key for multi-instance /_lanes/live.") }

def parsePort : List String → Except String UInt16
  | [] => .ok 8080
  | raw :: _ =>
    match raw.toNat? with
    | some p => if p < 65536 then .ok p.toUInt16 else .error s!"invalid port '{raw}' (must be 0..65535)"
    | none => .error s!"invalid port '{raw}' (must be 0..65535)"

def fail (ps : List String) : IO UInt32 := do
  for p in ps do IO.eprintln s!"counter: {p}"
  return 1

def serve (c : Setup) (args : List String)
    (backend : Http.Cores.EffectBackend CounterQuery Cmd CounterError)
    (announcements : Db.Announcements) (counts : Db.Counts) : IO UInt32 := do
  let port ← match parsePort args with
    | .ok p => pure p
    | .error why => IO.eprintln s!"counter: {why}"; return 2
  let keyBytes ← match c.liveKey with | some s => pure s.reveal.toUTF8 | none => Random.randomBytes 32
  let opts : Http.EffectOptions :=
    { live := { keys := [⟨0, Hmac.Key.of keyBytes⟩] }, announcements := some announcements, metrics := counts.metrics }
  let server : Http.ServerConfig :=
    { host := c.host, port, idle_ms := c.idle_ms
      ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
               metricsPath := some "/metrics", requestIds := true, accessLog := .stderr } }
  match ← Web.start backend server (origin := c.origin) (opts := opts) with
  | .error ps => fail ps
  | .ok running =>
    IO.println s!"counter listening on http://{c.host}:{running.port}"
    (← IO.getStdout).flush
    Lanes.block (running.stopOnSignal c.drain_ms)
    return 0

def main (args : List String) : IO UInt32 := do
  let c ← Environment.load setup "counter"
  let conninfo := (c.database.map (·.reveal)).getD ""
  let named ← Postgres.Client.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
  let counts ← Db.Counts.new
  match Db.Choice.of args conninfo named Postgres.Client.naming with
  | .error why => fail [s!"not started: {why}"]
  | .ok (.memory, rest) =>
    let mem ← Db.Memory.Database.new (counts := some counts)
    if let .error ps ← mem.declareSchema CounterDb.schema then return ← fail ps
    serve c rest ((mem.store CounterDb CounterError liveTables).backend (cmdHandler {}).run Cmd.kind) { listen := mem.listen } counts
  | .ok (.sqlite path, rest) =>
    let sq ← Sqlite.Database.open path sqliteMigrations (counts := some counts)
    let ps ← (sq.prepareSchema CounterDb.schema).block
    unless ps.isEmpty do sq.close; return ← fail ps
    let code ← serve c rest ((sq.store CounterDb CounterError liveTables).backend (cmdHandler {}).run Cmd.kind) { listen := sq.listen } counts
    sq.close; return code
  | .ok (.database, rest) =>
    let pg : Postgres.Database :=
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo)
        migrations := postgresMigrations, counts := some counts }
    let ps ← (pg.prepareSchema CounterDb.schema liveTables).block
    unless ps.isEmpty do Lanes.block pg.close; return ← fail ps
    let code ← serve c rest ((pg.store CounterDb CounterError liveTables).backend (cmdHandler {}).run Cmd.kind) { listen := pg.listen } counts
    Lanes.block pg.close; return code
