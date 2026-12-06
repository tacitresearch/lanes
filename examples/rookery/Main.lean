import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.IO.Database

/-!
`rookery [--memory] [port] [secrets] [memory_kib] [maxPerWindow] [lockout_s]`.

Serves on `--memory`, `DATABASE_URL=sqlite:PATH`, or PostgreSQL (`DATABASE_URL` / `PG*` /
`LANES_DB_*`) using schema-generated DDL (`RookeryDb.postgresDdl` / `RookeryDb.sqliteDdl`),
verifying `RookeryDb.schema` before listening directly on per-core loops via `App.serveEffect`.
-/

open Lanes Rookery

structure Setup where
  host : String
  origin : String
  database : Option Secret

open Environment in
def setup (port : Nat) : Environment.Reader Setup := do
  let host ← get "LANES_HOST" "127.0.0.1" (doc := "The address to listen on.")
  let origin ← get "ROOKERY_ORIGIN" s!"http://127.0.0.1:{port}"
    (doc := "The origin pages are served from.")
  let database ← secret? "DATABASE_URL"
    (doc := "postgresql:// URI, libpq conninfo, or sqlite:PATH.")
  return { host, origin, database }

def readSecretsFile (path : System.FilePath) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  if bytes.size != 64 then throw (IO.userError s!"rookery: {path} does not hold 64 bytes")
  return bytes

def loadSecrets (path : System.FilePath) : IO ByteArray := do
  if ← path.pathExists then return ← readSecretsFile path
  let bytes ← Random.randomBytes 64
  let suffix := Bytes.hex (← Random.randomBytes 8)
  let tmp : System.FilePath := s!"{path}.{suffix}.tmp"
  -- Lock down permissions on an empty file before writing secret bytes, then publish without clobbering.
  IO.FS.writeBinFile tmp .empty
  try
    IO.setAccessRights tmp { user := { read := true, write := true } }
    IO.FS.writeBinFile tmp bytes
    IO.FS.renameIfNew tmp path
    return bytes
  catch e =>
    let _ ← (IO.FS.removeFile tmp).toBaseIO
    if ← path.pathExists then return ← readSecretsFile path
    throw e

/-- The sequence `DbM.freshId` draws post and session ids from, created by `postgresMigrations`. -/
def ids : Postgres.Sql.Sequence := {}

def fail (ps : List String) : IO UInt32 := do
  IO.eprintln "rookery: not started:"
  for p in ps do IO.eprintln s!"  {p}"
  return 1

def runDeployment (d : Serve.Deployment) (host : String)
    (backend : Http.Cores.EffectBackend RookeryQuery RookeryTxn RookeryError)
    (announcements : Db.Announcements) (counts : Db.Counts) : IO UInt32 := do
  let server ← Serve.start backend d (some announcements) counts.metrics
  IO.println s!"rookery listening on http://{host}:{server.port}"
  (← IO.getStdout).flush
  Lanes.block (server.stopOnSignal 10000)
  return 0

def main (args : List String) : IO UInt32 := do
  let (memoryFlag, restArgs) := match args with
    | "--memory" :: rest => (true, rest)
    | _ => (false, args)
  let port ← match restArgs[0]? with
    | none => pure 8080
    | some raw =>
      match raw.toNat? with
      | some p =>
        if p < 65536 then pure p
        else IO.eprintln s!"rookery: invalid port '{raw}' (must be 0..65535)"; return 2
      | none => IO.eprintln s!"rookery: invalid port '{raw}' (must be 0..65535)"; return 2
  let e ← Environment.load (setup port) "rookery"
  let secrets ← loadSecrets ((restArgs[1]?.map System.FilePath.mk).getD "rookery.secrets")
  let mem_kib := ((restArgs[2]? >>= String.toNat?).getD 19456).toUInt32
  let maxPerWindow := (restArgs[3]? >>= String.toNat?).getD 10
  let lockout_s := (restArgs[4]? >>= String.toNat?).getD 300
  let some cost := if h : 8 ≤ mem_kib ∧ mem_kib ≤ Argon2id.maxMem_kib then
      some ({ ops := 2, mem_kib, mem_min := h.1, mem_max := h.2 } : Argon2id)
      else none
    | IO.eprintln s!"rookery: Argon2id memory must be between 8 and {Argon2id.maxMem_kib} KiB"; return 2
  let settings : Web.Settings :=
    { keys := .of (.of (secrets.extract 0 32))
      password := { cost, pepper := secrets.extract 32 64 }
      origin := e.origin
      secure := e.origin.startsWith "https://" }
  let some config := if h : maxPerWindow < 2 ^ 63
      then some ({ maxPerWindow, lockout_s, maxPerWindow_lt := h } : Config) else none
    | IO.eprintln "rookery: maxPerWindow is below 2 ^ 63"; return 2
  let d : Serve.Deployment :=
    { config, settings
      server :=
        { host := e.host, port := port.toUInt16, poll_ms := 500
          ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
                   metricsPath := some "/metrics" } } }
  let counts ← Db.Counts.new
  let conninfo := (e.database.map (·.reveal)).getD ""
  if memoryFlag then
    let mem ← Db.Memory.Database.new (counts := some counts)
    if let .error ps ← mem.declareSchema RookeryDb.schema then return ← fail ps
    runDeployment d e.host
      (mem.effectBackendTxnME RookeryDb RookeryError liveTables) { listen := mem.listen } counts
  else if let some path := Db.Choice.sqlite? conninfo then
    let sq ← Sqlite.Database.open path sqliteMigrations (counts := some counts)
    let ps ← (sq.prepareSchema RookeryDb.schema).block
    unless ps.isEmpty do sq.close; return ← fail ps
    let code ← runDeployment d e.host
      (sq.effectBackendTxnME RookeryDb RookeryError liveTables) { listen := sq.listen } counts
    sq.close
    return code
  else
    let client ← Postgres.Client.fromEnv conninfo
    let pg : Postgres.Database :=
      { pool := ← Postgres.Pool.new client
        migrations := postgresMigrations
        source := some (← Postgres.Typed.Source.new ids)
        counts := some counts
        live := { poll_ms := 30 } }
    let ps ← (pg.prepareSchema RookeryDb.schema liveTables).block
    unless ps.isEmpty do Lanes.block pg.close; return ← fail ps
    let code ← runDeployment d e.host
      (pg.effectBackendTxnME RookeryDb RookeryError liveTables) { listen := pg.listen } counts
    Lanes.block pg.close
    return code
