import Rookery.Serve
import Lanes.Services.Postgres

/-!
rookery as a web application: `rookery [port] [secrets] [memory_kib] [maxPerWindow] [lockout_s]`.

Everything it keeps is in PostgreSQL, connected as `DATABASE_URL` says (a `postgresql://` URI),
and for what it leaves out libpq's variables (`PGHOST`, `PGUSER`, `PGPASSWORD`, `PGDATABASE`,
`PGSSLMODE`, …) or a deploy's (`LANES_DB_*`, `Postgres.Client.fromEnv`). At the start it runs the migrations of `LANES_MIGRATIONS`
(`migrations` unless set) not yet run, and refuses to start when the tables differ from the
declared ones. So the process can be killed, replaced or run as several instances at any moment.

`secrets` holds the key that signs cookies, API tokens and form tokens, 32 random bytes, then 32
more that are the pepper of `Auth.Password`, made at the first start if the file is not there.
Every instance must read the same file: with another, every session and token is another. A
password's hash is Argon2id, two passes over `memory_kib` KiB (19 MiB unless given); a hash made
at another cost is made again at the next log-in. `setup` reads the environment once, at
the start, and the process refuses to start with a list of every variable that is not valid.
-/

open Lanes Rookery

structure Setup where
  host : String
  origin : String
  database : Option Secret
  migrations : String

open Environment in
def setup (port : Nat) : Environment.Reader Setup := do
  let host ← get "LANES_HOST" "127.0.0.1" (doc := "The address to listen on.")
  let origin ← get "ROOKERY_ORIGIN" s!"http://127.0.0.1:{port}"
    (doc := "The origin pages are served from.")
  let database ← secret? "DATABASE_URL"
    (doc := "A postgresql:// URI. For what it leaves out, libpq's variables, then a deploy's \
      (LANES_DB_*): Postgres.Client.fromEnv.")
  let migrations ← get "LANES_MIGRATIONS" "migrations"
    (doc := "The directory of the .sql files each run once, in the order of their names, at the start.")
  return { host, origin, database, migrations }

def readSecretsFile (path : System.FilePath) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  if bytes.size != 64 then throw (IO.userError s!"rookery: {path} does not hold 64 bytes")
  return bytes

def loadSecrets (path : System.FilePath) : IO ByteArray := do
  if ← path.pathExists then return ← readSecretsFile path
  let bytes ← Lanes.randomBytes 64
  let suffix := Bytes.hex (← Lanes.randomBytes 8)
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

/-- The sequence the ids of posts and sessions are drawn from, which a migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def main (args : List String) : IO UInt32 := do
  let port ← match args[0]? with
    | none => pure 8080
    | some raw =>
      match raw.toNat? with
      | some p =>
        if p < 65536 then pure p
        else IO.eprintln s!"rookery: invalid port '{raw}' (must be 0..65535)"; return 2
      | none => IO.eprintln s!"rookery: invalid port '{raw}' (must be 0..65535)"; return 2
  let e ← Environment.load (setup port) "rookery"
  let secrets ← loadSecrets ((args[1]?.map System.FilePath.mk).getD "rookery.secrets")
  let mem_kib := ((args[2]? >>= String.toNat?).getD 19456).toUInt32
  let maxPerWindow := (args[3]? >>= String.toNat?).getD 10
  let lockout_s := (args[4]? >>= String.toNat?).getD 300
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
      server := { host := e.host, port := port.toUInt16, poll_ms := 500 } }
  let client ← Postgres.Client.fromEnv ((e.database.map (·.reveal)).getD "")
  let database : Postgres.Database :=
    { pool := ← Postgres.Pool.new client
      migrations := ← Postgres.Typed.readMigrations e.migrations
      source := some (← Postgres.Typed.Source.new ids) }
  match ← (Serve.start database d).block with
  | .error problems =>
    Lanes.block database.close
    IO.eprintln "rookery: not started: the database is not ready, or not as declared:"
    for p in problems do IO.eprintln s!"  {p}"
    return 1
  | .ok server =>
    IO.println s!"rookery listening on http://{e.host}:{server.port}"
    (← IO.getStdout).flush
    Lanes.block (server.stopOnSignal 10000)
    Lanes.block database.close
    return 0
