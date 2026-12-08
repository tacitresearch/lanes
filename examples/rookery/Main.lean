import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`rookery [--memory] [port] [secrets] [memory_kib] [maxPerWindow] [lockout_s]`.

Serves in memory (`--memory`), on SQLite (`DATABASE_URL=sqlite:PATH`), or on PostgreSQL
(`DATABASE_URL`, `PG*`, `LANES_DB_*`). It runs the migrations and refuses to start on tables that
differ from `RookeryDb.schema`.
-/

open Lanes Rookery

open Environment in
def rookeryEnvReader : Environment.Reader Http.App.EnvConfig := do
  let base ← Http.App.envReader
  let rookeryOrigin ← opt "ROOKERY_ORIGIN" (doc := "The origin pages are served from.")
  return { base with origin := rookeryOrigin.orElse fun _ => base.origin }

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

def main (args : List String) : IO UInt32 := do
  let restArgs := match args with
    | "--memory" :: rest => rest
    | _ => args
  let env ← Environment.load rookeryEnvReader "rookery"
  let secrets ← loadSecrets ((restArgs[1]?.map System.FilePath.mk).getD "rookery.secrets")
  let mem_kib := ((restArgs[2]? >>= String.toNat?).getD 19456).toUInt32
  let maxPerWindow := (restArgs[3]? >>= Http.Path.parseInt64?).getD 10
  let lockout_s := (restArgs[4]? >>= String.toNat?).getD 300
  let some cost := if h : 8 ≤ mem_kib ∧ mem_kib ≤ Argon2id.maxMem_kib then
      some ({ ops := 2, mem_kib, mem_min := h.1, mem_max := h.2 } : Argon2id)
      else none
    | IO.eprintln s!"rookery: Argon2id memory must be between 8 and {Argon2id.maxMem_kib} KiB"; return 2
  let config : Config := { maxPerWindow, lockout_s }
  let mkSettings (origin : String) : Web.Settings :=
    { keys := .of (.of (secrets.extract 0 32))
      password := { cost, pepper := secrets.extract 32 64 }
      origin
      secure := origin.startsWith "https://" }
  let baseSettings := mkSettings (env.origin.getD "http://127.0.0.1:8080")
  App.run
    { name := "rookery", schema := RookeryDb.schema, spec := spec config
      router := fun origin => Web.router config (mkSettings origin)
      stores :=
        [Postgres.App.backend RookeryDb.schema (sequence := some {}) (live := { poll_ms := 30 }),
         Sqlite.App.backend RookeryDb.schema]
      liveTables, env := some env
      options := fun base =>
        let opts := Serve.effectOptions baseSettings base.announcements base.metrics
        { opts with
          live := { opts.live with keys := baseSettings.keys.current :: baseSettings.keys.previous } } }
    args
