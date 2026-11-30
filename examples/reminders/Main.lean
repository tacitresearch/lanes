import Reminders.Serve
import Lanes.Services.Postgres
import Lanes.Services.Oidc

/-!
`reminders [port]`. The reminders are kept in PostgreSQL, connected as libpq's variables say
(`PGHOST`, `PGPORT`, `PGUSER`, `PGPASSWORD`, `PGDATABASE`), in the table `migrations/` makes:
at the start the migrations not yet run are run, and it refuses to start on another table.
Each reminder is posted, at its time, to the notification service `NOTIFY_URL` names, and
retried until it answers `2xx`.

Members sign in with Google or GitHub, each when its client is in the environment
(`GOOGLE_CLIENT_ID` and `GOOGLE_CLIENT_SECRET`, `GITHUB_CLIENT_ID` and `GITHUB_CLIENT_SECRET`),
registered with the redirect URI `<LANES_URL>/sign-in/<google|github>/callback`; only the
addresses `REMINDERS_MEMBERS` lists are let in. Sessions and form tokens are signed with the key
in `REMINDERS_KEY_FILE`, 32 random bytes made at the first start, so a session outlives the
process. `setup` reads the environment once, at the start, and the process refuses to start
with a list of every variable that is not valid.
-/

open Lanes Reminders

structure Setup where
  host : String
  origin : String
  members : List String
  providers : List (OAuth.Provider × OAuth.Client)
  keyFile : String
  notify : Http.Client.Call
  migrations : String

/-- The key in `path`, made there, readable by this user only, if there is none. -/
def loadKey (path : System.FilePath) : IO ByteArray := do
  if ← path.pathExists then return ← IO.FS.readBinFile path
  let bytes ← randomBytes 32
  IO.FS.writeBinFile path .empty
  IO.setAccessRights path { user := { read := true, write := true } }
  IO.FS.writeBinFile path bytes
  return bytes

open Environment in
def client (origin : String) (p : OAuth.Provider) :
    Environment.Reader (Option (OAuth.Provider × OAuth.Client)) := do
  let name := p.name.toUpper
  let id ← opt s!"{name}_CLIENT_ID" (doc := s!"The client registered with {p.name}.")
  let secret ← secret? s!"{name}_CLIENT_SECRET" (doc := s!"The secret of {p.name}'s client.")
  check (id.isSome == secret.isSome) s!"{name}_CLIENT_SECRET"
    s!"{name}_CLIENT_ID and {name}_CLIENT_SECRET are set together or not at all"
  return match id, secret with
    | some id, some secret => some (p, { id, secret, redirect := s!"{origin}/sign-in/{p.name}/callback" })
    | _, _ => none

open Environment in
def setup (port : Nat) : Environment.Reader Setup := do
  let host ← get "LANES_HOST" "127.0.0.1" (doc := "The address to listen on.")
  let origin ← get "LANES_URL" s!"http://localhost:{port}" (doc := "The site's public origin.")
  let members ← need "REMINDERS_MEMBERS" (α := List String)
    (doc := "The addresses of the members, separated by commas.")
  let providers ← [Google.provider, GitHub.provider].filterMapM (client origin)
  check (!providers.isEmpty) "GOOGLE_CLIENT_ID" "no provider to sign in with: set Google's or GitHub's client"
  let keyFile ← get "REMINDERS_KEY_FILE" "reminders.key"
    (doc := "The file of the key sessions and form tokens are signed with, made at the first start.")
  let path ← get "NOTIFY_PATH" "/" (doc := "The path reminders are posted to.")
  let request : Http.Request := { method := .post, path := (path.splitOn "/").filter (· != "") }
  let url : Environment.Var :=
    { name := "NOTIFY_URL", doc := "The notification service: http://host:port."
      default := some "http://127.0.0.1:9090" }
  let notify ← field url fun url => (Http.Client.Call.at url request).elim (.error "not an origin, http://host:port") .ok
  let migrations ← get "LANES_MIGRATIONS" "migrations"
    (doc := "The directory of the .sql files each run once, in the order of their names, at the start.")
  return { host, origin, members, providers, keyFile, migrations
           notify := notify.getD { host := "127.0.0.1", port := 9090, request } }

/-- The sequence the reminders' ids are drawn from, which a migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def main (args : List String) : IO Unit := do
  let port := (args.head? >>= String.toNat?).getD 8080
  let d ← Environment.load (setup port) "reminders"
  let settings : Web.Settings :=
    { keys := .of (.of (← loadKey d.keyFile)), origin := d.origin, members := d.members
      providers := d.providers.map (·.1.name) }
  let database : Postgres.Database :=
    { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv)
      migrations := ← Postgres.Typed.readMigrations d.migrations
      source := some (← Postgres.Typed.Source.new ids) }
  let running ← (Serve.start database
    { settings, signIn := { providers := d.providers, secure := settings.secure }
      server := { host := d.host, port := port.toUInt16 }, notify := d.notify }).block
  IO.println s!"reminders listening on http://{d.host}:{running.server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block (running.server.stopOnSignal 10000)
