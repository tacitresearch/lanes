import Chat.Serve
import Lanes.Services.Postgres

/-!
`chat [--memory] [port]`: a chat room whose page stays current on a live route with immediate
read-your-writes. Open `http://127.0.0.1:8080/` in two windows. With `--memory` its lines are in
the store in memory, and reach the windows on this process. Else they are in PostgreSQL, named by
`DATABASE_URL` or libpq's variables (`Postgres.Client.fromEnv`), and reach the windows on every
instance on that database, which share the key in `CHAT_LIVE_KEY` (`docs/DEPLOY.md`). Given neither,
it refuses to start and says both (`Db.Choice.of`).
-/

open Lanes Lanes.Db Chat Std.Async

/-- The key the room's tokens are signed with: `CHAT_LIVE_KEY`, or one drawn now, which only this
process verifies. -/
def liveKey : IO Auth.Signer := do
  match ← IO.getEnv "CHAT_LIVE_KEY" with
  | some k => return ⟨0, Hmac.Key.of k.toUTF8⟩
  | none =>
    IO.eprintln "chat: CHAT_LIVE_KEY is not set: a key drawn now signs the live tokens, which only this process verifies"
    return ⟨0, Hmac.Key.of (← Lanes.randomBytes 32)⟩

def parsePort : List String → Except String UInt16
  | [] => .ok 8080
  | raw :: _ =>
    match raw.toNat? with
    | some p => if p < 65536 then .ok p.toUInt16 else .error s!"invalid port '{raw}' (must be 0..65535)"
    | none => .error s!"invalid port '{raw}' (must be 0..65535)"

def run (backend : Http.Cores.EffectBackend ChatQuery ChatTxn ChatError)
    (announcements : Db.Announcements) (args : List String)
    (after : Async Unit := pure ()) : IO UInt32 := do
  try
    let port ← match parsePort args with
      | .ok p => pure p
      | .error why => IO.eprintln s!"chat: {why}"; return 2
    let server ← serve backend [← liveKey] announcements { port }
    IO.println s!"chat listening on http://127.0.0.1:{server.port}"
    (← IO.getStdout).flush
    Lanes.block (server.stopOnSignal 10000)
    return 0
  finally
    Lanes.block after

def main (args : List String) : IO UInt32 := do
  let conninfo := (← IO.getEnv "DATABASE_URL").getD ""
  let named ← Postgres.Client.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
  match Db.Choice.of args conninfo named Postgres.Client.naming with
  | .error why =>
    IO.eprintln s!"chat: not started: {why}"
    return 1
  | .ok (.sqlite _, _) =>
    IO.eprintln "chat: not started: this app does not link SQLite"
    return 1
  | .ok (.memory, rest) =>
    let db ← Memory.Database.new
    if let .error ps ← db.declareSchema ChatDb.schema then
      for p in ps do IO.eprintln s!"chat: {p}"
      return 1
    run ((db.store ChatDb ChatError liveTables).backend id) { listen := db.listen } rest
  | .ok (.database, rest) =>
    let client ← Postgres.Client.fromEnv conninfo
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations := postgresMigrations }
    let ps ← (db.prepareSchema ChatDb.schema liveTables).block
    unless ps.isEmpty do
      Lanes.block db.close
      IO.eprintln "chat: not started: the store is not ready, or its tables are not as declared:"
      for p in ps do IO.eprintln s!"  {p}"
      return 1
    run ((db.store ChatDb ChatError liveTables).backend id) { listen := db.listen } rest db.close
