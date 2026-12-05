import Chat.Serve
import Lanes.Services.Postgres

/-!
`chat [--memory] [port]`: a chat room whose page stays current on a live route. Open
`http://127.0.0.1:8080/` in two windows. With `--memory` its lines are in the store in memory, and
reach the windows on this process. Else they are in PostgreSQL, named by `DATABASE_URL` or libpq's
variables (`Postgres.Client.fromEnv`), and reach the windows on every instance on that database,
which share the key in `CHAT_LIVE_KEY` (`docs/DEPLOY.md`). Given neither, it refuses to start and
says both (`Db.Choice.of`).
-/

open Lanes Lanes.Db Chat Std.Async

def ids : Postgres.Sql.Sequence := { name := "lines_ids", block := 64 }

/-- The key the room's tokens are signed with: `CHAT_LIVE_KEY`, or one drawn now, which only this
process verifies. -/
def liveKey : IO Auth.Signer := do
  match ← IO.getEnv "CHAT_LIVE_KEY" with
  | some k => return ⟨0, Hmac.Key.of k.toUTF8⟩
  | none =>
    IO.eprintln "chat: CHAT_LIVE_KEY is not set: a key drawn now signs the live tokens, which only this process verifies"
    return ⟨0, Hmac.Key.of (← Lanes.randomBytes 32)⟩

def run {S : Type} [Http.WebStore S] (store : S) (args : List String) (wait : Nat → Async Bool)
    (after : Async Unit := pure ()) : IO UInt32 := do
  try
    let port ← match args.head? with
      | none => pure 8080
      | some raw =>
        match raw.toNat? with
        | some p =>
          if p < 65536 then pure p
          else IO.eprintln s!"chat: invalid port '{raw}' (must be 0..65535)"; return 2
        | none => IO.eprintln s!"chat: invalid port '{raw}' (must be 0..65535)"; return 2
    match ← (serve store [← liveKey] wait { port := port.toUInt16 }).block with
    | .error problems =>
      IO.eprintln "chat: not started: the store is not ready, or its tables are not as declared:"
      for p in problems do IO.eprintln s!"  {p}"
      return 1
    | .ok server =>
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
    run db rest db.written.wait
  | .ok (.database, rest) =>
    let client ← Postgres.Client.fromEnv conninfo
    let some ch := Postgres.Listen.Channel.of? channel
      | IO.eprintln s!"chat: not started: {channel} is not a channel"; return 1
    let migrations ← Postgres.Typed.readMigrations ((← IO.getEnv "LANES_MIGRATIONS").getD "migrations")
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations, source := some (← Postgres.Typed.Source.new ids) }
    let listener ← Postgres.Listen.start { client, channel := ch, retry_ms := 1000 }
    run db rest listener.wait (do listener.stop; db.close)
