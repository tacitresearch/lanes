import Chat.Web
import Lanes.Services.Postgres

/-!
`chat [--memory] [port]`: a chat room over WebSockets. Open `http://127.0.0.1:8080/` in two
windows. With `--memory` its lines are in the store in memory, and reach the members of this
process. Else they are in PostgreSQL, named by `DATABASE_URL` or libpq's variables
(`Postgres.Client.fromEnv`), and reach the members of every instance on that database. Given
neither, it refuses to start and says both (`Db.Choice.of`).
-/

open Lanes Lanes.Db Chat Chat.Web Std.Async

def serve (args : List String) (calls : Calls program) (wait : Nat → Async Bool) : IO UInt32 := do
  let port := (args.head? >>= String.toNat?).getD 8080
  let offer ← IO.mkRef (none : Option (Request → BaseIO Bool))
  let wired ← Serve.wire {} {} calls wait fun x => do
    match ← offer.get with
    | some give => give x
    | none => pure false
  let app : Http.App := .actors (system {}) bridge
    { upgrade := some ws.upgrade, onOutput := wired.onOutput, onStart := (offer.set <| some ·) }
  let .ok server ← (Http.serve app (serverConfig port.toUInt16)).block
    | throw (IO.userError "chat: not started")
  IO.println s!"chat listening on http://127.0.0.1:{server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block server.wait
  return 0

def refused (problems : List String) : IO UInt32 := do
  IO.eprintln "chat: not started: the store is not ready, or its tables are not as declared:"
  for p in problems do IO.eprintln s!"  {p}"
  return 1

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
    match ← (db.start program).block with
    | .error problems => refused problems
    | .ok calls => serve rest calls db.written.wait
  | .ok (.database, rest) =>
    let client ← Postgres.Client.fromEnv conninfo
    let some channel := Postgres.Listen.Channel.of? feed.name
      | IO.eprintln s!"chat: not started: {feed.name} is not a channel"; return 1
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations := [migration], source := some (← Postgres.Typed.Source.new {}) }
    match ← (db.start program).block with
    | .error problems => refused problems
    | .ok calls =>
      let listener ← Postgres.Listen.start { client, channel, retry_ms := 1000 }
      serve rest calls listener.wait
