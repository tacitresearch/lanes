import Chat.Web
import Lanes.Services.Postgres

/-!
`chat [--memory] [port]`: a chat room whose page stays current on a live route with immediate
read-your-writes. Open `http://127.0.0.1:8080/` in two windows. With `--memory` its lines are in
the store in memory, and reach the windows on this process. Else they are in PostgreSQL, named by
`DATABASE_URL` or libpq's variables (`Postgres.Client.fromEnv`), and reach the windows on every
instance on that database, which share the key in `CHAT_LIVE_KEY` or `LANES_LIVE_KEY`
(`docs/DEPLOY.md`). Given neither, it refuses to start and says both (`Db.Choice.of`).
-/

open Lanes Chat

private def chatEnvReader : Environment.Reader Http.App.EnvConfig := do
  let base ← Http.App.envReader
  let chatKey ← Environment.secret? "CHAT_LIVE_KEY"
    (doc := "Shared HMAC key for multi-instance /_lanes/live (alias for LANES_LIVE_KEY).")
  return { base with liveKey := base.liveKey.orElse fun _ => chatKey }

def main (args : List String) : IO UInt32 := do
  let env ← Environment.load chatEnvReader "chat"
  App.run "chat" ChatDb.schema (Web.router ·) cmdHandler ChatCmd.kind args
    (postgres := some (Postgres.App.backend ChatDb.schema postgresMigrations))
    (liveTables := liveTables)
    (envOverride := some env)
