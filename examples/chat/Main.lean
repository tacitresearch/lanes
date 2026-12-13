import Chat.Migrations
import Chat.Web
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`chat [--memory] [port]`: a chat room whose page stays current on a live route with immediate
read-your-writes. Open `http://127.0.0.1:8080/` in two windows. With `--memory` its lines are in
the store in memory, and with `DATABASE_URL=sqlite:PATH` in SQLite, reaching the windows on this
process. Else they are in PostgreSQL, named by `DATABASE_URL` or libpq's variables
(`Postgres.Client.fromEnv`), and reach the windows on every instance on that database, which share
the key in `CHAT_LIVE_KEY` or `LANES_LIVE_KEY` (`docs/DEPLOY.md`). Given none, it refuses to start
and says so (`Db.Choice.of`).
-/

open Lanes Chat

private def chatEnvReader : Environment.Reader App.EnvConfig := do
  let base ← App.envReader
  let chatKey ← Environment.key? "CHAT_LIVE_KEY"
    (doc := "Shared signing key for multi-instance /_lanes/live (alias for LANES_LIVE_KEY): at least 32 bytes of text.")
  return { base with liveKey := base.liveKey.orElse fun _ => chatKey }

def main (args : List String) : IO UInt32 := do
  let env ← Environment.load chatEnvReader "chat"
  App.run
    { name := "chat", schema := ChatDb.schema, migrations, spec, router := Web.router
      stores := [Postgres.App.store, Sqlite.App.store], env := some env }
    args
