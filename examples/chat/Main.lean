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
the key in `LANES_LIVE_KEY` (`docs/DEPLOY.md`). Given none, it refuses to start and says so
(`Db.Choice.of`).
-/

open Lanes Chat in
def main (args : List String) : IO UInt32 :=
  App.run
    { name := "chat", migrations, writes, router := Web.router
      stores := [Postgres.App.store, Sqlite.App.store] }
    args
