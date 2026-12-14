import Chat.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`chat [--memory] [port]`: a chat room whose page stays current on a live route. A line said is
in the page fetched after it (the `303` a form without htmx is answered); to htmx, which is
answered an empty form, the page's live region shows it when the commit is announced.

It reads its settings once (`setup`), then serves its lines in memory (`--memory`), in SQLite
(`DATABASE_URL=sqlite:PATH`), reaching the windows on this process, or in PostgreSQL
(`DATABASE_URL`, `PG*`), reaching the windows on every instance on that database, which share the
key in `LANES_LIVE_KEY` (`docs/DEPLOY.md`). Given none, it refuses to start and says so.
`chat --env-example` prints the variables it reads.
-/

open Lanes Chat

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "chat" args
  App.run { Serve.app s with stores := [Postgres.App.store, Sqlite.App.store] } args
