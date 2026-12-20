import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`rookery [--memory] [port]`.

Serves in memory (`--memory`), on SQLite (`DATABASE_URL=sqlite:PATH`), or on PostgreSQL
(`DATABASE_URL`, `PG*`, `LANES_DB_*`). It runs the migrations and refuses to start on tables that
differ from `RookeryDb.schema`. Its settings are variables (`Rookery.setup`): on SQLite and
PostgreSQL it refuses to start without `ROOKERY_KEY` and `ROOKERY_PEPPER` (`Serve.needs`).
-/

open Lanes Rookery

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "rookery" args
  App.run { Serve.app s with stores := [Postgres.App.store, Sqlite.App.store] } args
