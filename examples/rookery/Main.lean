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

-- The template's `App.run`, after one step: which secrets rookery needs depends on the store
-- `App.run` will choose (both, unless it is the store in memory), so they are settled first.
def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "rookery" args
  let stores := [Postgres.App.store, Sqlite.App.store]
  let some secrets ← Serve.secrets s stores args | return 1
  App.run { Serve.app s secrets with stores } args
