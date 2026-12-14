import Counter.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`counter [--memory] [port]`. Reads its settings once (`setup`), then serves in memory
(`--memory`), on SQLite (`DATABASE_URL=sqlite:PATH`), or on PostgreSQL (`DATABASE_URL`, `PG*`,
`LANES_DB_*`), running `migrations` and refusing to start on tables that differ from
`CounterDb.schema`. `counter --env-example` prints the variables it reads.
-/

open Lanes Counter

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "counter" args
  App.run { Serve.app s with stores := [Postgres.App.store, Sqlite.App.store] } args
