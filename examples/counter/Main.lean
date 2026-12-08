import Counter.Web
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`counter [--memory] [port]`. Serves on `--memory`, `DATABASE_URL=sqlite:PATH`, or PostgreSQL
(`DATABASE_URL` / `PG*` / `LANES_DB_*`), verifying `CounterDb.schema` before listening.
-/

def main (args : List String) : IO UInt32 :=
  Lanes.App.run "counter" Counter.CounterDb.schema
    Counter.Web.router (Counter.cmdHandler {}) Counter.Cmd.kind args
    (postgres := some (Lanes.Postgres.App.backend Counter.CounterDb.schema))
    (sqlite := some (Lanes.Sqlite.App.backend Counter.CounterDb.schema))
