import Counter.Web
import Lanes.Services.Sqlite.IO.App

/-!
`counter [--memory] [port]`. Serves on `--memory`, `DATABASE_URL=sqlite:PATH`, or PostgreSQL
(`DATABASE_URL` / `PG*` / `LANES_DB_*`), verifying `CounterDb.schema` before listening.
-/

def main (args : List String) : IO UInt32 :=
  Lanes.App.run "counter" Counter.CounterDb.schema
    Counter.Web.router (Counter.cmdHandler {}) args
