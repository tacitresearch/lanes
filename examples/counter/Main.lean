import Counter.Migrations
import Counter.Web
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`counter [--memory] [port]`. Serves on `--memory`, `DATABASE_URL=sqlite:PATH`, or PostgreSQL
(`DATABASE_URL` / `PG*` / `LANES_DB_*`), running `migrations` and verifying `CounterDb.schema`
before listening.
-/

open Lanes Counter in
def main (args : List String) : IO UInt32 :=
  App.run
    { name := "counter", migrations, writes := writes {}, router := Web.router
      stores := [Postgres.App.store, Sqlite.App.store] }
    args
