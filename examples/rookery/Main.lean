import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`rookery [--memory] [port]`.

Serves in memory (`--memory`), on SQLite (`DATABASE_URL=sqlite:PATH`), or on PostgreSQL
(`DATABASE_URL`, `PG*`, `LANES_DB_*`). It runs the migrations and refuses to start on tables that
differ from `RookeryDb.schema`. Its settings are variables (`Serve.setup`): on SQLite and
PostgreSQL it refuses to start without `ROOKERY_KEY` and `ROOKERY_PEPPER`.
-/

open Lanes Rookery

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load (Serve.setup (persistent := !args.contains "--memory")) "rookery"
  let key ← App.keyOrFresh "rookery" "ROOKERY_KEY" s.key
  -- The passwords of the store in memory end with the process, as a pepper made at its start does.
  let pepper ← match s.pepper with
    | some pepper => pure pepper
    | none => Hmac.Key.fresh
  let mkSettings (origin : String) : Web.Settings :=
    { keys := .of key
      password := { cost := s.cost, pepper := pepper.bytes }
      origin
      secure := origin.startsWith "https://" }
  App.run
    { name := "rookery", schema := RookeryDb.schema, migrations, spec := spec s.config
      router := fun origin => Web.router s.config (mkSettings origin)
      stores := [Postgres.App.store (live := { poll_ms := 30 }), Sqlite.App.store]
      env := some s.env
      options := fun ctx base => Serve.routerOptions (mkSettings ctx.origin) base }
    args
