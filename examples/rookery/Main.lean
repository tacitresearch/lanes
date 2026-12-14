import Rookery.Migrations
import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`rookery [--memory] [port]`.

Serves in memory (`--memory`), on SQLite (`DATABASE_URL=sqlite:PATH`), or on PostgreSQL
(`DATABASE_URL`, `PG*`, `LANES_DB_*`). It runs the migrations and refuses to start on tables that
differ from `RookeryDb.schema`. Its settings are variables (`Serve.setup`): on SQLite and
PostgreSQL it refuses to start without `ROOKERY_KEY` and `ROOKERY_PEPPER` (`Serve.Setup.secrets`).
-/

open Lanes Rookery

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load Serve.setup "rookery" args
  let base : App.Config RookeryDb RookeryError Cmd :=
    { name := "rookery", schema := RookeryDb.schema, migrations, writes := writes s.config
      stores := [Postgres.App.store (live := { poll_ms := 30 }), Sqlite.App.store]
      env := some s.env }
  let choice ← match ← base.choice s.env args with
    | .ok choice => pure choice
    | .error why => IO.eprintln s!"rookery: not started: {why}"; return 1
  let (key, pepper) ← match s.secrets choice with
    | .ok (.kept key pepper) => pure (key, pepper)
    | .ok (.lost key pepper) =>
      -- The passwords of the store in memory end with the process, as a pepper made at its start does.
      let made ← Hmac.Key.fresh
      pure (← App.keyOrFresh "rookery" "ROOKERY_KEY" key, pepper.getD ⟨made.bytes, made.long⟩)
    | .error problems =>
      for p in problems do IO.eprintln s!"rookery: not started: {p.render}"
      return 1
  let mkSettings (origin : String) : Web.Settings :=
    { keys := .of key
      password := { cost := s.cost, pepper := pepper.val }
      origin
      secure := Http.Origin.isSecure origin }
  App.run
    { base with
      router := fun origin => Web.router s.config (mkSettings origin)
      -- Its options are the live updates' alone, which a worker-only replica (no origin) has not.
      options := fun ctx base => match ctx.origin with
        | some origin => Serve.routerOptions s.config (mkSettings origin) base
        | none => base }
    args
