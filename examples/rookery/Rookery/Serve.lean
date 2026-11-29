import Rookery.Web
import Lanes.Services.Postgres

/-!
# Serving rookery

The gate, and behind it each request's transaction run on PostgreSQL by the typed store's
driver (`Postgres.Typed.serve`), after the migrations not yet run and a check that the tables
and the sequence of ids are the declared ones (`Postgres.Typed.prepare`). The requests that only
read (`Rookery.queries`) run read only. `arrive` gives `Web.arrive` the time, 16 random bytes
and, for a log-in, the hash stored for its name, read in a transaction of its own; it decides
nothing (rule 3.9). The log-in's own transaction aborts when the hash stored by then is another
(`Rookery.logIn_against`), and the log-in is answered `503`.
-/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  server : ServerConfig
  postgres : Postgres.Client.Config
  /-- Each a file's name and its text. -/
  migrations : List (String × String)

/-- The sequence the ids of posts and sessions are drawn from, which a migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def storedHash (n : String) : Query (Option String) := do
  return (← members.query.get [.text n]).map (·.hash)

def hashOf : Handler String (Option String) where
  txn n := (storedHash n).txn

abbrev Site (d : Deployment) := admittedFronted (Relay.system Ask Response) (Web.bridge d.settings)

/-- What a request needs before it enters: the time, a salt, and a log-in's stored hash. A log-in
whose hash cannot be read is answered `503`. -/
def arrive (s : Web.Settings) (hashes : Postgres.Typed.Store String (Option String))
    (r : Http.Request) : IO (Except Http.Response Http.Request) := do
  let now_s := (← Log.wallMs) / 1000
  let salt ← Lanes.randomBytes 16
  let name := if (Web.Routes.logIn.match? r).isSome then r.field? "name" else none
  match name with
  | none => return .ok (Web.arrive s now_s salt none r)
  | some n =>
    match ← (hashes.call n).block with
    | .committed stored => return .ok (Web.arrive s now_s salt stored r)
    | _ => return .error (Http.Response.text "rookery is not available; try again.\n" 503)

/-- Serve, or the problems that stop it: a database that cannot be reached, a migration that
fails, tables other than the declared ones, or a sequence other than `ids`. -/
def start (d : Deployment) : Async (Except (List String) (Server (Site d))) := do
  let problems ← Postgres.Typed.prepare d.postgres (schema d.config) d.migrations [ids]
  unless problems.isEmpty do return .error problems
  let pool ← Postgres.Pool.new d.postgres
  let store : Postgres.Typed.Store Ask Response :=
    { pool, handler := handler d.config, ids := ← Postgres.Typed.Source.new ids
      queries := queries d.config }
  let hashes : Postgres.Typed.Store String (Option String) :=
    { pool, handler := hashOf, queries := fun n => some ⟨storedHash n, fun _ => rfl⟩ }
  return .ok (← Postgres.Typed.serve (Web.bridge d.settings) store
    { d.server with streams := some Web.streams } (arrive := some (arrive d.settings hashes)))

end Rookery.Serve
