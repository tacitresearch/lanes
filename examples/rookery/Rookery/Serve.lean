import Rookery.Web

/-!
# Serving rookery

The gate, and behind it each request's transaction run on the store `main` chose
(`Http.App.store`), once the store has refused nothing of the program. The requests that
only read (`Rookery.queries`) run read only. `arrive` gives `Web.entered` 16 random bytes and
what reading the hash `Web.hashToRead` names gave, read in a transaction of its own, a call of a
second program on the same store (`hashes`); it
decides nothing (rule 3.9). The log-in's own transaction aborts when the hash stored by then is
another (`Rookery.logIn_against`), and the log-in is answered `503`.

The timeline's live route (`docs/LIVE.md`) signs its tokens with the site's keys, under a purpose
of its own.
-/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  server : ServerConfig

def storedHash (n : String) : Query (Option String) := do
  return (← members.query.get [.text n]).map (·.hash)

def hashOf : Handler String (Option String) where
  txn n := (storedHash n).txn

def hashes : Program String (Option String) :=
  { schema := [members.table], handler := hashOf, queries := fun n => some ⟨storedHash n, fun _ => rfl⟩ }

abbrev Site (d : Deployment) := admittedFronted (Relay.system Ask Response) (Web.bridge d.settings)

def arrive (s : Web.Settings) (read : Calls hashes)
    (r : Http.Request) : IO (Except Http.Response Http.Request) := do
  let salt ← Lanes.randomBytes 16
  let stored ← (Web.hashToRead r).mapM fun n => (read.call n).block
  return Web.entered s salt stored r

/-- Serve on `store`; or the problems that stop it, which the store gives: on PostgreSQL a
database that cannot be reached, a migration that fails, tables other than the declared ones, or
a sequence of ids other than the one declared. -/
def start {S : Type} [WebStore S] (store : S) (d : Deployment) : Async (Except (List String) Running) := do
  let hashCalls ← match ← Db.Store.start store hashes with
    | .ok calls => pure calls
    | .error problems => return .error problems
  match ← Http.start store (program d.config) with
  | .error problems => return .error problems
  | .ok started =>
    let keys := d.settings.keys.current :: d.settings.keys.previous
    return .ok (← serve (.store started (Web.bridge d.settings) { live := { keys } })
      { d.server with arrive := some (arrive d.settings hashCalls) })

end Rookery.Serve
