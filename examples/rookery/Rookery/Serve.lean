import Rookery.Web

/-!
# Serving rookery

The gate, and behind it each request's transaction run on the store `main` chose
(`Http.serveProgram`), once the store has refused nothing of the program. The requests that
only read (`Rookery.queries`) run read only. `arrive` gives `Web.entered` 16 random bytes and
what reading the hash `Web.hashToRead` names gave, read in a transaction of its own, a call of a
second program on the same store (`hashes`); it
decides nothing (rule 3.9). The log-in's own transaction aborts when the hash stored by then is
another (`Rookery.logIn_against`), and the log-in is answered `503`.

Beside them, the feed's calls run as a third program (`Feed.program`) under a fan-out with no
connections: it numbers what the requests wrote and reads the feed's head, and a pull of the
timeline's stream that the head says has nothing new is answered without the store
(`Web.pulled`, `ServerConfig.pulled`).
-/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  server : ServerConfig
  /-- How often the fan-out numbers and reads the feed when nothing hints it. -/
  wake_ms : Nat := 1000
  /-- Events numbered at a time. -/
  batch_max : Nat := 64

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

/-- A delivery to no connection: the fan-out of the timeline holds none. -/
def noDelivery : Delivery Unit String := { send := fun _ _ => pure (), close := fun _ => pure (), resync := fun _ => pure () }

/-- Serve on `store`, hinted by `wait` that something was written, or the problems that stop it,
which the store gives: on PostgreSQL a database that cannot be reached, a migration that fails,
tables other than the declared ones, or a sequence of ids other than the one declared. -/
def start {S : Type} [WebStore S] (store : S) (d : Deployment) (wait : Nat → Async Bool) :
    Async (Except (List String) Running) := do
  let hashCalls ← match ← Db.Store.start store hashes with
    | .ok calls => pure calls
    | .error problems => return .error problems
  let feedCalls ← match ← Db.Store.start store feed.program with
    | .ok calls => pure calls
    | .error problems => return .error problems
  let fanout ← Fanout.start {} 16 (Fanout.reads feed feedCalls rfl (fun _ => rfl))
    (Fanout.sequencer feed feedCalls rfl (fun _ => rfl) d.batch_max) noDelivery wait d.wake_ms
  let pulled (r : Http.Request) : BaseIO (Option Http.Response) := do
    return Web.pulled (← fanout.head) r
  serveProgram (Web.bridge d.settings) store (program d.config)
    { d.server with streams := some Web.streams, pulled := some pulled }
    (arrive := some (arrive d.settings hashCalls))

end Rookery.Serve
