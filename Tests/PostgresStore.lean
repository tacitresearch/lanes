/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresLive

/-!
The typed store's driver (`Lanes/Services/Postgres/IO/Db.lean`) on a real PostgreSQL, when
`LANES_POSTGRES` names one. At `SERIALIZABLE` a call that conflicts with a transaction that
is committing is rolled back, and the driver waits (`Retry.backoff_ms`) before it tries again,
so that the other has committed. Tried again at once, every attempt meets it still committing,
and the call spends its attempts in a few milliseconds and fails: a request answered `503` while
nothing was wrong.

The other transaction here read one row and wrote another, and is prepared (`PREPARE
TRANSACTION`, which `scripts/postgres-test-server` allows), so PostgreSQL can no longer cancel
it: the call, which reads the row it wrote and writes the row it read, is the one rolled back.
-/

namespace Tests.PostgresStore

open Lanes Lanes.Db Lanes.Postgres Std.Async

lanes_data structure Tally where
  name : String
  count : Int64
  deriving DecidableEq, Repr
  table tallies key name

/-- `a` set to one more than `b`. -/
def follow : Handler Unit Int64 where
  txn _ := do
    let b := ((← tallies.get [.text "b"]).map (·.count)).getD 0
    let _ ← tallies.upsert { name := "a", count := b + 1 }
    return b + 1

def exec (s : Session) (sql : String) : Async Reply :=
  s.exec (.statement { sql })

/-- How long the other transaction stays prepared: less than the driver's first waits together. -/
def held_ms : Nat := 30

/-- `follow` while a transaction that read `a` and wrote `b` is prepared, as a transaction is
while its `COMMIT` is written to disk, and committed `held_ms` later: the call's result, and
whether the other committed; `none` if the server allows no prepared transactions. -/
def againstCommitting (cfg : Client.Config) (store : Typed.Store Unit Int64) :
    Async (Option (Result Int64 × Bool)) := do
  let .ok other ← connect cfg | return some (.failed .unavailable, false)
  discard <| other.exec (.begin .serializable)
  discard <| exec other "SELECT count FROM tallies WHERE name = 'a'"
  discard <| exec other "UPDATE tallies SET count = 7 WHERE name = 'b'"
  unless (← exec other "PREPARE TRANSACTION 'lanes_store_test'") matches .rows _ do
    other.close
    return none
  let call ← async (store.call ())
  Std.Async.sleep (.ofNat held_ms)
  let committed := (← exec other "COMMIT PREPARED 'lanes_store_test'") matches .rows _
  other.close
  return some (← await call, committed)

def reset (cfg : Client.Config) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return ["cannot connect"]
  | .ok s =>
    discard <| exec s "ROLLBACK PREPARED 'lanes_store_test'"
    discard <| exec s "DROP TABLE IF EXISTS tallies"
    let errors ← Typed.create s [tallies.table]
    discard <| exec s "INSERT INTO tallies (name, count) VALUES ('a', 0), ('b', 0)"
    s.close
    return errors

def live : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server
    | return [("postgres store: skipped, LANES_POSTGRES is not set", true)]
  let cfg := Tests.PostgresLive.config host port "lanes_trust" none
  let errors ← (reset cfg).block
  unless errors.isEmpty do return [(s!"postgres store: the table is created: {errors}", false)]
  let pool ← Pool.new cfg
  let some (followed, otherCommitted) ← (againstCommitting cfg { pool, handler := follow }).block
    | return [("postgres store: skipped, the server allows no prepared transactions", true)]
  return [("postgres store: a call that conflicts with a transaction that is committing waits, \
      and commits after it, reading what it wrote", otherCommitted && followed == .committed 8)]

end Tests.PostgresStore
