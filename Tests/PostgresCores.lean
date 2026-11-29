/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresStore

/-!
The typed store's driver on a core's loop (`Lanes/Services/Postgres/IO/Core.lean`) against a
live PostgreSQL, with `LANES_POSTGRES` set: the stores of `Tests/PostgresStore.lean`, served by
`Postgres.Typed.serve` on one loop and asked over HTTP.

A transaction commits and a query reads it, a query's attempt is read only, calls take ids of
two blocks in turn, writes of one row from two connections at once lose no update, and the
counts of the core are the store's.
-/

namespace Tests.PostgresCores

open Lanes Lanes.Db Lanes.Http Lanes.Postgres
open Tests.PostgresStore (Ask asked queries given ids)

def asks : Bridge (Relay.sig Ask String) where
  decode id request :=
    match request.path with
    | ["add"] => .ok (.request id .add)
    | ["count"] => .ok (.request id .count)
    | ["mode"] => .ok (.request id .mode)
    | ["modeOfTransaction"] => .ok (.request id .modeOfTransaction)
    | _ => .error (.text "not found\n" 404)
  encode
    | .answered id a => some (id, .text a)
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

def gives : Bridge (Relay.sig Unit (List Int64)) where
  decode id _ := .ok (.request id ())
  encode
    | .answered id a => some (id, .text s!"{a}")
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

def get (port : UInt16) (path : String) : IO (Nat × String) := do
  let r ← Client.fetch port { method := .get, path := [path] }
  return (r.status, (String.fromUTF8? r.body).getD "")

/-- `n` requests for `add`, one after another on connections of its own: how many committed. -/
def adds (port : UInt16) (n : Nat) : IO Nat := do
  let mut committed := 0
  for _ in [0:n] do
    if (← get port "add").1 == 200 then committed := committed + 1
  return committed

def live : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server
    | return [("postgres on a loop: skipped, LANES_POSTGRES is not set", true)]
  let cfg := Tests.PostgresLive.config host port "lanes_trust" none
  let errors ← (Tests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres on a loop: the table is created: {errors}", false)]
  let counts ← Typed.Counts.new
  let store : Typed.Store Ask String :=
    { pool := ← Pool.new cfg { max := 2 }, handler := asked, queries, counts := some counts
      kind := fun q => if q matches .add then "add" else "asked" }
  let onLoop := (store.loopAddress?.isSome && Typed.onLoops {} false)
  let server ← (Typed.serve asks store { port := 0, cores := 1 }).block
  let some at_ := server.port | return [("postgres on a loop: the server reports its port", false)]
  let added ← get at_ "add"
  let counted ← get at_ "count"
  let mode ← get at_ "mode"
  let modeOfTransaction ← get at_ "modeOfTransaction"
  let first ← IO.asTask (prio := .dedicated) (adds at_ 20)
  let second ← adds at_ 20
  let committed := second + (← IO.ofExcept (← IO.wait first))
  let after ← get at_ "count"
  let tally := (← counts.read).get "add"
  server.stop.block
  let giving : Typed.Store Unit (List Int64) :=
    { pool := ← Pool.new cfg { max := 2 }, handler := given, ids := ← Typed.Source.new ids }
  let server ← (Typed.serve gives giving { port := 0, cores := 1 }).block
  let some at_ := server.port | return [("postgres on a loop: the server reports its port", false)]
  let mut given := []
  for _ in [0:8] do given := given ++ [(← get at_ "ids").2]
  server.stop.block
  return [
    ("postgres on a loop: a store in the clear at an address is served on loops", onLoop),
    ("postgres on a loop: a transaction commits, and a query reads what it wrote",
      added == (200, "1") && counted == (200, "1")),
    ("postgres on a loop: a query's call runs in a read-only transaction, and a transaction's does not",
      mode == (200, "on") && modeOfTransaction == (200, "off")),
    ("postgres on a loop: writes of one row from two connections at once lose no update",
      after == (200, s!"{1 + committed}") && committed ≥ 20),
    ("postgres on a loop: the counts are the core's: every call, its attempts and the commits",
      tally.calls == 41 && tally.committed == 1 + committed && tally.calls ≤ tally.attempts
        && tally.attempts == tally.committed + tally.conflicts),
    ("postgres on a loop: calls one after another take ids of two blocks in turn, a block fetched when one is used up",
      given == ["[1, 2]", "[5, 6]", "[3, 4]", "[7, 8]", "[9, 10]", "[13, 14]", "[11, 12]", "[15, 16]"]) ]

end Tests.PostgresCores
