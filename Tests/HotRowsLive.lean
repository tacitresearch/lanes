/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.HotRows
import Tests.PostgresCores

/-!
Hot rows served (`Lanes/Web/IO/HotRows.lean`): on tasks, with a store that holds its first
call until it is let go, the calls queued behind it run as one batch; on two loops of the store
in memory and, with `LANES_POSTGRES`, of PostgreSQL, requests at once from many connections for
one row all commit, each with its own answer, and a full queue refuses.
-/

namespace Tests.HotRowsLive

open Lanes Lanes.Db Lanes.Http Lanes.Postgres Std.Async
open Tests.PostgresStore (Ask asked queries tallies)
open Tests.PostgresCores (asks get)

def program : Program Ask String := { schema := [tallies.table], handler := asked, queries }

def hot (waiting_max : Nat := 8192) : HotRows.Config Unit program :=
  { key := fun | .add => some () | .count | .mode | .modeOfTransaction => none
    bounds := { waiting_max } }

/-- On tasks: a first call held by the store, then six more at once behind it, for a queue of
five. The batches the store was given, and the answers of the six. -/
def queued : IO (List (List Int64) × List (Int64 × Result Int64)) := do
  let batches ← IO.mkRef ([] : List (List Int64))
  let gate ← IO.Promise.new (α := Unit)
  let store : Calls (HotRows.program Tests.HotRows.adds {} { waiting_max := 5 }) :=
    { call := fun qs => do
        let first ← batches.modifyGet fun bs => (bs.isEmpty, bs ++ [qs])
        if first then discard <| await gate.result?
        return .committed qs }
  let cfg : HotRows.Config Unit Tests.HotRows.adds := { key := fun _ => some (), bounds := { waiting_max := 5 } }
  let calls ← HotRows.tasks cfg store
  let held ← IO.asTask (calls.call 1).block
  repeat
    if !(← batches.get).isEmpty then break
    IO.sleep 1
  let rest ← (List.range 6).mapM fun i =>
    return (Int64.ofNat (i + 2), ← IO.asTask (calls.call (Int64.ofNat (i + 2))).block)
  -- The one refused answers at once; the five held wait for the gate.
  let mut refused := none
  repeat
    for (q, t) in rest do
      if ← IO.hasFinished t then refused := some q
    if refused.isSome then break
    IO.sleep 1
  gate.resolve ()
  discard <| IO.wait held
  let mut answers := []
  for (q, t) in rest do answers := answers ++ [(q, ← IO.ofExcept (← IO.wait t))]
  return (← batches.get, answers)

/-- `threads` connections at once, each asking `add` `each` times one after another: every
status and body. -/
def burst (port : UInt16) (threads each : Nat) : IO (List (Nat × String)) := do
  let tasks ← (List.range threads).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut out := []
    for _ in [0:each] do out := (← get port "add") :: out
    return out
  let mut all := []
  for t in tasks do all := all ++ (← IO.ofExcept (← IO.wait t))
  return all

/-- Every request committed, each with its own count, and the count is the requests. -/
def allApart (answers : List (Nat × String)) (count : Nat × String) : Bool :=
  answers.all (·.1 == 200)
    && (answers.map (·.2)).eraseDups.length == answers.length
    && count == (200, s!"{answers.length}")

def onStore {S : Type} [WebStore S] (store : S) (cores : Nat) (waiting_max : Nat := 8192) :
    IO (Option (Http.Served × List (Nat × String) × (Nat × String))) := do
  let .ok server ← (serveHotRows asks store program (hot waiting_max) { port := 0, cores }).block
    | return none
  let some port := server.port | return none
  let answers ← burst port 16 20
  let count ← get port "count"
  let served := server.served
  server.stop.block
  return some (served, answers, count)

def live : IO (List (String × Bool)) := do
  let (batches, answers) ← queued
  let memory ← onStore (← Memory.Database.new) 2
  let small ← onStore (← Memory.Database.new) 2 (waiting_max := 0)
  let here := [
    ("hot rows on tasks: of six calls at once behind a running one, the five a queue holds run as one batch",
      match batches with
      | [[1], second] =>
        second.length == 5 && (second ++ (answers.filter (·.2 == .failed .unavailable)).map (·.1)).mergeSort (· ≤ ·) == [2, 3, 4, 5, 6, 7]
      | _ => false),
    ("hot rows on tasks: each call is answered its own result, and the one past a full queue is refused",
      (answers.filter (·.2 == .failed .unavailable)).length == 1
        && answers.all fun (q, r) => r == .committed q || r == .failed .unavailable),
    ("hot rows on two loops in memory: 320 requests at once for one row each commit with their own count",
      match memory with
      | some (served, answers, count) => served == .loops 2 && allApart answers count
      | none => false),
    ("hot rows on two loops in memory: with no queue, a request that finds its key busy is refused and changes nothing",
      match small with
      | some (_, answers, count) =>
        let committed := answers.filter (·.1 == 200)
        answers.all (fun (s, _) => s == 200 || s == 503) && count == (200, s!"{committed.length}")
      | none => false) ]
  let some (host, port) ← Tests.PostgresLive.server
    | return here ++ (← Lanes.Testing.skip "hot rows on postgres" .postgres)
  let cfg := Tests.PostgresLive.config host port "lanes_trust" none
  let errors ← (Tests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return here ++ [(s!"hot rows on postgres: the table is created: {errors}", false)]
  let counts ← Counts.new
  let db : Database := { pool := ← Pool.new cfg { max := 4 }, counts := some counts }
  let postgres ← onStore db 2
  let calls := ((← counts.read).get "all").calls
  IO.eprintln s!"hot rows on postgres: 321 requests ran in {calls} transactions"
  return here ++ [
    ("hot rows on two loops of postgres: 320 requests at once for one row each commit with their own count",
      match postgres with
      | some (served, answers, count) => served == .loops 2 && allApart answers count
      | none => false),
    ("hot rows on two loops of postgres: the store ran no more transactions than requests", decide (calls ≤ 321)) ]

end Tests.HotRowsLive
