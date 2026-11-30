/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.HotRows
import Tests.PostgresCores

/-! Hot rows served (`Lanes/Web/IO/HotRows.lean`), on tasks and on loops, live. -/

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
  for _ in [0:5000] do
    if !(← batches.get).isEmpty then break
    IO.sleep 1
  let rest ← (List.range 6).mapM fun i =>
    return (Int64.ofNat (i + 2), ← IO.asTask (calls.call (Int64.ofNat (i + 2))).block)
  let mut refused := none
  for _ in [0:5000] do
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
    for _ in [0:each] do
      let r ← get port "add"
      out := r :: out
      if r.1 != 200 && r.1 != 503 then break
    return out
  let mut all := []
  for t in tasks do all := all ++ (← IO.ofExcept (← IO.wait t))
  return all

/-- On tasks, a store whose first call throws: the answers of that call and of one after it. -/
def throwing : IO (Result Int64 × Result Int64) := do
  let thrown ← IO.mkRef false
  let store : Calls (HotRows.program Tests.HotRows.adds {} {}) :=
    { call := fun qs => do
        if !(← thrown.modifyGet fun t => (t, true)) then throw (IO.userError "the store fails")
        return .committed qs }
  let cfg : HotRows.Config Unit Tests.HotRows.adds := { key := fun _ => some () }
  let calls ← HotRows.tasks cfg store
  let first ← (calls.call 1).block
  return (first, ← (calls.call 2).block)

/-- A store on loops that holds each call until its core's next tick, and records the core and
the number of calls of each batch, and whether it is of `add`s. -/
def holding (log : IO.Ref (Array (Nat × Nat × Bool))) : Cores.Backend (List Ask) (List String) :=
  fun seat => do
    let pending ← IO.mkRef (#[] : Array (Call (List Ask)))
    return {
      call := fun c => do
        log.modify (·.push (seat.index, c.request.length, c.request.all (· matches .add)))
        pending.modify (·.push c)
      ready := fun _ _ => pure ()
      tick := do
        for c in ← pending.modifyGet fun cs => (cs, #[]) do
          seat.reply { id := c.id, result := .committed (c.request.map fun _ => "1") }
      wakeAt := pure none
      stop := pure () }

def onHolding (waiting_max : Nat) : IO (Array (Nat × Nat × Bool) × List (Nat × String)) := do
  let log ← IO.mkRef #[]
  let server ← serveHotRowsCores asks (hot waiting_max) (holding log)
    { port := 0, cores := 2, gate := { requestTimeout_ms := 5000 } }
  let some port := server.port | return (#[], [])
  let answers ← burst port 16 10
  let count ← get port "count"
  server.stop.block
  return (← log.get, count :: answers)

/-- Every request committed, each with its own count, and the count is the requests. -/
def allApart (answers : List (Nat × String)) (count : Nat × String) : Bool :=
  answers.all (·.1 == 200)
    && (answers.map (·.2)).eraseDups.length == answers.length
    && count == (200, s!"{answers.length}")

def onStore {S : Type} [WebStore S] (store : S) (cores : Nat) (waiting_max : Nat := 8192) :
    IO (Option (Http.Served × List (Nat × String) × (Nat × String))) := do
  let .ok server ← (serveHotRows asks store program (hot waiting_max)
    { port := 0, cores, gate := { requestTimeout_ms := 5000 } }).block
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
  let thrown ← throwing
  let (held, heldAnswers) ← onHolding 8192
  let (_, refusedAnswers) ← onHolding 0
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
    ("hot rows on tasks: a store call that throws answers its batch unknown, and the key goes on",
      thrown == (.unknown, .committed 2)),
    ("hot rows on two loops: every batch of a key runs on the core its hash names, calls from both cores",
      !held.isEmpty && held.all fun (core, _, keyed) => !keyed || core == HotRows.owner 2 ()),
    ("hot rows on two loops: calls queued behind a held one run as one batch, and every request is answered",
      held.any (fun (_, n, _) => n > 1) && heldAnswers.all (·.1 == 200)),
    ("hot rows on two loops: with no queue, requests that find their key busy are refused",
      refusedAnswers.any (·.1 == 503) && refusedAnswers.all fun (s, _) => s == 200 || s == 503) ]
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
    ("hot rows on two loops of postgres: 321 requests ran in fewer transactions", decide (calls < 321)) ]

end Tests.HotRowsLive
