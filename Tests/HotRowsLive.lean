/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.HotRows
import Tests.PostgresCores

/-! Hot rows served (`Lanes/Web/IO/HotRows.lean`) on loops, live. -/

namespace Tests.HotRowsLive

open Lanes Lanes.Db Lanes.Http Lanes.Postgres Std.Async
open Tests.PostgresStore (Ask asked queries tallies)
open Tests.PostgresCores (asks get)

def program : Program Ask String := { schema := [tallies.table], handler := asked, queries }

def hot (waiting_max : Nat := 8192) : HotRows.Config Unit program :=
  { key := fun | .add => some () | .count | .mode | .modeOfTransaction => none
    bounds := { waiting_max } }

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
  let server ← Http.serve (.hotBackend (hot waiting_max) (holding log) asks)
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

/-- A store whose calls no loop drives: they run on offload threads. -/
structure Undriven (S : Type) where
  store : S

instance {S : Type} [WebStore S] : WebStore (Undriven S) where
  lifetime u := Db.Store.lifetime u.store
  start u p := Db.Store.start u.store p
  loops _ _ := .error "the test drives no loop"
  metrics u := WebStore.metrics u.store

/-- A store whose driver serves at most one core. -/
structure Capped (S : Type) where
  store : S

instance {S : Type} [WebStore S] : WebStore (Capped S) where
  lifetime u := Db.Store.lifetime u.store
  start u p := Db.Store.start u.store p
  loops u p := (WebStore.loops u.store p).map fun l => { l with cores_max := some 1 }
  metrics u := WebStore.metrics u.store

/-- On a store whose driver serves at most one core, a server asked for two runs on one, with
hot rows and without. -/
def capped : IO (List (String × Bool)) := do
  let store : Capped Memory.Database := { store := ← Memory.Database.new }
  let .ok plain ← (Http.start store program).block
    | return [("a store's cores_max: the program starts", false)]
  let server ← Http.serve (.store plain asks) { port := 0, cores := 2 }
  let some port := server.port | return [("a store's cores_max: the port", false)]
  let added ← get port "add"
  server.stop.block
  let .ok hot ← (Http.startHot store program (hot 8192)).block
    | return [("a store's cores_max: the program starts with hot rows", false)]
  let hotServer ← Http.serve (.store hot asks) { port := 0, cores := 2 }
  let some hotPort := hotServer.port | return [("a store's cores_max: the port", false)]
  let hotAdded ← get hotPort "add"
  hotServer.stop.block
  return [("a store's cores_max caps the loops a server asked for two runs on, with hot rows and without",
    server.cores == 1 && added.1 == 200 && hotServer.cores == 1 && hotAdded.1 == 200)]

/-- `x`'s value if it ends within `ms`; else `none`, and `x` is left running. -/
def within {α : Type} (ms : Nat) (x : IO α) : IO (Option α) := do
  let t ← IO.asTask (prio := .dedicated) x
  let deadline := (← IO.monoMsNow) + ms
  while !(← IO.hasFinished t) && (← IO.monoMsNow) < deadline do IO.sleep 10
  if ← IO.hasFinished t then
    match t.get with
    | .ok a => return some a
    | .error _ => return none
  else return none

/-- Calls on offload threads, `offload_max` of them, each waiting until all have started: they
end only if as many threads run them as calls may be in flight (`Cores.offloadedConfig`). -/
def offloadedAtOnce : IO (List (String × Bool)) := do
  let begun ← IO.mkRef 0
  let calls : Calls program := { call := fun _ => do
    begun.modify (· + 1)
    let deadline := (← IO.monoMsNow) + 5000
    while (← begun.get) < 4 && (← IO.monoMsNow) < deadline do Std.Async.sleep 5
    return if (← begun.get) ≥ 4 then .committed "1" else .unknown }
  let server ← Cores.serveCalls calls (.error "the test asks for offload threads") asks
    { port := 0, cores := 1, offload_max := 4, gate := { requestTimeout_ms := 10000 } }
  let some port := server.port | return [("offload threads: the port", false)]
  let answers ← within 20000 (burst port 4 1)
  discard <| within 10000 server.stop.block
  return [("on offload threads, as many calls as offload_max run at once, with offloadThreads left at 1",
    answers.any fun as => as.length == 4 && as.all (·.1 == 200))]

def onStore {S : Type} [WebStore S] (store : S) (cores : Nat) (waiting_max : Nat := 8192) :
    IO (Option ((Nat × Bool × Bool) × List (Nat × String) × (Nat × String))) := do
  let .ok started ← (Http.startHot store program (hot waiting_max)).block | return none
  let server ← Http.serve (.store started asks)
    { port := 0, cores, gate := { requestTimeout_ms := 5000 } }
  let some port := server.port | return none
  let answers ← burst port 16 20
  let count ← get port "count"
  let served := (server.cores, server.offloaded.isSome, server.hot)
  server.stop.block
  return some (served, answers, count)

/-- A program started with hot rows, shared by the server and a jobs worker: the worker's calls
are one-call batches, and the server's still run in batches. -/
def shared : IO (List (String × Bool)) := do
  let counts ← Counts.new
  let store : Undriven Memory.Database := { store := ← Memory.Database.new (counts := some counts) }
  let .ok started ← (Http.startHot store program (hot 8192)).block
    | return [("hot rows shared with a worker: the program starts", false)]
  let server ← Http.serve (.store started asks)
    { port := 0, cores := 2, gate := { requestTimeout_ms := 5000 } }
  let some port := server.port | return [("hot rows shared with a worker: the port", false)]
  let worker ← IO.asTask (prio := .dedicated) do
    let mut committed := 0
    for _ in [0:20] do
      if (← (started.calls.call .add).block) matches .committed _ then committed := committed + 1
    return committed
  let answers ← burst port 16 20
  let byWorker ← IO.ofExcept (← IO.wait worker)
  let count ← get port "count"
  server.stop.block
  let calls := ((← counts.read).get "all").calls
  return [("hot rows shared with a jobs worker: its 20 calls commit beside 320 requests, each with "
      ++ "its own count, and the requests run in fewer calls of the store",
    byWorker == 20 && answers.all (·.1 == 200)
      && (answers.map (·.2)).eraseDups.length == answers.length
      && count == (200, s!"{answers.length + byWorker}") && decide (calls < 320 + 20))]

def live : IO (List (String × Bool)) := do
  let memory ← onStore (← Memory.Database.new) 2
  let undriven ← onStore ({ store := ← Memory.Database.new } : Undriven Memory.Database) 2
  let (held, heldAnswers) ← onHolding 8192
  let (_, refusedAnswers) ← onHolding 0
  let sharing ← shared
  let cappedLoops ← capped
  let atOnce ← offloadedAtOnce
  let here := sharing ++ cappedLoops ++ atOnce ++ [
    ("hot rows on two loops in memory: 320 requests at once for one row each commit with their own count",
      match memory with
      | some (served, answers, count) => served == (2, false, true) && allApart answers count
      | none => false),
    ("hot rows on two loops, the store's calls on offload threads: 320 requests at once for one "
        ++ "row each commit with their own count",
      match undriven with
      | some (served, answers, count) => served == (2, true, true) && allApart answers count
      | none => false),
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
      | some (served, answers, count) => served == (2, false, true) && allApart answers count
      | none => false),
    ("hot rows on two loops of postgres: 321 requests ran in fewer transactions", decide (calls < 321)) ]

end Tests.HotRowsLive
