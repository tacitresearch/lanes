/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Pg

/-!
A call whose connection is lost at a chosen request, on a real PostgreSQL (`oracles/postgres`,
the oracle `faults`). One attempt of a call at random runs a round trip at a time, and at its
`at`-th request one of three things happens (`Fault`): the client closes its socket once the
request is sent, the server's backend is ended (`pg_terminate_backend`) before the request is
sent, or it is ended once the request is sent. `COMMIT` is one of the requests.

Once the backend is gone, every row is read, and the run is checked against the model
(`Pg.allows`): a call answered committed took effect, one answered failed did not, and one
answered unknown did either. A call is answered unknown only when the last request it sent was
its `COMMIT`, and one whose backend was ended before that `COMMIT` was sent never took effect.

Not established: where inside `COMMIT` a fault landed. A closed socket or an ended backend
after `COMMIT` is sent leaves a result that took effect or did not, and the oracle cannot tell a
`COMMIT` that never reached the backend from one ended while it ran. A call is one attempt on
the oracle's own connection, so the driver's new attempt after a lost connection
(`Retry.next`, `Lanes/Services/Postgres/IO/Core.lean`) is not run here.

The first runs are kept in `oracles/postgres/faults.jsonl`, and `lake test` checks them against
the model again.
-/

namespace LanesTests.Oracle.Service.Faults

open Lanes.Db Lanes.Db.Sql LanesTests.Oracle.Service.Pg
open Lanes (Json)
open LanesTests.Oracle.Service.Typed (Out Gen)

inductive Fault where
  /-- The client closes its socket once the request is sent, after waiting `ms`. -/
  | cut (ms : Nat)
  /-- The backend is ended before the request is sent. -/
  | endedBefore
  /-- The backend is ended once the request is sent. -/
  | endedAfter
  deriving Repr, Inhabited

structure Outcome where
  events : List Event
  result : Lanes.Db.Outcome String (List Out)
  /-- Whether the fault happened: a call of fewer requests ends before it. -/
  happened : Bool
  /-- Whether the last request sent was `COMMIT`. -/
  atCommit : Bool
  /-- Whether the rows read after are the ones the call's transaction leaves, when those differ
  from the ones before it. -/
  tookEffect : Option Bool
  /-- The fault, the request it was at, and the replies the call had. -/
  how : String
  fault : Fault
  steps : List Step

def atCommit (c : Client) : IO Bool := do
  let some r ← c.running.get | return false
  return r.doing matches .sent _ _ true

def gone (admin : Wire) (pid : String) : IO Unit := do
  for _ in [0:5000] do
    if (← admin.rows "SELECT count(*)::text FROM pg_stat_activity WHERE pid = $1::int" [some pid]) == [[some "0"]] then return
    IO.sleep 1
  throw (IO.userError s!"the backend {pid} did not end")

def faulted (host : String) (port : UInt16) (keeper : Client) (seed : Nat) : IO Outcome := do
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let admin ← keeper.connection
  empty admin
  let setup ← call g [ints, uniques] 6 false
  let steps ← call g [ints, uniques] 3
  let request ← g.below 5
  let fault ← g.pick [Fault.cut 0, .cut 0, .cut 1, .cut 3, .endedBefore, .endedAfter, .endedAfter]
  let before ← keeper.call setup
  let victim ← Client.new host port
  let pid := (((← (← victim.connection).rows "SELECT pg_backend_pid()::text").head?.bind (·.head?)).join).getD ""
  let stop := discard <| admin.rows "SELECT pg_terminate_backend($1::int)::text" [some pid]
  victim.start steps
  let mut happened := false
  let mut lostCommit := false
  for _ in [0:64] do
    if (← victim.result).isSome then break
    let sent := ((← victim.running.get).map (·.sent)).getD 0
    if sent == request && !happened && fault matches .endedBefore then
      happened := true
      stop
      gone admin pid
    victim.send
    let now := ((← victim.running.get).map (·.sent)).getD 0
    if now == request + 1 && !happened then
      match fault with
      | .cut ms =>
        happened := true
        IO.sleep ms.toUInt32
        (← victim.connection).cut
      | .endedAfter =>
        happened := true
        stop
      | .endedBefore => pure ()
    lostCommit ← atCommit victim
    victim.receive 60000
  let result := (← victim.result).getD (.unknown Outcome.lostCommit)
  let how := s!"{repr fault} at request {request}, replies: {((← victim.running.get).map (·.replies)).getD []}"
  if happened then gone admin pid else victim.close
  let after ← keeper.call everything
  let events : List Event :=
    [.inl { id := 0, request := setup }, .inr { id := 0, outcome := before },
     .inl { id := 1, request := steps }, .inr { id := 1, outcome := result },
     .inl { id := 2, request := everything }, .inr { id := 2, outcome := after }]
  let tookEffect := match before with
    | .ok _ => do
      let (_, start) ← (runSteps setup (Sql.State.empty schema)).toOption
      let (_, ended) ← (runSteps steps start).toOption
      if start == ended then none
      else match after with
        | .ok rows => some (some rows == (runSteps everything ended).toOption.map (·.1))
        | _ => none
    | _ => none
  return { events, result, happened, atCommit := lostCommit, tookEffect, how, fault, steps }

def recorded : Nat := 40

def run (host : String) (port : UInt16) : IO (List (String × Bool) × List Json) := do
  let keeper ← Client.new host port
  let w ← keeper.connection
  let errors ← create w
  unless errors.isEmpty do return ([(s!"faults: the schema is created: {errors}", false)], [])
  let runs ← cases 300
  let start ← IO.monoMsNow
  let mut lines := []
  let mut refused := 0
  let mut early := 0
  let mut faults := 0
  let mut committed := 0
  let mut failed := 0
  let mut odd := 0
  -- Unknown results by fault: the cut, the backend ended before `COMMIT` was sent, and after;
  -- each as took effect, did not, changed nothing.
  let mut cut := (0, 0, 0)
  let mut before := (0, 0, 0)
  let mut after := (0, 0, 0)
  for seed in [0:runs] do
    let o ← faulted host port keeper seed
    unless allows o.events do
      refused := refused + 1
      IO.println s!"  not allowed, seed {seed}, {o.how}: {(runJson "" o.events).compress.take 20000}"
    if o.happened then faults := faults + 1
    let count := fun (n : Nat × Nat × Nat) => match o.tookEffect with
      | some true => (n.1 + 1, n.2.1, n.2.2)
      | some false => (n.1, n.2.1 + 1, n.2.2)
      | none => (n.1, n.2.1, n.2.2 + 1)
    match o.result with
    | .ok _ => committed := committed + 1
    | .aborted _ | .failed _ =>
      failed := failed + 1
      let expected := match o.result with
        | .failed .unavailable => o.happened
        | .aborted _ | .failed (.refused _) => o.steps.any aborts
        | .failed .conflict | .failed (.error _) | .ok _ | .unknown _ => false
      unless expected do
        odd := odd + 1
        IO.println s!"  failed, and neither a connection lost nor an abort: seed {seed}, {repr o.result}, {o.how}"
    | .unknown _ =>
      unless o.atCommit do
        early := early + 1
        IO.println s!"  unknown, and the last request sent was not COMMIT: seed {seed}, {o.how}"
      match o.fault with
      | .cut _ => cut := count cut
      | .endedBefore => before := count before
      | .endedAfter => after := count after
    if seed < recorded then lines := lines ++ [runJson s!"a connection lost, seed {seed}" o.events]
  let took := (← IO.monoMsNow) - start
  let version ← serverVersion w
  keeper.close
  let show_ := fun (n : Nat × Nat × Nat) => s!"{n.1} took effect, {n.2.1} did not, {n.2.2} changed nothing"
  return ([(s!"faults on PostgreSQL {version}: {runs} calls of one attempt in {took} ms, {faults} lost their connection: {committed} committed, {failed} failed; the model allows every one ({refused} refused)",
      refused == 0),
    (s!"faults: a call fails only when its connection was lost before COMMIT was sent, or a step aborts it ({odd} others)", odd == 0),
    (s!"faults: a call is answered unknown only when the last request it sent was its COMMIT ({early} others)", early == 0),
    (s!"faults: unknown after the backend was ended before COMMIT was sent never took effect ({show_ before})",
      before.1 == 0 && (runs < 300 || 0 < before.2.1)),
    (s!"faults: unknown after the socket was closed once COMMIT was sent ({show_ cut}), and after the backend was ended once it was sent ({show_ after}); where in COMMIT each landed is not observed",
      runs < 300 || (0 < cut.1 + after.1 && 0 < cut.2.1 + after.2.1 + before.2.1))],
    lines)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap readRun
  let unknown := read.filter fun (_, events) => events.any fun
    | .inr { outcome := .unknown _, .. } => true
    | _ => false
  [ (s!"faults, recorded: {read.length} runs read, {unknown.length} with an unknown result",
      read.length == lines.length && !unknown.isEmpty),
    ("faults, recorded: every run is one the model allows", read.all fun (_, events) => allows events) ]

def oracle : Oracle where
  name := "faults"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live spec := postgres spec fun cfg => run cfg.host cfg.port
  replay := replay

end LanesTests.Oracle.Service.Faults
