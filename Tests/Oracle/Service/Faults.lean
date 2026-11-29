/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Service.Pg

/-!
A call whose connection is lost at a chosen request, on a real PostgreSQL (`oracles/postgres`,
the oracle `faults`). One attempt of a call at random runs a round trip at a time, and at its
`at`-th request one of three things happens (`Fault`): the client closes its socket once the
request is sent, the server's backend is ended (`pg_terminate_backend`) before the request is
sent, or it is ended once the request is sent. `COMMIT` is one of the requests.

Once the backend is gone, every row is read, and the run is checked against the model
(`State.run`): a call answered committed took effect, one answered failed did not, and one
answered unknown did either. A call is answered unknown only when the last request it sent was
its `COMMIT`.

The first runs are kept in `oracles/postgres/faults.jsonl`, and `lake test` checks them against
the model again.
-/

namespace Tests.Oracle.Service.Faults

open Lanes.Db Tests.Oracle.Service.Pg
open Lanes (Json)
open Tests.Oracle.Service.Typed (Out Gen)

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
  result : Result (List Out)
  /-- Whether the fault happened: a call of fewer requests ends before it. -/
  happened : Bool
  /-- Whether the last request sent was `COMMIT`. -/
  atCommit : Bool
  /-- Whether the rows read after are the ones the call's transaction leaves, when those differ
  from the ones before it. -/
  tookEffect : Option Bool
  /-- The fault, the request it was at, and the replies the call had. -/
  how : String

def atCommit (c : Client) : IO Bool := do
  let some r ← c.running.get | return false
  return r.doing matches .sent _ (.commit _)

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
  let result := (← victim.result).getD .unknown
  let how := s!"{repr fault} at request {request}, replies: {((← victim.running.get).map (·.replies)).getD []}"
  if happened then gone admin pid else victim.close
  let after ← keeper.call everything
  let events : List Event :=
    [.inl { id := 0, request := setup }, .inr { id := 0, result := before },
     .inl { id := 1, request := steps }, .inr { id := 1, result },
     .inl { id := 2, request := everything }, .inr { id := 2, result := after }]
  let tookEffect := match before with
    | .committed _ => do
      let (_, start) ← ((handler.txn setup).run (Db.empty schema)).toOption
      let (_, ended) ← ((handler.txn steps).run start).toOption
      if start == ended then none
      else match after with
        | .committed rows => some (some rows == ((handler.txn everything).run ended).toOption.map (·.1))
        | _ => none
    | _ => none
  return { events, result, happened, atCommit := lostCommit, tookEffect, how }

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
  let mut unknownYes := 0
  let mut unknownNo := 0
  let mut unknownSame := 0
  for seed in [0:runs] do
    let o ← faulted host port keeper seed
    unless allows o.events do
      refused := refused + 1
      IO.println s!"  not allowed, seed {seed}, {o.how}: {(runJson "" o.events).compress.take 20000}"
    if o.happened then faults := faults + 1
    match o.result with
    | .committed _ => committed := committed + 1
    | .failed _ => failed := failed + 1
    | .unknown =>
      unless o.atCommit do
        early := early + 1
        IO.println s!"  unknown, and the last request sent was not COMMIT: seed {seed}, {o.how}"
      match o.tookEffect with
      | some true => unknownYes := unknownYes + 1
      | some false => unknownNo := unknownNo + 1
      | none => unknownSame := unknownSame + 1
    if seed < recorded then lines := lines ++ [runJson s!"a connection lost, seed {seed}" o.events]
  let took := (← IO.monoMsNow) - start
  let version ← serverVersion w
  keeper.close
  return ([(s!"faults on PostgreSQL {version}: {runs} calls in {took} ms, {faults} lost their connection: {committed} committed, {failed} failed, {unknownYes} unknown that took effect, {unknownNo} unknown that did not, {unknownSame} unknown that changed nothing; the model allows every one ({refused} refused)",
      refused == 0),
    (s!"faults: a call is answered unknown only when the last request it sent was its COMMIT ({early} others)", early == 0),
    ("faults: an unknown result was seen both to take effect and not to", 0 < unknownYes && 0 < unknownNo)],
    lines)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap readRun
  let unknown := read.filter fun (_, events) => events.any fun
    | .inr { result := .unknown, .. } => true
    | _ => false
  [ (s!"faults, recorded: {read.length} runs read, {unknown.length} with an unknown result",
      read.length == lines.length && !unknown.isEmpty),
    ("faults, recorded: every run is one the model allows", read.all fun (_, events) => allows events) ]

def oracle : Oracle where
  name := "faults"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live := run
  replay := replay

end Tests.Oracle.Service.Faults
