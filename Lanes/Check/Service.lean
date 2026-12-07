/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Dst
public import Lanes.Check.Lasso
public import Lanes.Db.Program
public import Lanes.Model.Rpc
public import Lanes.Web.Http.EffectRouter

/-!
# A service as a transition system (`Service.model`)

The state is the database, the outside service, the clock and the tasks in flight. A task
(`Db.Program`) takes its next step, a new one starts, one crashes and is forgotten, a transaction
whose outcome was unknown commits late, the outside has an event, or the clock moves. A task in
flight is its start and what it saw (`Seen`): its program is run again from there.
-/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

/-- What a task saw at one step. A query or transaction that ran is kept as the database it ran
on, so its answer is computed again. -/
inductive Seen (S A : Type) where
  | ran (db : S) (moment : Moment) (firstId : Int64)
  | failed
  | unknown
  | replied (reply : Model.Rpc.Reply A)
  deriving DecidableEq, Hashable

def ids (firstId : Int64) (n : Nat) : Int64 := firstId + Int64.ofNat n

/-- What a run of a query or transaction on `db` says to its task. -/
def said {eff : Effect} {S E β : Type} (t : DbM eff S E β) (db : S) (moment : Moment)
    (firstId : Int64) : Outcome E β :=
  match t.run moment (ids firstId) 0 db with
  | .ok (a, _, _) => .ok a
  | .error e => .aborted e

def failedWhy : String := Failure.conflict.describe
def unknownWhy : String := "commit outcome unknown"

/-- What is left of a task that saw `seen`. -/
def rest {S E Q A R : Type} : List (Seen S A) → Program S E Q A R → Program S E Q A R
  | [], t => t
  | saw :: seen, t =>
    match t, saw with
    | .query q k, .ran db moment firstId => rest seen (k (said q db moment firstId))
    | .query _ k, .failed => rest seen (k (.failed failedWhy))
    | .query _ k, .unknown => rest seen (k (.unknown unknownWhy))
    | .txn c k, .ran db moment firstId => rest seen (k (said c db moment firstId))
    | .txn _ k, .failed => rest seen (k (.failed failedWhy))
    | .txn _ k, .unknown => rest seen (k (.unknown unknownWhy))
    | .call _ _ k, .replied reply => rest seen (k reply)
    | .done r, _ => .done r
    | .query q k, .replied _ => .query q k
    | .txn c k, .replied _ => .txn c k
    | .call request deadline_ms k, .ran .. | .call request deadline_ms k, .failed
    | .call request deadline_ms k, .unknown => .call request deadline_ms k

/-- A task in flight: process memory. -/
structure Running (X S A : Type) where
  start : X
  seen : List (Seen S A) := []
  /-- The outside call it waits on. -/
  call : Option Nat := none
  deriving DecidableEq, Hashable

/-- The faults still to come: a run has finitely many. -/
structure Faults where
  crashes : Nat := 0
  storeFails : Nat := 0
  storeUnknowns : Nat := 0
  callUnknowns : Nat := 0
  deriving DecidableEq, Hashable, Repr

/-- An application as the model runs it: the program of each start `X`, its database, and the
outside it calls. -/
structure App (X S E Q A R D OE : Type) where
  task : X → Program S E Q A R
  /-- The tasks a finished task starts. -/
  follow : X → R → List X := fun _ _ => []
  /-- Whether the result of a task is kept for properties to read. -/
  keep : X → Bool := fun _ => true
  db : S
  /-- Tasks started once each, in any order. -/
  todo : List X := []
  /-- Tasks that may start now, given the database, the time and the starts of those in flight. -/
  recur : S → Nat → List X → List X := fun _ _ _ => []
  tasks_max : Nat := 8
  outside : Model.Rpc.Server D Q A OE
  /-- The answers the outside may give to call `id` now. -/
  answers : D → Nat → List A := fun _ _ => []
  /-- The events the outside may have now, and the tasks each starts. -/
  events : D → List (OE × List X) := fun _ => []
  /-- The times the clock may move to; those not later than now are left out. -/
  clock : S → Nat → List Nat := fun _ _ => []
  now_ms : Nat := 0
  firstId : Int64 := 1
  seed : UInt64 := 0
  faults : Faults := {}

/-- An outside that is never called. -/
def silent (Q A : Type) : Model.Rpc.Server Unit Q A Empty where
  init := ()
  receive _ _ := ()
  answer _ _ _ := none

structure State (X S A R D : Type) where
  db : S
  outside : D
  now_ms : Nat
  nextId : Int64
  nextCall : Nat := 0
  todo : List X
  tasks : List (Running X S A) := []
  /-- Tasks as they were when a transaction of theirs was answered `unknown`: it may commit yet. -/
  lost : List (Running X S A) := []
  results : List (X × R) := []
  faults : Faults
  deriving DecidableEq, Hashable

inductive How (A : Type) where
  | ran
  | failed
  | unknown
  | sent
  | replied (reply : Model.Rpc.Reply A)
  deriving DecidableEq, Hashable, Repr

inductive Label (X A OE : Type) where
  | start (x : X)
  | step (i : Nat) (x : X) (how : How A)
  | crash (i : Nat) (x : X)
  | late (i : Nat) (x : X)
  | event (e : OE)
  | tick (now_ms : Nat)
  deriving DecidableEq, Hashable, Repr

def Label.role {X A OE : Type} : Label X A OE → Dst.Role
  | .start _ | .event _ => .input
  | .step _ _ .ran | .step _ _ .sent | .step _ _ (.replied (.answer _)) => .progress
  | .step _ _ .failed | .step _ _ .unknown | .step _ _ (.replied .unknown) => .fault
  | .crash .. | .late .. => .fault
  | .tick _ => .clock

def Label.kind {X A OE : Type} : Label X A OE → String
  | .start _ => "start"
  | .step _ _ .ran => "ran"
  | .step _ _ .failed => "failed"
  | .step _ _ .unknown => "unknown"
  | .step _ _ .sent => "sent"
  | .step _ _ (.replied (.answer _)) => "answered"
  | .step _ _ (.replied .unknown) => "unanswered"
  | .crash .. => "crash"
  | .late .. => "late"
  | .event _ => "event"
  | .tick _ => "tick"

section Model

variable {X S E Q A R D OE : Type} [BEq X]

namespace App

variable (app : App X S E Q A R D OE)

def init : State X S A R D where
  db := app.db
  outside := app.outside.init
  now_ms := app.now_ms
  nextId := app.firstId
  todo := app.todo
  faults := app.faults

def moment (s : State X S A R D) : Moment := { now_ms := s.now_ms, seed := app.seed }

/-- The state after `c` runs now: committed, or as it was if `c` aborts. -/
def commit {β : Type} (c : TxnME S E β) (s : State X S A R D) : State X S A R D :=
  match c.run (app.moment s) (ids s.nextId) 0 s.db with
  | .ok (_, db, used) => { s with db, nextId := s.nextId + Int64.ofNat used }
  | .error _ => s

def left (r : Running X S A) : Program S E Q A R := rest r.seen (app.task r.start)

/-- Task `i` ends with `result`: forgotten, its result kept and its followers started. -/
def finish (s : State X S A R D) (i : Nat) (x : X) (result : R) : State X S A R D :=
  { s with
    tasks := s.tasks.eraseIdx i ++ (app.follow x result).map ({ start := · })
    results := if app.keep x then s.results ++ [(x, result)] else s.results }

def put (s : State X S A R D) (i : Nat) (r : Running X S A) : State X S A R D :=
  { s with tasks := s.tasks.set i r }

def startable (s : State X S A R D) : List X :=
  s.todo.eraseDups ++
    (if s.tasks.length < app.tasks_max then app.recur s.db s.now_ms (s.tasks.map (·.start)) else [])

def startSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  (s.todo.eraseDups.map fun x =>
      (.start x, { s with todo := s.todo.erase x, tasks := s.tasks ++ [{ start := x }] }))
    ++ (if s.tasks.length < app.tasks_max then
      (app.recur s.db s.now_ms (s.tasks.map (·.start))).map fun x =>
        (.start x, { s with tasks := s.tasks ++ [{ start := x }] })
    else [])

/-- The store's faults on a call of task `i`: failed with nothing done, or unanswered, after
`lose s`. -/
def storeFaults (s : State X S A R D) (i : Nat) (r : Running X S A)
    (lose : State X S A R D → State X S A R D) : List (Label X A OE × State X S A R D) :=
  (if 0 < s.faults.storeFails then
      [(.step i r.start .failed,
        put { s with faults := { s.faults with storeFails := s.faults.storeFails - 1 } } i
          { r with seen := r.seen ++ [.failed] })]
    else [])
    ++ (if 0 < s.faults.storeUnknowns then
      [(.step i r.start .unknown,
        put
          (lose { s with faults := { s.faults with storeUnknowns := s.faults.storeUnknowns - 1 } }) i
          { r with seen := r.seen ++ [.unknown] })]
    else [])

def stepTask (s : State X S A R D) (i : Nat) (r : Running X S A) :
    List (Label X A OE × State X S A R D) :=
  let ran : Seen S A := .ran s.db (app.moment s) s.nextId
  match app.left r with
  | .done result => [(.step i r.start .ran, app.finish s i r.start result)]
  | .query _ _ =>
    (.step i r.start .ran, put s i { r with seen := r.seen ++ [ran] })
      :: storeFaults s i r id
  | .txn c _ =>
    (.step i r.start .ran, put (app.commit c s) i { r with seen := r.seen ++ [ran] })
      :: storeFaults s i r fun s => { s with lost := s.lost ++ [r] }
  | .call request deadline_ms _ =>
    match r.call with
    | none =>
      [(.step i r.start .sent,
        { s with
          outside := app.outside.receive s.outside ⟨s.nextCall, deadline_ms, request⟩
          nextCall := s.nextCall + 1
          tasks := s.tasks.set i { r with call := some s.nextCall } })]
    | some id =>
      ((app.answers s.outside id).filterMap fun a =>
        (app.outside.answer s.outside id a).map fun d =>
          (.step i r.start (.replied (.answer a)),
            put { s with outside := d } i
              { r with seen := r.seen ++ [.replied (.answer a)], call := none }))
      ++ (if 0 < s.faults.callUnknowns then
        [(.step i r.start (.replied .unknown),
          put { s with faults := { s.faults with callUnknowns := s.faults.callUnknowns - 1 } } i
            { r with seen := r.seen ++ [.replied .unknown], call := none })]
      else [])

def taskSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  s.tasks.zipIdx.flatMap fun (r, i) => app.stepTask s i r

def crashSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  if 0 < s.faults.crashes then
    s.tasks.zipIdx.map fun (r, i) =>
      (.crash i r.start,
        { s with tasks := s.tasks.eraseIdx i
                 faults := { s.faults with crashes := s.faults.crashes - 1 } })
  else []

/-- A transaction answered `unknown` runs now, and is lost no longer. -/
def lateSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  s.lost.zipIdx.map fun (r, i) =>
    let s' := { s with lost := s.lost.eraseIdx i }
    match app.left r with
    | .txn c _ => (.late i r.start, app.commit c s')
    | .done _ | .query .. | .call .. => (.late i r.start, s')

def eventSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  (app.events s.outside).filterMap fun (e, xs) =>
    if s.tasks.length + xs.length ≤ app.tasks_max then
      (app.outside.event s.outside e).map fun d =>
        (.event e, { s with outside := d, tasks := s.tasks ++ xs.map ({ start := · }) })
    else none

def tickSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  ((app.clock s.db s.now_ms).filter (s.now_ms < ·)).map fun t => (.tick t, { s with now_ms := t })

def next (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  app.startSteps s ++ app.taskSteps s ++ crashSteps s ++ app.lateSteps s ++ app.eventSteps s
    ++ app.tickSteps s

end App

/-- The service as the checkers take it (`Check.search`, `Check.live`, `Check.dstWithRole` with
`Label.role`). -/
def model (app : App X S E Q A R D OE) : Model (State X S A R D) (Label X A OE) where
  init := [app.init]
  next := app.next

/-- What a fair run owes: a task that may start does, a task that can step does, and the clock
moves when it may. -/
inductive Due (X : Type) where
  | start (x : X)
  | run (x : X)
  | tick
  deriving DecidableEq, Hashable, Repr

/-- Weak fairness of starts, of each task's steps and of the clock. The faults are not owed, and
are finitely many (`Faults`). -/
def fairness (app : App X S E Q A R D OE) : Fairness (State X S A R D) (Label X A OE) (Due X) where
  due s :=
    (app.startable s).map .start
      ++ (s.tasks.zipIdx.filter fun (r, i) => !(app.stepTask s i r).isEmpty).map (.run ·.1.start)
      ++ (if (app.tickSteps s).isEmpty then [] else [.tick])
  takes
    | .start x, .start y | .step _ x _, .run y => x == y
    | .tick _, .tick => true
    | .start _, .run _ | .start _, .tick | .step .., .start _ | .step .., .tick
    | .tick _, .start _ | .tick _, .run _ | .crash .., _ | .late .., _ | .event _, _ => false

end Model

/-! ## Route handlers as tasks -/

section Routes

open Lanes.Http Lanes.Http.Effect

universe u v

/-- How the model runs what a route asks for besides its queries and transactions: as
`Effect.Loopback` does, but an outbound HTTP request may be an outside call. -/
structure Routes (Q : Type → Type u) (Cmd : Type → Type v) (Ext : Type → Type) (S E OQ OA : Type) where
  query : ∀ {β : Type}, Q β → QueryME S E β
  cmd : ∀ {β : Type}, Cmd β → TxnME S E β
  ext : ∀ {β : Type}, Ext β → β
  hash : String → String := fun pw => "argon2id$mock$" ++ pw
  verify : String → String → Bool := fun pw stored => stored == "argon2id$mock$" ++ pw
  random : Nat → ByteArray := fun n => ByteArray.mk (Array.replicate n 0)
  /-- The outside call an outbound request is, and its deadline. -/
  http : OutboundHttpReq → Option (OQ × Nat) := fun _ => none
  heard : Model.Rpc.Reply OA → Except String OutboundHttpResp := fun _ => .error "no answer"
  streamMaxChunks : Nat := 100000

/-- The task a route's program is, ending with what `observe` keeps of its response. -/
def Routes.task {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {S E OQ OA R : Type}
    (rt : Routes Q Cmd Ext S E OQ OA) (observe : Response → R) :
    RouteEff Q Cmd Ext E Response → Program S E OQ OA R
  | .pure resp => .done (observe resp)
  | .query q k => .query (rt.query q) fun o => task rt observe (k o)
  | .liveQuery q topic k =>
    .query (rt.query q) fun o => task rt observe (k o (some { topic, version := 0 }))
  | .txn c k => .txn (rt.cmd c) fun o => task rt observe (k o)
  | .hashPassword pw k => task rt observe (k (rt.hash pw))
  | .verifyPassword pw stored k => task rt observe (k (rt.verify pw stored))
  | .randomBytes n k => task rt observe (k (rt.random n))
  | .httpCall req k =>
    match rt.http req with
    | some (request, deadline_ms) =>
      .call request deadline_ms fun reply => task rt observe (k (rt.heard reply))
    | none => task rt observe (k (.error "no outbound http in this model"))
  | .stream status headers chunks =>
    .done (observe { status, headers, body := chunks.foldl (· ++ ·) ByteArray.empty })
  | .streamPull status headers src =>
    .done (observe { status, headers, body := src.drain rt.ext rt.streamMaxChunks })
  | .ws handler post =>
    .query (rt.query handler.onConnect) fun o =>
      match wsConnectOutcome post o with
      | .ok _ => .done (observe (wsAcceptResponse handler post))
      | .error resp => .done (observe resp)
  | .ext op k => task rt observe (k (rt.ext op))

/-- The task of `request` as `router` decides it, after the server's own preparation. -/
def Routes.decide {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {S E OQ OA R : Type}
    (rt : Routes Q Cmd Ext S E OQ OA) (router : EffectRouter Q Cmd Ext E) (observe : Response → R)
    (request : Request) : Program S E OQ OA R :=
  rt.task observe (router.decide (EffectRouter.prepareRequest request))

end Routes

end Lanes.Check.Service
