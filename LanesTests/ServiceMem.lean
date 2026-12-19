/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Proofs
import LanesTests.Service

/-! # Tests of process memory (`Mem`)

Each instance keeps its own memory, which starts at `Mem.init`, is changed only by the steps of
the tasks that run on it, and is lost when that instance restarts: in `Check.Service.model`, in a
handler's `HandlerM.mem` served by `Loopback`, and in `Check.Service.ofApp` over a router. -/

namespace LanesTests.ServiceMem

open Lanes Lanes.Db Lanes.Check
open LanesTests.ServiceModel (CounterDb TokenCmd tokenWrites)

/-- A count kept in memory: `incr` adds one and answers the new count. -/
inductive CountOp : Type → Type where
  | incr : CountOp Nat
  | get : CountOp Nat

def counter : Mem CountOp Nat where
  init := 0
  step m op := match op with
    | .incr => (m + 1, m + 1)
    | .get => (m, m)

/-- Adds one to its instance's count, and finishes with the count it saw. -/
def incr : Service.Program CounterDb String Unit Unit Nat CountOp :=
  .offload (.mem .incr) .done

abbrev MemApp := Service.Setup Nat CounterDb String Unit Unit Nat Unit Empty CountOp Nat
abbrev St := Service.State Nat CounterDb Unit Nat Unit Nat

instance : BEq St := instBEqOfDecidableEq

def app (tasks instances : Nat) (faults : Service.Faults := {}) : MemApp where
  task _ := .done 0
  taskAt := some fun _ _ => incr
  db := CounterDb.empty
  todo := List.range tasks
  mem := counter
  instances
  faults

def idle (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

def saw (s : St) : List Nat := (s.results.map (·.2)).mergeSort

def check (setup : MemApp) (props : List (Check.Property St)) :=
  Check.search (Service.model setup) props {} Service.Label.kind

def modelTests : List (String × Bool) :=
  let one := check (app 2 1)
    [ .always "one instance without restarts: its second task sees the first's step" fun s =>
        !idle s || saw s == [1, 2],
      .always "the memory counts the steps taken on it" fun s =>
        (app 2 1).memOf s 0 == s.results.length + (s.tasks.filter (!·.seen.isEmpty)).length ]
  let two := check (app 2 2)
    [ .always "every count is at most the tasks" fun s =>
        [0, 1].all fun k => (app 2 2).memOf s k ≤ 2,
      .sometimes "two instances each count one: they do not share memory" fun s =>
        idle s && saw s == [1, 1],
      .sometimes "two tasks on one instance count to two" fun s =>
        idle s && saw s == [1, 2] ]
  let restarted := check (app 2 1 { restarts := 1 })
    [ .sometimes "a restart forgets the memory: the next task counts from the start" fun s =>
        idle s && saw s == [1, 1] && s.faults.restarts == 0,
      .sometimes "a restart drops the tasks in flight on the instance" fun s =>
        idle s && s.results.length == 1 && s.faults.restarts == 0 ]
  let alone := check (app 3 2 { restarts := 1 })
    [ .sometimes "a restart forgets one instance's memory and keeps the other's" fun s =>
        idle s && saw s == [1, 1, 2] && s.faults.restarts == 0
          && (app 3 2).memOf s 0 + (app 3 2).memOf s 1 == 2 ]
  [ ("Service.model: one instance keeps its memory between tasks", one.ok),
    ("Service.model: each of two instances keeps its own memory", two.ok),
    ("Service.model: a memory step is taken",
      (two.coverage.lookup "stepped").any (· > 0)),
    ("Service.model: a restart loses the memory of its instance", restarted.ok),
    ("Service.model: a restart loses the memory of its instance alone", alone.ok) ]

/-! ## Which instance, which task

A label names the instance a task starts on or that restarts, and the task that steps by its
identity, its start and a number no other task in flight with that start holds, which it keeps
while others finish: a trace replayed by its labels reaches one state. -/

abbrev MemLabel := Service.Label Nat Unit Empty

/-- The states a run of these labels reaches from the start. -/
def replay (setup : MemApp) (labels : List MemLabel) : List St :=
  labels.foldl (init := [setup.init]) fun states l =>
    states.flatMap fun s => (setup.next s).filterMap fun (l', s') => if l' == l then some s' else none

/-- Whether this instance has met: `arrive` answers whether it is the first time. -/
inductive ArriveOp : Type → Type where
  | arrive : ArriveOp Bool

def arrived : Mem ArriveOp Bool where
  init := false
  step m op := match op with
    | .arrive => (!m, true)

def poll : Service.Program CounterDb String Unit Unit Bool ArriveOp :=
  .query LanesTests.ServiceModel.read fun
    | .ok v => .done (2 ≤ v)
    | _ => .done false

/-- A request that counts its instance once, then looks whether both have: until they have, it
asks again on its instance (`follow`). -/
def meet : Service.Program CounterDb String Unit Unit Bool ArriveOp :=
  .offload (.mem .arrive) fun first =>
    if first then .txn LanesTests.ServiceModel.add fun _ => poll else poll

abbrev MeetApp := Service.Setup Nat CounterDb String Unit Unit Bool Unit Empty ArriveOp Bool
abbrev MeetSt := Service.State Nat CounterDb Unit Bool Unit Bool

/-- Two identical requests on two instances. -/
def meetApp : MeetApp where
  task _ := .done false
  taskAt := some fun _ _ => meet
  follow _ met := if met then [] else [0]
  keep _ := false
  db := CounterDb.empty
  todo := [0, 0]
  mem := arrived
  instances := 2

/-- With one request on each instance, both finish: one asking again without end while the
other never steps is not a fair run. -/
def bothMeet : LivenessProp MeetSt where
  name := "two requests on two instances both finish"
  p s := s.tasks.any (·.inst == 0) && s.tasks.any (·.inst == 1)
  q s := s.todo.isEmpty && s.tasks.isEmpty

/-- An outside with one event, which it has once, listed twice: starting task `0`, or task `1`. -/
def eventApp : Service.Setup Nat CounterDb String Unit Unit Nat Bool Unit where
  task x := .done x
  db := CounterDb.empty
  outside :=
    { init := false, receive := fun d _ => d, answer := fun _ _ _ => none
      event := fun had _ => if had then none else some true }
  events _ := [((), [0]), ((), [1])]

def identityTests : List (String × Bool) :=
  let one := check (app 1 2)
    [ .sometimes "the task ran on instance 0" fun s => idle s && (app 1 2).memOf s 0 == 1,
      .sometimes "the task ran on instance 1" fun s => idle s && (app 1 2).memOf s 1 == 1 ]
  let shown (t : Check.Trace St MemLabel) := t.render (fun _ => "") reprStr
  let traces := one.witnesses.map (·.2)
  let restarting := app 1 2 { restarts := 1 }
  let onOne := replay restarting [.start 0 .todo 1]
  let twice := { app 2 1 with todo := [0, 0] }
  let order : List MemLabel :=
    [.start 0 .todo 0, .start 0 .todo 0, .step 0 0 .stepped, .step 0 0 .ran, .step 1 0 .stepped, .step 1 0 .ran]
  let live := Check.live (Service.model meetApp) (Service.fairness meetApp) [bothMeet]
  [ ("Service.model: two runs that differ only in their instance print different traces",
      one.ok && match traces with
        | [t₀, t₁] => shown t₀ != shown t₁ && t₀.labels.map (·.kind) == t₁.labels.map (·.kind)
        | _ => false),
    ("Service.model: a run's labels replay to the one state it reached",
      traces.all fun t => (replay (app 1 2) t.labels).length == 1),
    ("Service.model: a restart names its instance",
      onOne.length == 1 && onOne.all fun s => (restarting.restartSteps s).map (·.1) == [.restart 1]),
    ("Service.model: of two tasks with one start, the second keeps its number while the first finishes",
      match replay twice order with
        | [s] => idle s && saw s == [1, 2]
        | _ => false),
    ("Service.model: one event that starts either of two tasks gives each its own label",
      let after (l : Service.Label Nat Unit Unit) :=
        (eventApp.next eventApp.init).filterMap fun (l', s) => if l' == l then some s else none
      match after (.event () [0] 0), after (.event () [1] 0) with
        | [s₀], [s₁] => s₀.tasks.map (·.start) == [0] && s₁.tasks.map (·.start) == [1]
        | _, _ => false),
    ("Service.model: a start pending and offered anew gives each its own label",
      let both := { app 1 1 with recur := fun _ _ _ => [0] }
      match replay both [.start 0 .todo 0], replay both [.start 0 .recur 0] with
        | [s₀], [s₁] => s₀.todo.isEmpty && s₁.todo == [0] && s₀.tasks.length == 1 && s₁.tasks.length == 1
        | _, _ => false),
    ("Service.fairness: two identical requests on two instances are each owed their steps",
      live.failure.isNone && live.complete) ]

/-! ## A handler's memory -/

/-- A sub-router written with no memory (`Mem.None`), as in an application that keeps none. -/
def pingSub : Http.SubRouter CounterDb String TokenCmd Unit Unit Empty Empty Unit :=
  { name := "ping"
    endpoints := [
      Http.Endpoint.read "ping" (.get (.seg "ping")) .anon fun _ => do
        let bytes ← Http.HandlerM.randomBytes 1
        return Http.Response.text s!"pong {bytes.1.size}" 200 ] }

/-- One endpoint that counts its hits in the memory of the instance serving it, and the ping
sub-router lifted into the counting application (`SubRouter.mapMem`). -/
def hitsRouter : Http.Router CounterDb String TokenCmd Empty Empty CountOp :=
  Http.Router.of [({
    name := "hits"
    endpoints := [
      Http.Endpoint.write "hit" (.post (.seg "hit")) .anon (policy := Http.RoutePolicy.api) fun _ => do
        let n ← Http.HandlerM.mem CountOp.incr
        return Http.Response.text s!"{n}" 200
    ] } : Http.SubRouter CounterDb String TokenCmd Unit Unit Empty Empty Unit CountOp).mount,
    (pingSub.mapMem Mem.None.elim).mount]

def hit : Http.Request := { method := .post, path := ["hit"] }

def ping : Http.Request := { method := .get, path := ["ping"] }

def body (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def hitsSetup (requests instances : Nat) (faults : Service.Faults := {}) :=
  Service.ofApp tokenWrites hitsRouter CounterDb.empty (List.replicate requests hit) body
    { faults, instances } (memory := counter)

abbrev HitsSt := Service.State (Service.AppTask tokenWrites) CounterDb
  (Service.AppReply tokenWrites Empty) (Service.AppResult tokenWrites String) Unit Nat

local instance : Hashable Empty := ⟨fun e => nomatch e⟩
local instance : BEq HitsSt := instBEqOfDecidableEq

def hits (s : HitsSt) : List String :=
  (s.results.filterMap fun | (_, .response b) => some b | _ => none).mergeSort

def hitsIdle (s : HitsSt) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

/-- `Loopback` steps the application's memory: from a fresh instance an `incr` answers one, the
next answers two, and after a restart the count starts again. -/
theorem loopback_steps_memory :
    let lb := Http.Loopback.ofSchema hitsRouter tokenWrites.commands.run CounterDb.empty
      (memory := Mem.keep counter (Mem.preserves_true counter))
    let lb₁ := (lb.evalOffload (.mem CountOp.incr)).1
    (lb.evalOffload (.mem CountOp.incr)).2 = 1 ∧ (lb₁.evalOffload (.mem CountOp.incr)).2 = 2 ∧
      (lb₁.restart.evalOffload (.mem CountOp.incr)).2 = 1 := by
  simp only [Http.Loopback.evalOffload_mem, Http.Loopback.restart_memory, Http.Loopback.ofSchema_memory,
    Mem.Kept.held, Mem.keep, Mem.held, Mem.Held.step, Mem.Held.restart]
  exact ⟨rfl, rfl, rfl⟩

def routeTests : List (String × Bool) :=
  let lb := Http.Loopback.ofSchema hitsRouter tokenWrites.commands.run CounterDb.empty
    (memory := Mem.keep counter (Mem.preserves_true counter))
  let (lb, first) := lb.send hit
  let (lb, pinged) := lb.send ping
  let (lb, second) := lb.send hit
  let (_, fresh) := lb.restart.send hit
  let one := Check.search (Service.model (hitsSetup 2 1))
    [ .always "one instance: two hits count to two" fun s => !hitsIdle s || hits s == ["1", "2"] ]
    {} Service.Label.kind
  let two := Check.search (Service.model (hitsSetup 2 2))
    [ .always "no hit counts past the hits sent" fun s => hits s ⊆ ["1", "2"],
      .sometimes "two instances each count their own hit" fun s => hitsIdle s && hits s == ["1", "1"],
      .sometimes "one instance serves both hits" fun s => hitsIdle s && hits s == ["1", "2"] ]
    {} Service.Label.kind
  let restarted := Check.search (Service.model (hitsSetup 2 1 { restarts := 1 }))
    [ .sometimes "a restart between two hits forgets the first" fun s =>
        hitsIdle s && hits s == ["1", "1"] && s.faults.restarts == 0 ]
    {} Service.Label.kind
  [ ("Loopback: a handler's memory step is kept for the next request",
      body first == "1" && body second == "2"),
    ("SubRouter.mapMem: a route lifted from no memory answers, and the count goes on past it",
      pinged.status == 200 && body pinged == "pong 1" && body second == "2"),
    ("Loopback.restart: the memory starts again", body fresh == "1"),
    ("Service.ofApp: a router's memory steps on one instance", one.ok),
    ("Service.ofApp: each instance of a router keeps its own memory", two.ok),
    ("Service.ofApp: a restart loses a router's memory", restarted.ok) ]

/-! ## A route of one store in a memory of two -/

/-- Two stores, named: the count, and whether the instance has met. -/
inductive TwoOp : Type → Type where
  | count {β : Type} (op : CountOp β) : TwoOp β
  | met {β : Type} (op : ArriveOp β) : TwoOp β

/-- Each operation steps the store it names and leaves the other as it was. -/
def two : Mem TwoOp (Nat × Bool) where
  init := (counter.init, arrived.init)
  step s
    | .count op => let (b, n) := counter.step s.1 op; (b, (n, s.2))
    | .met op => let (b, m) := arrived.step s.2 op; (b, (s.1, m))

/-- Counts twice and answers the count: a route written against the count alone. -/
def countTwice : Http.RouteM.Of CounterDb String TokenCmd Empty Empty CountOp Nat :=
  .offload (.mem .incr) fun _ => .offload (.mem .incr) .done

/-- The two-store instance, with no routes. -/
def twoLb : Http.Loopback CounterDb String TokenCmd Empty Empty TwoOp :=
  Http.Loopback.ofSchema (Http.Router.of []) tokenWrites.commands.run CounterDb.empty
    (memory := Mem.keep two (Mem.preserves_true two))

/-- **A route of the count alone, mapped into the two stores (`RouteM.mapMem .count`), answers as
it answers on the memory seen through `.count`** (`Loopback.runProgram_mapMem`). -/
theorem countTwice_mapMem (r : Http.Router CounterDb String TokenCmd Empty Empty CountOp) :
    (twoLb.runProgram (Http.RouteM.mapMem TwoOp.count countTwice)).2 =
      (({ twoLb with router := r, memory := twoLb.memory.comap TwoOp.count } :
        Http.Loopback CounterDb String TokenCmd Empty Empty CountOp).runProgram countTwice).2 := by
  rw [Http.Loopback.runProgram_mapMem]

def mapTests : List (String × Bool) :=
  let (lb, n) := twoLb.runProgram (Http.RouteM.mapMem TwoOp.count countTwice)
  let first : Http.RouteM.Of CounterDb String TokenCmd Empty Empty TwoOp Bool := .offload (.mem (.met .arrive)) .done
  [ ("RouteM.mapMem: a route of one store steps that store", n == 2),
    ("RouteM.mapMem: a route of one store leaves the other as it was",
      (lb.runProgram first).2 && (twoLb.runProgram first).2) ]

/-- The breaker and the cache at their bounds and one past them. -/
def libraryTests : List (String × Bool) :=
  let b := Mem.breaker { failures := 2, open_ms := 100 }
  let report (s : Mem.Breaker.State) (t : Nat) (outcome : Mem.Breaker.Outcome) :=
    (b.step s (.report s.ticket t outcome)).2
  let fail (s : Mem.Breaker.State) (t : Nat) := report s t .unanswered
  let allow (s : Mem.Breaker.State) (t : Nat) := b.step s (.allow t)
  let once := fail b.init 0
  let twice := fail once 10
  let (tooSoon, _) := allow twice 109
  let (tries, trying) := allow twice 110
  let (second, _) := allow trying 111
  let (afterTry, _) := allow (fail trying 120) 219
  let (closedAgain, _) := allow (report trying 121 .answered) 122
  let (lateClosed, _) := allow (b.step twice (.report b.init.ticket 50 .answered)).2 51
  let (_, retrying) := allow trying 210
  let (lateTry, _) := allow (b.step retrying (.report trying.ticket 211 .answered)).2 212
  let c := Mem.cache String Nat { capacity := 2, ttl_ms := 50 }
  let put (s : List (Mem.Cache.Entry String Nat)) (t : Nat) (k : String) (v : Nat) := (c.step s (.put t k v)).2
  let get (s : List (Mem.Cache.Entry String Nat)) (t : Nat) (k : String) := (c.step s (.get t k)).1
  let two := put (put c.init 0 "a" 1) 1 "b" 2
  let three := put two 2 "c" 3
  [ ("Mem.breaker: one failure below the threshold lets calls go", (allow once 1).1.isSome),
    ("Mem.breaker: the threshold's failures open it until open_ms has passed", tooSoon.isNone),
    ("Mem.breaker: when open_ms has passed one call tries the service", tries.isSome),
    ("Mem.breaker: no second call goes while one tries", second.isNone),
    ("Mem.breaker: a failed try opens it again", afterTry.isNone),
    ("Mem.breaker: a try that succeeds closes it", closedAgain.isSome),
    ("Mem.breaker: a late answer to a call that went before it opened does not close it",
      lateClosed.isNone),
    ("Mem.breaker: a late answer to an earlier try does not end the next", lateTry.isNone),
    ("Mem.cache: at capacity it holds every entry", get two 3 "a" == some 1 && get two 3 "b" == some 2),
    ("Mem.cache: one past capacity forgets the oldest", get three 3 "a" == none && three.length == 2),
    ("Mem.cache: a value is answered until its time passes, and not after",
      get two 49 "a" == some 1 && get two 50 "a" == none),
    ("Mem.cache: a put replaces the key's value", get (put two 5 "a" 9) 6 "a" == some 9),
    ("Mem.cache: an erase forgets the key", get (c.step two (.erase "b")).2 3 "b" == none) ]

def tests (_ : Unit) : List (String × Bool) := modelTests ++ identityTests ++ routeTests ++ mapTests ++ libraryTests

end LanesTests.ServiceMem
