/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The gate's waiting list as a set (`Gate.Pending`), which the server keeps, against the list of
`Gate`: on every short sequence of arrivals, answers and deadlines the two decide the same,
and what an arrival and its answer cost grows with the logarithm of the requests waiting, also
behind a reference another thread has seen, where Lean updates nothing in place. The second only
shows as time, so it is measured, with a wide margin.
-/

namespace LanesTests.GatePending

open Lanes Lanes.Http

inductive Op where
  | arrive (id : ReqId) (ok : Bool)
  | receive (id : ReqId)
  | expire (id : ReqId)
  | stop
  deriving BEq

instance : BEq (Gate.Act ReqId) where
  beq
    | .respond a r, .respond b s => a == b && r == s
    | .forward a, .forward b => a == b
    | .arm a, .arm b | .disarm a, .disarm b => a == b
    | _, _ => false

def config : GateConfig := { maxPending := 2 }

def ops : List Op :=
  (List.range 3).flatMap fun id =>
    [.arrive id true, .arrive id false, .receive id, .expire id, .stop]

def onListOp (pending : List ReqId) : Op → List ReqId × List (Gate.Act ReqId)
  | .arrive id ok =>
    Gate.admit config Gate.acts pending id (if ok then .ok id else .error (.text "bad\n" 400))
  | .receive id => Gate.receive Gate.acts pending (id, .text "ok")
  | .expire id => Gate.expire Gate.acts pending id
  | .stop => Gate.stop Gate.acts pending

def onSetOp (set : Gate.Pending) : Op → Gate.Pending × List (Gate.Act ReqId)
  | .arrive id ok =>
    Gate.Pending.admit config Gate.acts set id (if ok then .ok id else .error (.text "bad\n" 400))
  | .receive id => Gate.Pending.receive Gate.acts set (id, .text "ok")
  | .expire id => Gate.Pending.expire Gate.acts set id
  | .stop => Gate.Pending.stop Gate.acts set

def holds (set : Gate.Pending) (pending : List ReqId) : Bool :=
  set.size == pending.length && pending.all (set.contains ·)

/-- After every sequence of `depth` operations from `set` and `pending`, the set did what the gate
did on the list, and holds its ids. -/
def agree : Nat → Gate.Pending → List ReqId → Bool
  | 0, _, _ => true
  | depth + 1, set, pending =>
    ops.all fun op =>
      let (set', did) := onSetOp set op
      let (pending', does) := onListOp pending op
      (did == does || (op == .stop && did.isPerm does)) && holds set' pending' && agree depth set' pending'

def tests : List (String × Bool) :=
  [ ("gate pending: on every 5 arrivals, answers, deadlines and stops of 3 ids with room for 2, the "
      ++ "set decides what the gate decides on its list", agree 5 {} []),
    ("gate pending: a stop disarms every deadline and leaves no request waiting",
      let (set, acts) := Gate.Pending.stop (α := ReqId) Gate.acts (.ofList [1, 0])
      set.isEmpty && acts == [.disarm 0, .disarm 1]
        && Gate.stop (α := ReqId) Gate.acts [1, 0] == ([], [.disarm 1, .disarm 0])),
    ("gate pending: the sequences fill the gate and answer a request busy",
      (onSetOp (.ofList [0, 1]) (.arrive 2 true)).2 == [.respond 2 busy]) ]

/-- `rounds` arrivals, each answered at once, in front of `waiting` requests that stay: how many
of the arrivals the list's gate passed on. -/
@[noinline] def onList (waiting rounds : Nat) : Nat := Id.run do
  let config : GateConfig := { maxPending := waiting + 1 }
  let mut pending : List ReqId := List.range waiting
  let mut forwarded := 0
  for k in [0:rounds] do
    let id := waiting + k
    let (p, acts) := Gate.admit (α := ReqId) config Gate.acts pending id (.ok id)
    let (p, _) := Gate.receive (α := ReqId) Gate.acts p (id, .text "ok")
    pending := p
    forwarded := forwarded + acts.countP (· matches .forward _)
  return forwarded

@[noinline] def onSetOf (waiting rounds : Nat) : Nat := Id.run do
  let config : GateConfig := { maxPending := waiting + 1 }
  let mut pending : Gate.Pending := .ofList (List.range waiting)
  let mut forwarded := 0
  for k in [0:rounds] do
    let id := waiting + k
    let (p, acts) := Gate.Pending.admit (α := ReqId) config Gate.acts pending id (.ok id)
    let (p, _) := Gate.Pending.receive (α := ReqId) Gate.acts p (id, .text "ok")
    pending := p
    forwarded := forwarded + acts.countP (· matches .forward _)
  return forwarded

def rounds : Nat := 10000

/-- The same behind a reference another thread has seen, as the server's lock holds its gate. -/
def sharedList (waiting rounds : Nat) : IO Nat := do
  let config : GateConfig := { maxPending := waiting + 1 }
  let r ← IO.mkRef (List.range waiting)
  let _ ← IO.wait (← IO.asTask (pure r))
  let mut forwarded := 0
  for k in [0:rounds] do
    let id := waiting + k
    forwarded := forwarded + (← r.modifyGet fun pending =>
      let (p, acts) := Gate.admit (α := ReqId) config Gate.acts pending id (.ok id)
      (acts.countP (· matches .forward _), p))
    r.modify fun pending => (Gate.receive (α := ReqId) Gate.acts pending (id, .text "ok")).1
  return forwarded

def sharedSet (waiting rounds : Nat) : IO Nat := do
  let config : GateConfig := { maxPending := waiting + 1 }
  let r ← IO.mkRef (Std.TreeSet.ofList (List.range waiting) : Gate.Pending)
  let _ ← IO.wait (← IO.asTask (pure r))
  let mut forwarded := 0
  for k in [0:rounds] do
    let id := waiting + k
    forwarded := forwarded + (← r.modifyGet fun pending =>
      let (p, acts) := Gate.Pending.admit (α := ReqId) config Gate.acts pending id (.ok id)
      (acts.countP (· matches .forward _), p))
    r.modify fun pending => (Gate.Pending.receive (α := ReqId) Gate.acts pending (id, .text "ok")).1
  return forwarded

/-- Nanoseconds for one arrival and its answer, the fastest of three runs, or a day if a run did
not pass every arrival on. -/
def cost (run : Nat → Nat → IO Nat) (waiting : Nat) : IO Nat := do
  let mut best := 86400000000000
  for _ in [0:3] do
    let t0 ← IO.monoNanosNow
    let n ← run waiting rounds
    let elapsed := (← IO.monoNanosNow) - t0
    if n == rounds then best := min best (elapsed / rounds)
  return best

def timeTests : IO (List (String × Bool)) := do
  let own (run : Nat → Nat → Nat) (waiting rounds : Nat) : IO Nat := return run waiting rounds
  let list1 ← cost (own onList) 1000
  let list10 ← cost (own onList) 10000
  let set1 ← cost (own onSetOf) 1000
  let set10 ← cost (own onSetOf) 10000
  IO.eprintln s!"gate pending: an arrival and its answer take {list1} ns as a list and {set1} ns as a set with 1000 waiting, {list10} ns and {set10} ns with 10000"
  let sharedList1 ← cost sharedList 1000
  let sharedList10 ← cost sharedList 10000
  let sharedSet1 ← cost sharedSet 1000
  let sharedSet10 ← cost sharedSet 10000
  IO.eprintln s!"gate pending: behind a shared reference, {sharedList1} ns as a list and {sharedSet1} ns as a set with 1000 waiting, {sharedList10} ns and {sharedSet10} ns with 10000"
  -- Ten times the requests waiting: logarithmic is under twice the time, linear ten times.
  return [("gate pending: behind a shared reference, an arrival and its answer cost the set under "
    ++ "four times as much with 10000 waiting as with 1000", sharedSet10 ≤ 4 * sharedSet1 + 5000)]

end LanesTests.GatePending
