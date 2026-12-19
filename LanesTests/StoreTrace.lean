/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! Whether `Check.Service.model` allows a recorded run of calls to a store and their replies. -/

namespace LanesTests.StoreTrace

open Lanes Lanes.Db Lanes.Check

structure Call (Q : Type) where
  id : Nat
  request : Q
  deriving DecidableEq, Repr, Hashable

structure Reply (E A : Type) where
  id : Nat
  outcome : Outcome E A
  deriving DecidableEq, Repr

abbrev Event (E Q A : Type) := Call Q ⊕ Reply E A

variable {S E Q A : Type} [DbState S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
  [Hashable E] [Hashable A]

abbrev St (S E Q A : Type) := Service.State (Call Q) S Unit (Outcome E A) Unit

/-- Each call a task of one transaction, with a failed and an unanswered store call for each. -/
def app (exec : Q → TxnM S E A) (start : S) (calls : List (Call Q)) :
    Service.Setup (Call Q) S E Unit Unit (Outcome E A) Unit Empty :=
  { Service.transactions (exec ·.request) start calls
      { storeFails := calls.length, storeUnknowns := calls.length } with keep := fun _ => false }

/-- A reply as recorded says whether a call failed or was not answered, not why. -/
def same : Outcome E A → Outcome E A → Bool
  | .ok a, .ok b => a == b
  | .aborted e, .aborted f => e == f
  | .failed _, .failed _ | .unknown _, .unknown _ => true
  | _, _ => false

section

variable (app : Service.Setup (Call Q) S E Unit Unit (Outcome E A) Unit Empty)

/-- Whether a task may yet give the reply recorded for its call: it has not ended, no reply is
recorded, or it ended as recorded. -/
def gives (recorded : Nat → Option (Outcome E A)) (r : Service.Running (Call Q) S Unit) : Bool :=
  match recorded r.start.id with
  | none => true
  | some outcome =>
    match app.left r with
    | .done ended => same ended outcome
    | .query .. | .txn .. | .watch .. | .call .. | .offload .. => true

/-- The steps no event of a run shows: a transaction runs, fails or is lost, or commits late.
A step that ends a task otherwise than its recorded reply is left out: no run gives that reply
after it. -/
def unseen (recorded : Nat → Option (Outcome E A)) (s : St S E Q A) : List (St S E Q A) :=
  (s.tasks.zipIdx.flatMap fun (r, i) =>
    match app.left r with
    | .done _ => []
    | .query .. | .txn .. | .watch .. | .call .. | .offload .. =>
      (app.stepTask s i r).filterMap fun (_, s') =>
        if (s'.tasks[i]?).all (gives app recorded) then some s' else none)
  ++ (app.lateSteps s).map (·.2)

def called (c : Call Q) (s : St S E Q A) : List (St S E Q A) :=
  (app.startSteps s).filterMap fun (l, s') => match l with
    | .start x .. => if x = c then some s' else none
    | _ => none

def replied (reply : Reply E A) (s : St S E Q A) : List (St S E Q A) :=
  s.tasks.zipIdx.flatMap fun (r, i) =>
    if r.start.id = reply.id then
      match app.left r with
      | .done outcome => if same outcome reply.outcome then (app.stepTask s i r).map (·.2) else []
      | .query .. | .txn .. | .watch .. | .call .. | .offload .. => []
    else []

/-- The model beside a run: a state with how many of the run's events it has given. Before a
reply the model takes any step no event shows; an event is one step that gives it. -/
def beside (events : Array (Event E Q A)) : Check.Machine (Nat × St S E Q A) Unit where
  init := [(0, app.init)]
  next := fun (k, s) =>
    let recorded id := events.findSome? fun
      | .inr reply => if reply.id = id then some reply.outcome else none
      | .inl _ => none
    match events[k]? with
    | none => []
    | some (.inl c) => (called app c s).map fun s' => ((), k + 1, s')
    | some (.inr reply) =>
      (unseen app recorded s).map (fun s' => ((), k, s')) ++ (replied app reply s).map fun s' => ((), k + 1, s')

end

/-- The search of the model beside the run from `start`, for a state that has given every event. -/
def search [Hashable S] [Hashable Q] (exec : Q → TxnM S E A) (start : S)
    (events : List (Event E Q A)) : Check.Report (Nat × St S E Q A) Unit :=
  let calls := events.filterMap fun | .inl c => some c | .inr _ => none
  Check.search (beside (app exec start calls) events.toArray)
    [.sometimes "every event is given" (·.1 == events.length)]

/-- Whether the model allows the run from `start`: some interleaving of its calls' transactions,
each committed, aborted, failed, or lost and committed late or never, gives every reply. -/
def allows [Hashable S] [Hashable Q] (exec : Q → TxnM S E A) (start : S)
    (events : List (Event E Q A)) : Bool :=
  (search exec start events).ok

end LanesTests.StoreTrace
