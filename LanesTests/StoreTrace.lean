/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! Whether `Check.Service.model` allows a recorded run of calls to a store and their replies. -/

namespace LanesTests.StoreTrace

open Lanes Lanes.Db Lanes.Check

structure Reply (E A : Type) where
  id : Nat
  outcome : Outcome E A
  deriving DecidableEq, Repr

abbrev Event (E Q A : Type) := Call Q ⊕ Reply E A

variable {S E Q A : Type} [Tables S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]

abbrev St (S E Q A : Type) := Service.State (Call Q) S Unit (Outcome E A) Unit

/-- Each call a task of one transaction, with a failed and an unanswered store call for each. -/
def app (exec : Q → TxnME S E A) (start : S) (calls : List (Call Q)) :
    Service.App (Call Q) S E Unit Unit (Outcome E A) Unit Empty :=
  { Service.transactions (exec ·.request) start calls
      { storeFails := calls.length, storeUnknowns := calls.length } with keep := fun _ => false }

/-- A reply as recorded says whether a call failed or was not answered, not why. -/
def same : Outcome E A → Outcome E A → Bool
  | .ok a, .ok b => a == b
  | .aborted e, .aborted f => e == f
  | .failed _, .failed _ | .unknown _, .unknown _ => true
  | _, _ => false

section

variable (app : Service.App (Call Q) S E Unit Unit (Outcome E A) Unit Empty)

/-- The steps no event of a run shows: a transaction runs, fails or is lost, or commits late. -/
def unseen (s : St S E Q A) : List (St S E Q A) :=
  (s.tasks.zipIdx.flatMap fun (r, i) =>
    match app.left r with
    | .done _ => []
    | .query .. | .txn .. | .watch .. | .call .. => (app.stepTask s i r).map (·.2))
  ++ (app.lateSteps s).map (·.2)

def called (c : Call Q) (s : St S E Q A) : List (St S E Q A) :=
  (app.startSteps s).filterMap fun (l, s') => if l = .start c then some s' else none

def replied (reply : Reply E A) (s : St S E Q A) : List (St S E Q A) :=
  s.tasks.zipIdx.flatMap fun (r, i) =>
    match app.left r with
    | .done outcome =>
      if r.start.id = reply.id ∧ same outcome reply.outcome then (app.stepTask s i r).map (·.2) else []
    | .query .. | .txn .. | .watch .. | .call .. => []

def closure : Nat → List (St S E Q A) → List (St S E Q A)
  | 0, states => states
  | fuel + 1, states =>
    let more := (states ++ states.flatMap (unseen app)).eraseDups
    if more.length = states.length then states else closure fuel more

end

/-- Whether the model allows the run from `start`: some interleaving of its calls' transactions,
each committed, aborted, failed, or lost and committed late or never, gives every reply. -/
def allows (exec : Q → TxnME S E A) (start : S) (events : List (Event E Q A)) : Bool :=
  let calls := events.filterMap fun | .inl c => some c | .inr _ => none
  let app := app exec start calls
  let fuel := 2 * calls.length + 1
  !(events.foldl (init := [app.init]) fun states event =>
    match event with
    | .inl c => states.flatMap (called app c)
    | .inr reply => ((closure app fuel states).flatMap (replied app reply)).eraseDups).isEmpty

end LanesTests.StoreTrace
