/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Model
import Lanes.Check
import Lanes.Check.SearchSound
import Lanes.Check.LassoSound
import Lanes.Outside.Basic
import Lanes.Outside.Rpc

/-! Unit tests, end-to-end verification examples, and axiom gates for `Lanes/Model/`. -/

namespace LanesTests.Model

open Lanes.Model

/-! ### Spec, Invariant, Refines -/

private def evenSpec : Spec Nat Unit where
  init n := n = 0
  Tr n _ n' := n' = n + 2

private def natSpec : Spec Nat Unit where
  init n := n = 0
  Tr n _ n' := n' = n + 1

private theorem evenSpec_inv : evenSpec.Invariant (fun n => n % 2 = 0) :=
  Spec.Invariant.of_inductive
    (fun _ h => by subst h; decide)
    (fun _ _ _ _ htr => by subst htr; omega)

private theorem even_refines_nat :
    Refines evenSpec natSpec (fun n m => n % 2 = 0 ∧ m = n / 2) :=
  Refines.of_map (impl := evenSpec) (spec := natSpec) (· / 2) (fun n => n % 2 = 0)
    (fun _ h => by subst h; exact ⟨by decide, rfl⟩)
    (fun _ _ _ _ htr => by subst htr; omega)
    (fun n _ n' hn htr => .inr ⟨(), by simp [natSpec]; rw [htr]; omega⟩)

private theorem even_refines_nat_via_trans :
    Refines evenSpec natSpec (fun a c => ∃ b, (a % 2 = 0 ∧ b = a / 2) ∧ b = c) :=
  even_refines_nat.trans (Refines.id natSpec)

/-! ### LeadsTo (WF1 + induction) -/

private def countdownSpec : Spec Nat Unit where
  init _ := True
  Tr n _ n' := n > 0 ∧ n' = n - 1

private def countdownDue (n : Nat) (_ : Unit) : Prop := n > 0
private def countdownTakes (_ _ : Unit) : Prop := True

private theorem countdown_step (k : Nat) :
    LeadsTo countdownSpec countdownDue countdownTakes
      (fun n => n = k + 1) (fun n => n = k) :=
  LeadsTo.ensures_of_invariant (I := fun _ => True) (fun _ _ => trivial) ()
    (fun _ _ _ _ hP _ htr => by
      rcases htr with ⟨_, rfl⟩
      exact .inr (by omega))
    (fun _ _ hP _ => by simp [countdownDue]; omega)
    (fun _ _ _ _ hP _ htr _ => by
      rcases htr with ⟨_, rfl⟩
      omega)

private theorem countdown_reaches_zero :
    LeadsTo countdownSpec countdownDue countdownTakes (fun _ => True) (fun n => n = 0) :=
  LeadsTo.induction id fun k => by
    cases k with
    | zero =>
      exact LeadsTo.of_invariant (I := fun _ => True) (fun _ _ => trivial)
        (fun _ _ h => .inl h.2)
    | succ k =>
      have hstep := countdown_step k
      refine LeadsTo.mono_of_invariant (I := fun _ => True) (fun _ _ => trivial)
        (fun _ _ h => h.2) (fun _ _ hn => .inr ⟨trivial, by dsimp; omega⟩) hstep

/-! ### A model, searched -/

private def counterStep (s : Nat) : Bool → Nat × List Nat
  | true => (s + 1, [s + 1])
  | false => (s, [])

private def counterModel : Lanes.Check.Model Nat Bool where
  init := [0]
  next n := if n < 2 then [(true, n + 1)] else []

private def counterProps : List (Lanes.Check.Property Nat) :=
  [ .always "counter_bounded" (fun n => n ≤ 3),
    .sometimes "reached_two" (fun n => n == 2) ]

private def counterSearchReport : Lanes.Check.Report Nat Bool :=
  Lanes.Check.search counterModel counterProps
    { maxStates := 5000 } (fun _ => "ev") []

private theorem counter_search_sound_bridge
    (hf : counterSearchReport.failure = none) (hc : counterSearchReport.complete = true) :
    (counterModel.constrainedSpec (fun _ => true)).Invariant
      (fun n => decide (n ≤ 3) = true) :=
  Lanes.Check.search_sound_toSpec (name := "counter_bounded") hf hc (by simp [counterProps])

/-! ### Outside, Outside.both, and Check.Model.ofOutside -/

private def budgetOutside (limit : Nat) : Outside Bool Nat Nat where
  init := limit
  allow rem _ := if rem > 0 then some (rem - 1) else none

private def unitOutside : Outside Unit Bool Unit where
  init := ()
  allow _ _ := some ()

private def validBothTrace : List ((Nat ⊕ Bool) ⊕ (Bool ⊕ Unit)) :=
  [.inr (.inl true), .inl (.inl 1), .inr (.inr ()), .inr (.inl false)]

private def badBothTrace : List ((Nat ⊕ Bool) ⊕ (Bool ⊕ Unit)) :=
  [.inr (.inl true), .inr (.inl true), .inr (.inl true)]

private example : ((budgetOutside 2).both unitOutside).allows validBothTrace = true := by decide
private example : ((budgetOutside 2).both unitOutside).allows badBothTrace = false := by decide

private theorem both_accepts_example :
    (budgetOutside 2).accepts (Outside.traceFst validBothTrace) ∧
    unitOutside.accepts (Outside.traceSnd validBothTrace) :=
  (Outside.accepts_both_iff (budgetOutside 2) unitOutside validBothTrace).mp
    ((Outside.allows_eq_true_iff_accepts _ _).mp (by decide))

private def boundedCounterReport : Lanes.Check.Report (Nat × Nat) Bool :=
  Lanes.Check.search
    (Lanes.Check.Model.ofOutside 0 counterStep (budgetOutside 2) fun _ => [true])
    [ .always "sum_le_budget" (fun wd => wd.1 + wd.2 ≤ 2),
      .sometimes "spent_all" (fun wd => wd.1 == 2 && wd.2 == 0) ]
    { maxStates := 2000 }
    (fun _ => "ev") []

/-! ### Rpc lifting and Rpc.Port -/

private def echoServer : Rpc.Server Nat String String Empty where
  init := 0
  receive n _ := n + 1
  answer n _ _ := some n

private def validRpcTrace : List (Rpc.Call String ⊕ ((Nat × Rpc.Reply String) ⊕ Empty)) :=
  [ .inl ⟨1, 1000, "ping"⟩,
    .inr (.inl (1, .answer "pong")),
    .inl ⟨2, 1000, "hi"⟩,
    .inr (.inl (2, .unknown)) ]

private def doubleReplyRpcTrace : List (Rpc.Call String ⊕ ((Nat × Rpc.Reply String) ⊕ Empty)) :=
  [ .inl ⟨1, 1000, "ping"⟩,
    .inr (.inl (1, .answer "pong")),
    .inr (.inl (1, .unknown)) ]

private example : echoServer.toOutside.allows validRpcTrace = true := by decide
private example : echoServer.toOutside.allows doubleReplyRpcTrace = false := by decide

private def echoPort : Rpc.Port (Nat × Rpc.Reply String) (Rpc.Call String) String String Empty where
  called c := some c
  replied r := some r

private def validPortTrace : List (Rpc.Call String ⊕ (Nat × Rpc.Reply String)) :=
  [ .inl ⟨7, 500, "a"⟩, .inr (7, .answer "ok") ]

private example : (echoPort.outside echoServer).allows validPortTrace = true := by decide

/-- Executable unit test list for test drivers. -/
def tests : List (String × Bool) :=
  [ ("model/par_search_ok", counterSearchReport.ok),
    ("model/outside_both_allows", ((budgetOutside 2).both unitOutside).allows validBothTrace),
    ("model/outside_both_rejects", !((budgetOutside 2).both unitOutside).allows badBothTrace),
    ("model/with_outside_search_ok", boundedCounterReport.ok),
    ("model/rpc_allows_valid", echoServer.toOutside.allows validRpcTrace),
    ("model/rpc_rejects_double_reply", !echoServer.toOutside.allows doubleReplyRpcTrace),
    ("model/rpc_port_allows_valid", (echoPort.outside echoServer).allows validPortTrace) ]

/-! ### Axiom gates (only Lean's standard axioms) -/

/-- info: 'Lanes.Model.Spec.Invariant.of_inductive' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Spec.Invariant.of_inductive

/-- info: 'Lanes.Model.Refines.id' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.id

/-- info: 'Lanes.Model.Refines.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.trans

/-- info: 'Lanes.Model.Refines.preserves_invariant' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.preserves_invariant

/-- info: 'Lanes.Model.Refines.of_map' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.of_map

/-- info: 'Lanes.Model.LeadsTo.of_invariant' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.of_invariant

/-- info: 'Lanes.Model.LeadsTo.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.trans

/-- info: 'Lanes.Model.LeadsTo.ensures_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.ensures_of_invariant

/-- info: 'Lanes.Model.LeadsTo.induction' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.induction

/-- info: 'Lanes.Model.Outside.after_both_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Outside.after_both_iff

/-- info: 'Lanes.Model.Outside.accepts_both_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Outside.accepts_both_iff

/-- info: 'Lanes.Model.Rpc.Server.answered_le_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Server.answered_le_called

/-- info: 'Lanes.Model.Rpc.Server.invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Server.invariant

/-- info: 'Lanes.Model.Rpc.Port.outside_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Port.outside_read

/-- info: 'Lanes.Model.Rpc.Port.after_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Port.after_outside

/-- info: 'Lanes.Model.Rpc.Port.answered_le_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Port.answered_le_called

/-- info: 'Lanes.Check.Model.reachable_iff_constrainedSpec' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Check.Model.reachable_iff_constrainedSpec

/-- info: 'Lanes.Check.Model.reachable_iff_toSpec' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Model.reachable_iff_toSpec

/-- info: 'Lanes.Check.search_sound_toSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_sound_toSpec

/-- info: 'Lanes.Check.Model.Run.fair_iff_toSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Model.Run.fair_iff_toSpec

end LanesTests.Model
