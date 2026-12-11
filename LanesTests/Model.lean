/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Model
import Lanes.Check
import Lanes.Check.SearchSound
import Lanes.Check.LassoSound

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

/-! ### Lanes.Model.LeadsTo (WF1 + induction) -/

private def countdownSpec : Spec Nat Unit where
  init _ := True
  Tr n _ n' := n > 0 ∧ n' = n - 1

private def countdownDue (n : Nat) (_ : Unit) : Prop := n > 0
private def countdownTakes (_ _ : Unit) : Prop := True

private theorem countdown_step (k : Nat) :
    Lanes.Model.LeadsTo countdownSpec countdownDue countdownTakes
      (fun n => n = k + 1) (fun n => n = k) :=
  Lanes.Model.LeadsTo.ensures_of_invariant (I := fun _ => True) (fun _ _ => trivial) ()
    (fun _ _ _ _ hP _ htr => by
      rcases htr with ⟨_, rfl⟩
      exact .inr (by omega))
    (fun _ _ hP _ => by simp [countdownDue]; omega)
    (fun _ _ _ _ hP _ htr _ => by
      rcases htr with ⟨_, rfl⟩
      omega)

private theorem countdown_reaches_zero :
    Lanes.Model.LeadsTo countdownSpec countdownDue countdownTakes (fun _ => True) (fun n => n = 0) :=
  Lanes.Model.LeadsTo.induction id fun k => by
    cases k with
    | zero =>
      exact Lanes.Model.LeadsTo.of_invariant (I := fun _ => True) (fun _ _ => trivial)
        (fun _ _ h => .inl h.2)
    | succ k =>
      have hstep := countdown_step k
      refine Lanes.Model.LeadsTo.mono_of_invariant (I := fun _ => True) (fun _ _ => trivial)
        (fun _ _ h => h.2) (fun _ _ hn => .inr ⟨trivial, by dsimp; omega⟩) hstep

/-! ### A model, searched -/

private def counterStep (s : Nat) : Bool → Nat × List Nat
  | true => (s + 1, [s + 1])
  | false => (s, [])

private def counterModel : Lanes.Check.Machine Nat Bool where
  init := [0]
  next n := if n < 2 then [(true, n + 1)] else []

private def counterProps : List (Lanes.Check.Property Nat) :=
  [ .always "counter_bounded" (fun n => n ≤ 3),
    .sometimes "reached_two" (fun n => n == 2) ]

private def counterSearchReport : Lanes.Check.Report Nat Bool :=
  Lanes.Check.search counterModel counterProps
    { states_max := 5000 } (fun _ => "ev") []

private theorem counter_search_sound_bridge
    (hf : counterSearchReport.failure = none) (hc : counterSearchReport.complete = true) :
    (counterModel.constrainedSpec (fun _ => true)).Invariant
      (fun n => decide (n ≤ 3) = true) :=
  Lanes.Check.search_sound_toSpec (name := "counter_bounded") hf hc (by simp [counterProps])

/-! ### A component beside its environment, and a server's runs -/

/-- The counter beside a budget that allows one more input while it is not spent. -/
private def boundedCounterModel : Lanes.Check.Machine (Nat × Nat) Bool where
  init := [(0, 2)]
  next := fun (s, rem) =>
    if rem > 0 then [(true, ((counterStep s true).1, rem - 1))] else []

private def boundedCounterReport : Lanes.Check.Report (Nat × Nat) Bool :=
  Lanes.Check.search boundedCounterModel
    [ .always "sum_le_budget" (fun wd => wd.1 + wd.2 ≤ 2),
      .sometimes "spent_all" (fun wd => wd.1 == 2 && wd.2 == 0) ]
    { states_max := 2000 }
    (fun _ => "ev") []

private def echoServer : Rpc.Server Nat String String Empty where
  init := 0
  receive n _ := n + 1
  answer n _ _ := some n

private def validRun : List (Rpc.Step String String Empty) :=
  [.call ⟨1, 1000, "ping"⟩, .reply 1 (.answer "pong"), .call ⟨2, 1000, "hi"⟩, .reply 2 .unknown]

private def doubleReplyRun : List (Rpc.Step String String Empty) :=
  [.call ⟨1, 1000, "ping"⟩, .reply 1 (.answer "pong"), .reply 1 .unknown]

private example : echoServer.allows validRun = true := by decide
private example : echoServer.allows doubleReplyRun = false := by decide

/-- Executable unit test list for test drivers. -/
def tests : List (String × Bool) :=
  [ ("model/par_search_ok", counterSearchReport.ok),
    ("model/component_beside_environment_search_ok", boundedCounterReport.ok),
    ("model/rpc_allows_valid", echoServer.allows validRun),
    ("model/rpc_rejects_double_reply", !echoServer.allows doubleReplyRun) ]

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

/-- info: 'Lanes.Check.Machine.reachable_iff_constrainedSpec' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Check.Machine.reachable_iff_constrainedSpec

/-- info: 'Lanes.Check.Machine.reachable_iff_toSpec' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Machine.reachable_iff_toSpec

/-- info: 'Lanes.Check.search_sound_toSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_sound_toSpec

/-- info: 'Lanes.Check.Machine.Run.fair_iff_toSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Machine.Run.fair_iff_toSpec

end LanesTests.Model
