/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Outside.Basic

/-! Runtime and differential tests for `Check.fingerprint` vs exact `Check.search` on plain models
and `Lanes.Model.Process` models. -/

namespace LanesTests.Checker

open Lanes Lanes.Check Lanes.Model

private def gridModel (side : Nat) : Model (Nat × Nat) String where
  init := [(0, 0)]
  next
    | (x, y) =>
      (if x + 1 < side then [("right", (x + 1, y))] else [])
      ++ (if y + 1 < side then [("down", (x, y + 1))] else [])

private def sameReport {S L : Type} [BEq S] [BEq L] (a b : Report S L) : Bool :=
  let sameTrace (t₁ t₂ : Trace S L) := t₁.init == t₂.init && t₁.steps == t₂.steps
  let sameFail := match a.failure, b.failure with
    | none, none => true
    | some (.violated n₁ t₁), some (.violated n₂ t₂) => n₁ == n₂ && sameTrace t₁ t₂
    | some (.deadlock t₁), some (.deadlock t₂) => sameTrace t₁ t₂
    | some (.unreached u₁), some (.unreached u₂) => u₁ == u₂
    | _, _ => false
  let sameWit := a.witnesses.length == b.witnesses.length &&
    (a.witnesses.zip b.witnesses).all fun ((n₁, t₁), (n₂, t₂)) => n₁ == n₂ && sameTrace t₁ t₂
  sameFail && sameWit && a.states == b.states && a.transitions == b.transitions
    && a.depth == b.depth && a.complete == b.complete && a.coverage == b.coverage

private inductive ProcIn where
  | a
  | b
  deriving DecidableEq, Repr, Hashable

private structure ProcState where
  seenA : Bool := false
  seenB : Bool := false
  count : Nat := 0
  deriving DecidableEq, Repr, Hashable

private def bagProcess (buggy : Bool) : Process ProcState ProcIn Nat where
  init := {}
  step st
    | .a =>
      if st.seenA then (st, [])
      else if buggy && st.seenB then ({ st with seenA := true, count := 99 }, [99])
      else ({ st with seenA := true, count := st.count + 1 }, [1])
    | .b =>
      if st.seenB then (st, [])
      else ({ st with seenB := true, count := st.count + 1 }, [2])

private def bagModel (buggy : Bool) :
    Model (Process.World ProcState ProcIn Nat × List ProcIn) (Process.Event ProcIn Nat) :=
  let driver : Outside ProcIn Nat (List ProcIn) :=
    { init := [.a, .b]
      allow := fun d x => if x ∈ d then some (d.erase x) else none
      observe := fun d _ => d }
  (bagProcess buggy).withOutsideModel driver { mayCrash := false, mayReorder := true } id

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  -- 1. Fingerprint vs exact search parity across verdicts, deadlocks, witnesses and bounds.
  let small := gridModel 8
  let smallProps : List (Property (Nat × Nat)) :=
    [ .always "in bounds" fun (x, y) => x < 8 && y < 8,
      .sometimes "reaches corner" fun (x, y) => x == 7 && y == 7 ]
  let exactOk := Check.search small smallProps {} id ["right", "down"]
  let fpOk := Check.fingerprint small smallProps {} id ["right", "down"]

  let badProps : List (Property (Nat × Nat)) :=
    [ .always "sum below 10" fun (x, y) => x + y < 10 ]
  let exactFail := Check.search small badProps {} id ["right", "down"]
  let fpFail := Check.fingerprint small badProps {} id ["right", "down"]

  let deadOpts : Options (Nat × Nat) := { checkDeadlock := true }
  let exactDead := Check.search small [] deadOpts id ["right", "down"]
  let fpDead := Check.fingerprint small [] deadOpts id ["right", "down"]

  let termOpts : Options (Nat × Nat) :=
    { checkDeadlock := true, terminal := fun (x, y) => x == 7 && y == 7 }
  let exactTerm := Check.search small [] termOpts id ["right", "down"]
  let fpTerm := Check.fingerprint small [] termOpts id ["right", "down"]

  let unreachProps : List (Property (Nat × Nat)) :=
    [ .sometimes "impossible" fun (x, y) => x == 99 && y == 99 ]
  let exactUnreach := Check.search small unreachProps {} id ["right", "down"]
  let fpUnreach := Check.fingerprint small unreachProps {} id ["right", "down"]

  let depthOpts : Options (Nat × Nat) := { maxDepth := some 3 }
  let exactDepth := Check.search small [] depthOpts id ["right", "down"]
  let fpDepth := Check.fingerprint small [] depthOpts id ["right", "down"]

  let capOpts : Options (Nat × Nat) := { maxStates := 20 }
  let exactCap := Check.search small [] capOpts id ["right", "down"]
  let fpCap := Check.fingerprint small [] capOpts id ["right", "down"]

  -- 2. Fingerprint vs exact search on a Process.withOutsideModel (passing and buggy, reordered inbox).
  let procProps : List (Property (Process.World ProcState ProcIn Nat × List ProcIn)) :=
    [ .always "count bounded" fun w => w.1.state.count ≤ 2,
      .sometimes "processed both" fun w => w.1.state.count == 2 ]
  let procExactOk := Check.search (bagModel false) procProps
  let procFpOk := Check.fingerprint (bagModel false) procProps
  let procExactBug := Check.search (bagModel true) procProps
  let procFpBug := Check.fingerprint (bagModel true) procProps
  let fpBugReplays := match procFpBug.failure with
    | some (.violated "count bounded" t) =>
      let final := t.steps.foldl (fun w (ev, _) =>
        match (bagModel true).next w |>.find? (·.1 == ev) with
        | some (_, w') => w'
        | none => w) t.init
      final.1.state.count == 99
    | _ => false

  [ ("fingerprint: matches exact search on passing model, marked fingerprinted (verdict bounded, exitCode 2)",
      exactOk.ok && !fpOk.ok && fpOk.passed && fpOk.fingerprinted
        && fpOk.verdict == .bounded && fpOk.verdict.exitCode == 2
        && sameReport exactOk fpOk),
    ("fingerprint: matches exact search on invariant violation with identical shortest trace",
      (exactFail.failure matches some (.violated "sum below 10" _)) && sameReport exactFail fpFail),
    ("fingerprint: matches exact search on deadlock detection and terminal states",
      (exactDead.failure matches some (.deadlock _)) && sameReport exactDead fpDead
        && exactTerm.ok && fpTerm.passed && fpTerm.fingerprinted && sameReport exactTerm fpTerm),
    ("fingerprint: matches exact search on unreached witness and depth/state bounds",
      (exactUnreach.failure matches some (.unreached ["impossible"]))
        && sameReport exactUnreach fpUnreach
        && !exactDepth.complete && sameReport exactDepth fpDepth
        && !exactCap.complete && exactCap.states == 20 && sameReport exactCap fpCap),
    ("fingerprint: matches exact search on passing and buggy Process models with reordered delivery, and violation replays",
      procExactOk.ok && procFpOk.passed && procFpOk.fingerprinted && sameReport procExactOk procFpOk
        && (procExactBug.failure matches some (.violated "count bounded" _))
        && sameReport procExactBug procFpBug && fpBugReplays) ]

end LanesTests.Checker
