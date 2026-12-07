/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Model
import Lanes.Check
import LanesTests.Lease

/-! Tests for lightweight deterministic simulation testing (`Lanes/Check/Dst.lean`):
generic `Dst.Role`, `Dst.Policy`, merged `fuzzModel` edge cases, weighted/swarm fault profiles,
chaos-to-heal phases, verified trace shrinking, and three jobs with every fault on the lease
worker, far beyond exhaustive bounds. -/

namespace LanesTests.Dst

open Lanes Lanes.Check

/-! ## 1. Trace shrinking on a noisy model -/

private structure NoisyState where
  stage : Nat
  noise : Nat
  deriving DecidableEq, Hashable

private def noisyModel : Model NoisyState String where
  init := [{ stage := 0, noise := 0 }]
  next s :=
    let step := match s.stage with
      | 0 => [("a", { s with stage := 1 })]
      | 1 => [("b", { s with stage := 2 })]
      | 2 => [("c", { s with stage := 3 })]
      | 3 => [("boom", { s with stage := 4 })]
      | _ => []
    step ++ [("noise", { s with noise := s.noise + 1 })]

private def buildNoisyTrace : Trace NoisyState String := Id.run do
  let mut cur : NoisyState := { stage := 0, noise := 0 }
  let mut steps : List (String × NoisyState) := []
  let seq := List.replicate 12 "noise" ++ ["a"] ++ List.replicate 10 "noise"
    ++ ["b"] ++ List.replicate 12 "noise" ++ ["c"] ++ List.replicate 12 "noise" ++ ["boom"]
  for l in seq do
    match (noisyModel.next cur).find? (·.1 == l) with
    | some (l', nxt) =>
      steps := steps ++ [(l', nxt)]
      cur := nxt
    | none => pure ()
  return { init := { stage := 0, noise := 0 }, steps }

/-! ## 2. Heal-phase fault suppression model -/

private structure HealState where
  phase : Nat
  faultsDuringHeal : Bool := false
  done : Bool := false
  deriving DecidableEq, Hashable

private def healModel (chaosSteps : Nat) : Model HealState String where
  init := [{ phase := 0 }]
  next s :=
    if s.done then []
    else
      let inHeal := s.phase ≥ chaosSteps
      [ ("deliver", { phase := s.phase + 1, faultsDuringHeal := s.faultsDuringHeal,
                      done := s.phase + 1 ≥ chaosSteps + 8 }),
        ("drop", { phase := s.phase + 1, faultsDuringHeal := s.faultsDuringHeal || inHeal,
                   done := false }),
        ("crash", { phase := s.phase + 1, faultsDuringHeal := s.faultsDuringHeal || inHeal,
                    done := false }) ]

/-! ## 3. Buggy process caught, shrunk, and replayed by `Check.dstWithRole` -/

private inductive SimIn where
  | go
  | noop
  deriving DecidableEq, Repr, Hashable

private def simProcess : Lanes.Model.Process Nat SimIn Nat where
  init := 0
  step st
    | .go => (st + 1, [st + 1])
    | .noop => (st, [])

private def simModel :
    Model (Lanes.Model.Process.World Nat SimIn Nat) (Lanes.Model.Process.Event SimIn Nat) :=
  simProcess.model { mayCrash := false, mayReorder := true, maxInbox := some 4 } fun _ => [.go, .noop]

/-! ## 4. Three jobs and every fault at once on the lease worker -/

open LanesTests.LeaseModel in
private def multiJobModel : Model LanesTests.LeaseModel.W LanesTests.LeaseModel.L :=
  Service.model (app { crashes := 2, storeFails := 2, storeUnknowns := 2, callUnknowns := 2 }
    (ids := [1, 2, 3]))

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  -- 1. Trace shrinking reduces a 50-step noisy trace down to the exact 4 essential steps.
  let raw := buildNoisyTrace
  let shrunk := Check.shrinkTrace noisyModel (fun s => s.stage < 4) raw 200
  let shrinkOk := raw.steps.length == 50 && shrunk.steps.length == 4
    && shrunk.labels == ["a", "b", "c", "boom"] && shrunk.last.stage == 4

  -- 2. Swarm profile diversity and determinism.
  let swarmCfg : Dst.Config := { runs := 30, maxSteps := 100, firstSeed := 0, swarm := true }
  let regimes := ((List.range 30).map fun s => (Dst.profileFor swarmCfg s).name).eraseDups
  let rDet1 := Check.dst noisyModel [.always "safe" (·.stage < 4)] id
    { runs := 20, maxSteps := 40, firstSeed := 7, swarm := true }
  let rDet2 := Check.dst noisyModel [.always "safe" (·.stage < 4)] id
    { runs := 20, maxSteps := 40, firstSeed := 7, swarm := true }
  let sameDet := match rDet1.failure, rDet2.failure with
    | some f1, some f2 =>
      f1.seed == f2.seed && f1.profile == f2.profile && f1.trace.labels == f2.trace.labels
        && f1.rawSteps == f2.rawSteps
    | _, _ => false

  -- 3. Heal phase stops weight-0 faults after `chaosSteps` and drains to completion.
  let healCfg : Dst.Config :=
    { runs := 25, maxSteps := 30, firstSeed := 1, swarm := false
      profile := { name := "chaos-then-heal", chaos := Dst.Weights.crashStorm,
                   heal := Dst.Weights.heal, chaosSteps := 10 } }
  let rHeal := Check.dst (healModel 10)
    [ .always "no faults injected during heal phase" (!·.faultsDuringHeal),
      .sometimes "heal phase reaches done" (·.done) ] id healCfg

  -- 4. `Check.dstWithRole` catches a duplicate-go bug on a noisy Process, shrinks it, and replays.
  let bugProps : List (Property (Lanes.Model.Process.World Nat SimIn Nat)) :=
    [ .always "process handles go at most once" fun w => w.state ≤ 1 ]
  let rBug := Check.dstWithRole simModel bugProps Lanes.Model.Process.Event.role
    { runs := 60, maxSteps := 80, firstSeed := 3, swarm := true, shrink := true }
  let bugOk := match rBug.failure with
    | some f =>
      f.property == "process handles go at most once"
        && f.trace.steps.length ≤ f.rawSteps
        && f.trace.steps.length ≤ 6
        && (f.trace.steps.foldl (fun w (ev, _) =>
              match (simModel.next w).find? (·.1 == ev) with
              | some (_, w') => w'
              | none => w) f.trace.init).state > 1
    | none => false

  -- 5. Multi-job (3 jobs) + ALL faults combined on the real outbox worker (far beyond BFS bounds).
  let workerProps : List (Property LanesTests.LeaseModel.W) :=
    Lanes.Db.Lease.invariants LanesTests.LeaseModel.view ++
    [ .sometimes "all 3 jobs are done in one run" fun w =>
        (Lanes.Db.Lease.jobs LanesTests.LeaseModel.q LanesTests.LeaseModel.ref w.db).all
          (·.status == .done),
      .sometimes "a crash occurs during a run" fun w => w.faults.crashes < 2,
      .sometimes "an answer from the store is lost" fun w => w.faults.storeUnknowns < 2 ]
  let rWorker := Check.dstWithRole multiJobModel workerProps Service.Label.role
    { runs := 90, maxSteps := 160, firstSeed := 0, swarm := true }

  -- 6. Generic `dstWithRole` directly on a `Lanes.Model.Process` (typed events, no strings).
  let proc : Lanes.Model.Process Nat Unit Nat :=
    { init := 0
      step := fun n _ => if n < 4 then (n + 1, [n + 1]) else (n, [])
      recover := fun _ => (0, []) }
  let procCfg : Lanes.Model.Process.FaultConfig := { mayCrash := true, maxInbox := some 2 }
  let procModel := proc.model procCfg (fun _ => [()])
  let roleRegimes := ((List.range 30).map fun s => (Dst.roleProfileFor swarmCfg s).name).eraseDups
  let rProcRole := Check.dstWithRole procModel
    [ .always "counter stays ≤ 4" fun w => w.state ≤ 4,
      .sometimes "reaches 4" fun w => w.state == 4,
      .sometimes "crashes at least once" fun w => !w.up ]
    Lanes.Model.Process.Event.role
    { runs := 40, maxSteps := 60, firstSeed := 0, swarm := true }

  -- 7. Step- and state-dependent `dstWithPolicy` suppresses faults during heal phase.
  let policyHeal : Dst.Policy HealState String := fun taken _ l =>
    if taken < 10 then
      match l with | "deliver" => 6 | _ => 8
    else
      match l with | "deliver" => 10 | _ => 0
  let rPolicy := Check.dstWithPolicy (healModel 10)
    [ .always "no faults during heal phase" (!·.faultsDuringHeal),
      .sometimes "heal phase reaches done" (·.done) ]
    policyHeal
    { runs := 25, maxSteps := 30, firstSeed := 1, swarm := false }

  -- 8. Merged `fuzzModel` edge cases: `runs = 0` and empty `m.init` never report `.always` as unreached.
  let edgeProps : List (Property Nat) :=
    [ .always "trivially true" (fun _ => true),
      .sometimes "witness" (fun n => n == 1) ]
  let zeroRuns := Check.fuzzModel ({ init := [0], next := fun _ => [] } : Model Nat Unit)
    edgeProps (runs := 0) (maxSteps := 10)
  let emptyInit := Check.fuzzModel ({ init := [], next := fun _ => [] } : Model Nat Unit)
    edgeProps (runs := 10) (maxSteps := 10)
  let emptyInitAlwaysOnly := Check.fuzzModel ({ init := [], next := fun _ => [] } : Model Nat Unit)
    [.always "trivially true" (fun _ => true)] (runs := 10) (maxSteps := 10)
  let fuzzEdgesOk :=
    zeroRuns.runs == 0 && zeroRuns.failure.isNone && zeroRuns.unreached == ["witness"]
      && emptyInit.runs == 0 && emptyInit.failure.isNone && emptyInit.unreached == ["witness"]
      && emptyInitAlwaysOnly.runs == 0 && emptyInitAlwaysOnly.ok && emptyInitAlwaysOnly.unreached.isEmpty

  [ ("dst: shrinkTrace reduces a 50-step noisy failing trace to the exact 4 essential steps",
      shrinkOk),
    ("dst: swarm profiles cover all 6 distinct fault regimes and replay deterministically by seed",
      regimes.length == 6 && sameDet),
    ("dst: heal phase disables weight-0 faults after chaosSteps and lets progress drain",
      rHeal.ok && rHeal.failure.isNone),
    ("dstWithRole: catches duplicate-go bug on noisy Process, shrinks trace, and replays",
      bugOk),
    ("dstWithRole: 3-job outbox worker under combined crashes, restarts, reordering and store losses keeps all invariants and hits all fault witnesses",
      rWorker.ok && rWorker.failure.isNone && rWorker.unreached.isEmpty),
    ("dstWithRole: covers all 6 swarm regimes and runs directly on Lanes.Model.Process without string kinds",
      roleRegimes.length == 6 && rProcRole.ok && rProcRole.failure.isNone && rProcRole.unreached.isEmpty),
    ("dstWithPolicy: step-dependent policy suppresses faults in heal phase and drains to completion",
      rPolicy.ok && rPolicy.failure.isNone),
    ("fuzzModel: runs=0 and empty m.init report 0 runs and never mark always properties unreached",
      fuzzEdgesOk) ]

end LanesTests.Dst
