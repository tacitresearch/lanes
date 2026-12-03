/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.FuzzModel
public import Lanes.Check.System

/-!
Seeded random runs of an actor system, delegating to `Check.fuzzModel` over `World.next`.
A pass here is evidence, never a proof: only `Check.system` with a complete search covers every
state of an instance.
-/

@[expose] public section

namespace Lanes.Check

variable {σ : Signature} {sys : System σ} {D : Type}

/-- `runs` random runs of at most `maxSteps` events each, with seeds from `firstSeed` on. Stops
at the first run that violates an `always` property. -/
def fuzz [Enum σ.Id] (sys : System σ) (sc : Scenario σ D) (props : List (Property (World sys D)))
    (runs : Nat := 1000) (maxSteps : Nat := 1000) (firstSeed : Nat := 0) :
    FuzzReport (World sys D) (Event σ) :=
  let model : Model (World sys D) (Event σ) := {
    init := [World.init sys sc]
    next := fun w => (w.next sc).map fun (ev, next) => (ev, { next with state := next.state.compact }) }
  fuzzModel model props runs maxSteps firstSeed

def FuzzReport.render [σ.Inspect] [sys.Inspect] (r : FuzzReport (World sys D) (Event σ)) :
    String :=
  r.renderModel (fun w => w.state.render) Event.render

end Lanes.Check
