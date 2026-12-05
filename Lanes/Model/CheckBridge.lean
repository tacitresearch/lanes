/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Outside
public import Lanes.Check.SearchSound
public import Lanes.Check.FingerprintSound
public import Lanes.Check.LassoSound
public import Lanes.Check.DstSound

/-! Soundness bridge from `Process` executable `Check.Model`s to `Lanes.Model.Spec`. -/

@[expose] public section

namespace Lanes.Model.Process

variable {S In Out D : Type}

/-- Semantic DST role of a `Process.Event`, for `Check.dstWithRole`. -/
def Event.role : Event In Out → Lanes.Check.Dst.Role
  | .input _ => .input
  | .deliver _ | .output _ => .progress
  | .crash | .restart => .fault

/-- The executable `Check.Model` of a process refines `Process.spec`. -/
theorem model_refines_spec [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (cfg : FaultConfig) (inputs : World S In Out → List In) :
    Refines (p.model cfg inputs).toSpec (p.spec cfg) Eq where
  init w hw := by
    simp only [Lanes.Check.Model.toSpec, model, List.mem_singleton] at hw
    exact ⟨w, hw, rfl⟩
  step w _ ev w' hR htr := by
    subst hR
    exact ⟨[ev], w', .single (model_tr_of_next htr), rfl⟩

/-- The executable `Check.Model` of `p` composed with `o` refines `Process.withOutside`. -/
theorem withOutsideModel_refines [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig) (samples : D → List In) :
    Refines (p.withOutsideModel o cfg samples).toSpec (p.withOutside o cfg) Eq where
  init wd h := by
    simp only [Lanes.Check.Model.toSpec, withOutsideModel, List.mem_singleton] at h
    exact ⟨wd, h, rfl⟩
  step wd _ ev wd' hR htr := by
    subst hR
    exact ⟨[ev], wd', .single (withOutsideModel_tr_of_next htr), rfl⟩

end Lanes.Model.Process
