/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Live
public import Lanes.Check.LassoSound

/-!
# What `Check.systemLive` reports

`systemLive_starved`: a lasso `Check.systemLive` reports, under fairness, is a lasso over the
checker's nodes that `Lasso.check` accepted for one of its properties, under the obligations of
`System.Run.Fair`. `Lasso.check_sound` makes such a lasso a fair run where `==` is equality; on
nodes `==` is `World.Equiv`, and that the loop unrolls through equivalent worlds is not proved.
-/

@[expose] public section

namespace Lanes.Check

variable {σ : Signature} {sys : System σ} {D : Type}

theorem systemLive_starved [σ.Inspect] [sys.Inspect] [BEq D] [Hashable D] {sc : Scenario σ D}
    {props : List (LeadsTo (World sys D))} {opts : Options (World sys D)} {name : String}
    {x : Lasso (World sys D) (Event σ)}
    (h : (systemLive sys sc props opts).failure = some (.starved name x)) :
    ∃ prop ∈ props, prop.name = name ∧ ∃ x' : Lasso (Node sys sc.env D) (Event σ),
      x = x'.map (·.world) ∧ x'.check (model sys sc) (obligations sc.env) prop.toNode = true := by
  simp only [systemLive, ite_true, LiveReport.map, Option.map_eq_some_iff] at h
  obtain ⟨failure, hfailure, hmap⟩ := h
  cases failure with
  | unchecked _ => simp at hmap
  | unreached _ => simp at hmap
  | starved name' x' =>
    simp only [LiveFailure.starved.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨prop', hprop', hname, hcheck⟩ := live_starved hfailure
    obtain ⟨prop, hprop, rfl⟩ := List.mem_map.mp hprop'
    exact ⟨prop, hprop, hname, x', rfl, hcheck⟩

end Lanes.Check
