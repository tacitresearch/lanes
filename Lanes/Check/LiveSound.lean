/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Live
public import Lanes.Check.LassoSound
public import Lanes.Semantics.FairRuns

/-! What `Check.systemLive` reports: a lasso over its nodes that `Lasso.check` accepted, under the obligations of `System.Run.Fair`. -/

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

theorem obligations_due [σ.Inspect] {env : EnvModel σ} {n : Node sys env D} {o : Event σ} :
    o ∈ (obligations env : Fairness (Node sys env D) (Event σ) (Event σ)).due n
      ↔ ∃ ob : Obligation σ, ob.event = o ∧ ob.Due env n.world.state := by
  simp only [obligations, List.mem_filter]
  constructor
  · rintro ⟨-, howed⟩
    cases o with
    | deliver e => exact ⟨.deliver e, rfl, Obligation.due_iff_owed.mpr howed⟩
    | timeout i msg => exact ⟨.timeout i msg, rfl, Obligation.due_iff_owed.mpr howed⟩
    | start i => exact ⟨.start i, rfl, Obligation.due_iff_owed.mpr howed⟩
    | output out => exact ⟨.output out, rfl, Obligation.due_iff_owed.mpr howed⟩
    | input _ | duplicate _ | drop _ | crash _ | restart | tick _ => simp [SysState.owed] at howed
  · rintro ⟨ob, rfl, hdue⟩
    have howed := Obligation.due_iff_owed.mp hdue
    exact ⟨SysState.mem_maybeOwed howed fun i _ _ => Enum.complete i, howed⟩

theorem obligations_restarts [σ.Inspect] {env : EnvModel σ} {n : Node sys env D}
    {l o : Event σ} :
    (obligations env : Fairness (Node sys env D) (Event σ) (Event σ)).restarts n l o = true
      ↔ ∃ ob : Obligation σ, ob.event = o ∧ ob.Restarted n.world.state l := by
  simp only [obligations, List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨i, msg, rfl, -⟩ := SysState.actor?_of_mem_arms h
    exact ⟨.timeout i msg, rfl, Obligation.restarted_iff_mem_arms.mpr h⟩
  · rintro ⟨ob, rfl, h⟩
    exact Obligation.restarted_iff_mem_arms.mp h

theorem obligations_takes [σ.Inspect] {env : EnvModel σ} {l o : Event σ} :
    (obligations env : Fairness (Node sys env D) (Event σ) (Event σ)).takes l o = true ↔ l = o := by
  simp [obligations]

end Lanes.Check
