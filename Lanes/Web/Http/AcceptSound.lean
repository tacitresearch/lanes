/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Accept

/-!
What the acceptor's placement keeps: a connection goes to a core that holds the fewest, only
while there is room, also when the acceptor's count of what the cores closed is behind theirs;
it is placed whenever there is room; and cores that differ by at most one connection still do
after it.
-/

@[expose] public section

namespace Lanes.Http.Acceptor

theorem fewest_spec {held : List Nat} {core : Nat} (h : fewest held = some core) :
    ∃ hc : core < held.length, ∀ x ∈ held, held[core] ≤ x := by
  unfold fewest at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hmem, hle⟩ := List.min?_eq_some_iff.mp hm
  exact ⟨List.idxOf_lt_length_of_mem hmem, fun x hx => by simpa using hle x hx⟩

/-- A connection is placed on a core that holds the fewest. -/
theorem place_fewest {connections_max : Nat} {held : List Nat} {core : Nat}
    (h : place connections_max held = some core) :
    ∃ hc : core < held.length, ∀ x ∈ held, held[core] ≤ x := by
  unfold place at h
  split at h
  · exact fewest_spec h
  · cases h

theorem sum_fst_le_snd : ∀ {cores : List (Nat × Nat)}, (∀ c ∈ cores, c.1 ≤ c.2) →
    (cores.map (·.1)).sum ≤ (cores.map (·.2)).sum
  | [], _ => Nat.le_refl _
  | c :: rest, h => by
    have := sum_fst_le_snd (cores := rest) fun c hc => h c (List.mem_cons_of_mem _ hc)
    have := h c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A connection is placed only while the cores hold fewer than `connections_max`. Each of
`cores` is what a core holds and what the acceptor counts it to hold, which is no less: a
core's count of what it closed only grows after the acceptor read it. -/
theorem place_room {connections_max : Nat} {cores : List (Nat × Nat)} {core : Nat}
    (hseen : ∀ c ∈ cores, c.1 ≤ c.2) (h : place connections_max (cores.map (·.2)) = some core) :
    (cores.map (·.1)).sum < connections_max := by
  unfold place at h
  split at h
  · exact Nat.lt_of_le_of_lt (sum_fst_le_snd hseen) ‹_›
  · cases h

/-- While there is room and a core, a connection is placed. -/
theorem place_some {connections_max : Nat} {held : List Nat} (hcores : held ≠ [])
    (hroom : held.sum < connections_max) : (place connections_max held).isSome := by
  cases held with
  | nil => exact absurd rfl hcores
  | cons a rest => simp [place, hroom, fewest, -List.sum_cons]

/-- A connection is refused only when the cores, as the acceptor counts them, hold
`connections_max`, or there is no core. -/
theorem decide_refuse {connections_max : Nat} {held : List Nat}
    (h : decide connections_max held = .refuse) : connections_max ≤ held.sum ∨ held = [] := by
  by_cases hroom : held.sum < connections_max
  · by_cases hcores : held = []
    · exact .inr hcores
    · have := place_some hcores hroom
      unfold decide at h
      split at h
      · cases h
      · simp_all
  · exact .inl (Nat.le_of_not_lt hroom)

theorem mem_modify {held : List Nat} {core : Nat} {f : Nat → Nat} {x : Nat}
    (hc : core < held.length) (hx : x ∈ held.modify core f) : x ∈ held ∨ x = f held[core] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_modify]
  split
  · subst_vars; exact .inr rfl
  · exact .inl (List.getElem_mem _)

/-- Cores that differ by at most one connection still do once a connection is placed. -/
theorem place_balanced {connections_max : Nat} {held : List Nat} {core : Nat}
    (hbal : Balanced held) (h : place connections_max held = some core) :
    Balanced (held.modify core (· + 1)) := by
  obtain ⟨hc, hle⟩ := place_fewest h
  have hmem : held[core] ∈ held := List.getElem_mem hc
  intro a ha b hb
  rcases mem_modify hc ha with ha | rfl <;> rcases mem_modify hc hb with hb | rfl
  · exact hbal a ha b hb
  · have := hbal a ha _ hmem
    omega
  · have := hle b hb
    omega
  · omega

end Lanes.Http.Acceptor
