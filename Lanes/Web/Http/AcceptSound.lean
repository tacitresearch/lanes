/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Accept

/-!
What the acceptor's placement keeps. A connection goes to a core that holds the fewest, and is
placed whenever there is room; cores that differ by at most one connection still do after it.
In every run of the acceptor and its cores (`step`), where cores close at any moment, the
acceptor decides on what it last read and a pipe refuses when it will, the cores have at most
`connections_max` connections open between them and each is counted (`run_sound`).
-/

@[expose] public section

namespace Lanes.Http.Acceptor

theorem fewest_spec {held : List Nat} {core : Fin held.length} (h : fewest held = some core) :
    ∀ x ∈ held, held[core] ≤ x := by
  unfold fewest at h
  split at h
  · rename_i least hleast
    obtain ⟨hmem, hle⟩ := List.min?_eq_some_iff.mp hleast
    cases h
    intro x hx
    simpa using hle x hx
  · cases h

/-- A connection is placed on a core that holds the fewest. -/
theorem place_fewest {connections_max : Nat} {held : List Nat} {core : Fin held.length}
    (h : place connections_max held = some core) : ∀ x ∈ held, held[core] ≤ x := by
  unfold place at h
  split at h
  · exact fewest_spec h
  · cases h

/-- A connection is placed only while the cores, as counted, hold fewer than the bound. -/
theorem place_room {connections_max : Nat} {held : List Nat} {core : Fin held.length}
    (h : place connections_max held = some core) : held.sum < connections_max := by
  unfold place at h
  split at h
  · assumption
  · cases h

/-- A connection the pipe took leaves the count it was offered under. -/
theorem settle_taken (dealt : Nat) : settle dealt true = { dealt, refuse := false } := rfl

/-- While there is room and a core, a connection is placed. -/
theorem place_some {connections_max : Nat} {held : List Nat} (hcores : held ≠ [])
    (hroom : held.sum < connections_max) : (place connections_max held).isSome := by
  cases hmin : held.min? with
  | none => exact absurd (List.min?_eq_none_iff.mp hmin) hcores
  | some least =>
    unfold place fewest
    simp only [hroom, ite_true]
    split
    · rfl
    · simp_all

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

theorem decide_hand {connections_max : Nat} {held : List Nat} {core : Fin held.length}
    (h : decide connections_max held = .hand core) : place connections_max held = some core := by
  unfold decide at h
  split at h
  · cases h
    assumption
  · cases h

theorem mem_modify {α : Type} {l : List α} {i : Nat} {f : α → α} {x : α}
    (hx : x ∈ l.modify i f) : x ∈ l ∨ ∃ y ∈ l, x = f y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_modify]
  rw [List.length_modify] at hj
  split
  · exact .inr ⟨l[j], List.getElem_mem hj, rfl⟩
  · exact .inl (List.getElem_mem hj)

/-- Cores that differ by at most one connection still do once a connection is placed. -/
theorem place_balanced {connections_max : Nat} {held : List Nat} {core : Fin held.length}
    (hbal : Balanced held) (h : place connections_max held = some core) :
    Balanced (held.modify core (· + 1)) := by
  have hle := place_fewest h
  have hmem : held[core] ∈ held := List.getElem_mem core.isLt
  have hnew : ∀ x ∈ held.modify core (· + 1), x ∈ held ∨ x = held[core] + 1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_modify]
    rw [List.length_modify] at hj
    split
    · subst_vars; exact .inr rfl
    · exact .inl (List.getElem_mem hj)
  intro a ha b hb
  rcases hnew a ha with ha | rfl <;> rcases hnew b hb with hb | rfl
  · exact hbal a ha b hb
  · have := hbal a ha _ hmem
    omega
  · have := hle b hb
    omega
  · omega

theorem sum_map_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ c ∈ l, f c ≤ g c) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | c :: rest, h => by
    have := sum_map_le (f := f) (g := g) (l := rest) fun c hc => h c (List.mem_cons_of_mem _ hc)
    have := h c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_modify_le {α : Type} {f : α → Nat} {h : α → α} {k : Nat}
    (hf : ∀ c, f (h c) ≤ f c + k) : ∀ (l : List α) (i : Nat),
    ((l.modify i h).map f).sum ≤ (l.map f).sum + k
  | [], _ => by simp
  | c :: rest, 0 => by
    have := hf c
    simp only [List.modify_zero_cons, List.map_cons, List.sum_cons]
    omega
  | c :: rest, i + 1 => by
    have := sum_map_modify_le hf rest i
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
    omega

theorem counted_modify {l : List Core} {i : Nat} {h : Core → Core}
    (hl : ∀ c ∈ l, c.Counted) (hh : ∀ c, c.Counted → (h c).Counted) :
    ∀ c ∈ l.modify i h, c.Counted := by
  intro c hc
  rcases mem_modify hc with hc | ⟨y, hy, rfl⟩
  · exact hl c hc
  · exact hh y (hl y hy)

/-- A step keeps every connection counted and the cores within the bound. -/
theorem step_sound {connections_max : Nat} {w : World} (hw : w.Sound connections_max)
    (e : Event) : (step connections_max w e).Sound connections_max := by
  obtain ⟨hcounted, hopen⟩ := hw
  cases e with
  | offer =>
    simp only [step]
    split
    · exact ⟨hcounted, hopen⟩
    · split
      · exact ⟨hcounted, hopen⟩
      · rename_i core hdecide
        have hplace := decide_hand hdecide
        refine ⟨counted_modify hcounted fun c hc => ?_, ?_⟩
        · simp only [Core.Counted, offered] at hc ⊢
          omega
        · have hroom := place_room hplace
          have hest : w.open ≤ (w.cores.map Core.estimate).sum :=
            sum_map_le fun c hc => by
              have := hcounted c hc
              simp only [Core.Counted] at this
              simp only [Core.open, Core.estimate, held]
              omega
          have := sum_map_modify_le (f := Core.open) (k := 1)
            (h := fun c => { c with dealt := offered c.dealt, offered := c.offered + 1 })
            (fun c => by simp only [Core.open]; omega) w.cores core
          simp only [World.open] at hest ⊢
          omega
  | answer core taken =>
    refine ⟨counted_modify hcounted fun c hc => ?_, ?_⟩
    · simp only [Core.Counted, Core.answered, settle] at hc ⊢
      split
      · exact hc
      · cases taken <;> simp <;> omega
    · have := sum_map_modify_le (f := Core.open) (k := 0) (h := (·.answered taken))
        (fun c => by
          simp only [Core.open, Core.answered, settle]
          split
          · omega
          · cases taken <;> simp <;> omega) w.cores core
      simp only [World.open, step] at hopen ⊢
      omega
  | read core =>
    refine ⟨counted_modify hcounted fun c hc => ?_, ?_⟩
    · simp only [Core.Counted] at hc ⊢
      omega
    · have := sum_map_modify_le (f := Core.open) (k := 0) (h := fun c => { c with seen := c.left })
        (fun c => by simp [Core.open]) w.cores core
      simp only [World.open, step] at hopen ⊢
      omega
  | take core =>
    refine ⟨counted_modify hcounted fun c hc => ?_, ?_⟩
    · simp only [Core.Counted] at hc ⊢
      split
      · exact hc
      · split <;> (simp only []; omega)
    · have := sum_map_modify_le (f := Core.open) (k := 0)
        (h := fun c => if c.piped = 0 then c
          else if c.stopped then { c with piped := c.piped - 1, left := c.left + 1 }
          else { c with piped := c.piped - 1, serving := c.serving + 1 })
        (fun c => by
          simp only [Core.open]
          split
          · omega
          · split <;> (simp only []; omega)) w.cores core
      simp only [World.open, step] at hopen ⊢
      omega
  | close core =>
    refine ⟨counted_modify hcounted fun c hc => ?_, ?_⟩
    · simp only [Core.Counted] at hc ⊢
      split
      · exact hc
      · simp only []
        omega
    · have := sum_map_modify_le (f := Core.open) (k := 0)
        (h := fun c => if c.serving = 0 then c
          else { c with serving := c.serving - 1, left := c.left + 1 })
        (fun c => by
          simp only [Core.open]
          split
          · omega
          · simp only []
            omega) w.cores core
      simp only [World.open, step] at hopen ⊢
      omega
  | stop => exact ⟨hcounted, hopen⟩
  | halt core =>
    refine ⟨counted_modify hcounted fun c hc => hc, ?_⟩
    have := sum_map_modify_le (f := Core.open) (k := 0) (h := fun c => { c with stopped := true })
      (fun c => by simp [Core.open]) w.cores core
    simp only [World.open, step] at hopen ⊢
    omega

theorem start_sound (connections_max cores : Nat) (started : Bool) :
    (World.start cores started).Sound connections_max := by
  refine ⟨fun c hc => ?_, ?_⟩
  · cases List.eq_of_mem_replicate hc
    exact ⟨rfl, Nat.le_refl _⟩
  · have : ((List.replicate cores ({} : Core)).map Core.open).sum = 0 := by
      induction cores with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, Core.open]
    simp only [World.open, World.start, this]
    exact Nat.zero_le _

/-- In every run from the start, every connection given is counted, and the cores have at most
`connections_max` open between them. -/
theorem run_sound (connections_max cores : Nat) (started : Bool) (events : List Event) :
    (events.foldl (step connections_max) (World.start cores started)).Sound connections_max := by
  suffices h : ∀ w : World, w.Sound connections_max →
      (events.foldl (step connections_max) w).Sound connections_max from
    h _ (start_sound connections_max cores started)
  induction events with
  | nil => exact fun _ h => h
  | cons e rest ih => exact fun w h => ih _ (step_sound h e)

end Lanes.Http.Acceptor
