/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Offload

/-! Proofs of a core's calls of work run off its thread (`Lanes/Web/Http/Offload.lean`). -/

@[expose] public section

namespace Lanes.Http.Offload

/-- A call is admitted exactly while fewer than `max` are in flight. -/
theorem admit_isSome (max : Nat) (p : Pool) :
    (admit max p).isSome ↔ p.flying.length < max := by
  unfold admit
  split <;> simp_all

/-- A request whose work is done after the stop never enters. -/
theorem classify_stopped (outcome : Outcome Q R) :
    ∀ request, classify true outcome ≠ .enter request := by
  cases outcome <;> simp [classify]

/-- Before the stop, a request enters exactly as its work made it. -/
theorem classify_enter (outcome : Outcome Q R) (request : Q) :
    classify false outcome = .enter request ↔ outcome = .enter request := by
  cases outcome <;> simp [classify]

/-- What a core's calls keep at every step. -/
def World.Sound (max : Nat) (w : World) : Prop :=
  w.Bounded max ∧ w.Counted ∧ w.Fresh

theorem World.sound_start (max : Nat) : ({} : World).Sound max := by
  simp [World.Sound, World.Bounded, World.Counted, World.Fresh]

private theorem fresh_admit {p : Pool} (h : p.flying.Nodup ∧ ∀ id ∈ p.flying, id < p.next) :
    (p.next :: p.flying).Nodup ∧ ∀ id ∈ p.next :: p.flying, id < p.next + 1 := by
  obtain ⟨nd, lt⟩ := h
  refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (lt _ m), nd⟩, ?_⟩
  intro id m
  rcases List.mem_cons.mp m with rfl | m
  · omega
  · have := lt id m; omega

private theorem fresh_erase {p : Pool} (id : Nat)
    (h : p.flying.Nodup ∧ ∀ id ∈ p.flying, id < p.next) :
    (p.flying.erase id).Nodup ∧ ∀ i ∈ p.flying.erase id, i < p.next :=
  ⟨h.1.erase id, fun i m => h.2 i (List.mem_of_mem_erase m)⟩

private theorem length_erase_of_contains {l : List Nat} {id : Nat} (h : l.contains id = true) :
    (l.erase id).length + 1 = l.length := by
  have m : id ∈ l := by simpa using h
  have := List.length_erase_of_mem m
  have : 0 < l.length := List.length_pos_of_mem m
  omega

theorem World.sound_step (max : Nat) (w : World) (event : Event) (h : w.Sound max) :
    (step max w event).Sound max := by
  obtain ⟨bounded, counted, fresh⟩ := h
  simp only [World.Bounded, World.Counted, World.Fresh] at bounded counted fresh
  cases event with
  | arrive =>
    unfold step admit
    by_cases room : w.pool.flying.length < max
    · simp only [room, ↓reduceIte, World.Sound, World.Bounded, World.Counted, World.Fresh,
        List.length_cons]
      exact ⟨by omega, by omega, fresh_admit fresh⟩
    · simp only [room, ↓reduceIte, World.Sound, World.Bounded, World.Counted, World.Fresh]
      exact ⟨bounded, by omega, fresh⟩
  | stop => exact ⟨bounded, counted, fresh⟩
  | done id outcome =>
    cases hc : w.pool.flying.contains id
    · simp only [step, finish, hc]
      exact ⟨bounded, counted, fresh⟩
    · have len := length_erase_of_contains hc
      have fr := fresh_erase id fresh
      cases outcome <;> cases hs : w.stopped <;>
        simp only [step, finish, hc, classify, hs, Bool.false_eq_true, ↓reduceIte, World.Sound,
          World.Bounded, World.Counted, World.Fresh] <;>
        exact ⟨by omega, by omega, fr⟩

/-- In every run of a core's calls, at most `max` are in flight, every request that reached the
core was refused, waits for its call, entered or was answered, and each call in flight has a
number of its own. -/
theorem World.sound_run (max : Nat) (events : List Event) :
    (events.foldl (step max) {}).Sound max := by
  suffices ∀ w : World, w.Sound max → (events.foldl (step max) w).Sound max from
    this _ (World.sound_start max)
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun w h => ih _ (World.sound_step max w e h)

/-- No step after the stop lets a request enter. -/
theorem World.step_stopsEntry (max : Nat) (w : World) (event : Event) :
    World.StopsEntry w (step max w event) := by
  intro stopped
  cases event with
  | arrive =>
    simp only [step]
    cases admit max w.pool with
    | none => rfl
    | some r => rfl
  | stop => rfl
  | done id outcome =>
    simp only [step, finish]
    cases w.pool.flying.contains id <;> cases outcome <;> simp [classify, stopped]

end Lanes.Http.Offload
