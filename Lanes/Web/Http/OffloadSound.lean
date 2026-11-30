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
theorem admit_isSome (max : Nat) (waiter : α) (p : Pool α) :
    (admit max waiter p).isSome ↔ p.flying.length < max := by
  unfold admit
  split <;> simp_all

/-- What `finish` gives back is what waited for that call, the one `admit` was given. -/
theorem finish_admit {max : Nat} {waiter : α} {p p' : Pool α} {id : Nat}
    (h : admit max waiter p = some (id, p')) : (finish id p').1 = some waiter := by
  unfold admit at h
  split at h
  · cases h
    simp [finish, List.lookup]
  · cases h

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

private theorem filter_keep {l : List (Nat × α)} {id : Nat} (h : id ∉ l.map (·.1)) :
    l.filter (·.1 != id) = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hx : (x.1 != id) = true := bne_iff_ne.mpr fun e => h.1 e.symm
    simp [hx, ih h.2]

private theorem length_filter_of_lookup {l : List (Nat × α)} {id : Nat} {a : α}
    (nd : (l.map (·.1)).Nodup) (h : l.lookup id = some a) :
    (l.filter (·.1 != id)).length + 1 = l.length := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x t ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases e : id = k
    · subst e
      simp [filter_keep nd.1]
    · have hk : (k != id) = true := bne_iff_ne.mpr fun e' => e e'.symm
      have ht : t.lookup id = some a := by
        have : (id == k) = false := beq_false_of_ne e
        simpa [List.lookup, this] using h
      simp [hk, ih nd.2 ht]

private theorem fresh_filter {l : List (Nat × α)} {next id : Nat}
    (h : (l.map (·.1)).Nodup ∧ ∀ i ∈ l.map (·.1), i < next) :
    ((l.filter (·.1 != id)).map (·.1)).Nodup ∧ ∀ i ∈ (l.filter (·.1 != id)).map (·.1), i < next := by
  have sub : ((l.filter (·.1 != id)).map (·.1)).Sublist (l.map (·.1)) :=
    (List.filter_sublist).map _
  exact ⟨h.1.sublist sub, fun i m => h.2 i (sub.subset m)⟩

private theorem fresh_admit {l : List (Nat × α)} {next : Nat} (a : α)
    (h : (l.map (·.1)).Nodup ∧ ∀ i ∈ l.map (·.1), i < next) :
    (((next, a) :: l).map (·.1)).Nodup ∧ ∀ i ∈ ((next, a) :: l).map (·.1), i < next + 1 := by
  obtain ⟨nd, lt⟩ := h
  simp only [List.map_cons, List.nodup_cons, List.mem_cons]
  refine ⟨⟨fun m => Nat.lt_irrefl _ (lt _ m), nd⟩, ?_⟩
  rintro i (rfl | m)
  · omega
  · have := lt i m; omega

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
      exact ⟨by omega, by omega, fresh_admit () fresh⟩
    · simp only [room, ↓reduceIte, World.Sound, World.Bounded, World.Counted, World.Fresh]
      exact ⟨bounded, by omega, fresh⟩
  | stop => exact ⟨bounded, counted, fresh⟩
  | done id outcome =>
    cases hc : w.pool.flying.lookup id with
    | none =>
      simp only [step, finish, hc]
      exact ⟨bounded, counted, fresh⟩
    | some u =>
      have len := length_filter_of_lookup fresh.1 hc
      have fr := fresh_filter (id := id) fresh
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
    cases admit max () w.pool with
    | none => rfl
    | some r => rfl
  | stop => rfl
  | done id outcome =>
    simp only [step, finish]
    cases w.pool.flying.lookup id <;> cases outcome <;> simp [classify, stopped]

end Lanes.Http.Offload
