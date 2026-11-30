/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Offload

/-! Proofs of a core's calls of work run off its thread (`Lanes/Web/Http/Offload.lean`). -/

@[expose] public section

namespace Lanes.Http.Offload

/-- A call is taken exactly while fewer than `max` run. -/
theorem take_isSome (max running : Nat) : (take max running).isSome ↔ running < max := by
  unfold take
  split <;> simp_all

/-- `finish` gives back for a call what `start` was given for it. -/
theorem finish_start (waiter : α) (p : Pool α) :
    (finish (start waiter p).1 (start waiter p).2).1 = some waiter := by
  simp [start, finish]

/-- What `finish` gives back for a call is what waits under its number. -/
theorem finish_lookup (id : Nat) (p : Pool α) : (finish id p).1 = p.flying.lookup id := rfl

/-- A request whose work let it in enters exactly as the work made it. -/
theorem classify_enter (outcome : Outcome Q R) (request : Q) :
    classify outcome = .enter request ↔ outcome = .enter request := by
  cases outcome <;> simp [classify]

/-! ## Lemmas on the pool's list -/

private theorem lookup_none {l : List (Nat × α)} {id : Nat} (h : l.lookup id = none) :
    id ∉ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨k, v⟩ := x
    by_cases e : id = k
    · subst e; simp [List.lookup] at h
    · have : (id == k) = false := beq_false_of_ne e
      simp only [List.lookup, this] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨e, ih h⟩

private theorem filter_keep {l : List (Nat × α)} {id : Nat} (h : id ∉ l.map (·.1)) :
    l.filter (·.1 != id) = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hx : (x.1 != id) = true := bne_iff_ne.mpr fun e => h.1 e.symm
    simp [hx, ih h.2]

/-- Taking the call `id` out of a pool whose numbers differ moves its waiter, and only it. -/
private theorem perm_filter {l : List (Nat × α)} {id : Nat} {a : α}
    (nd : (l.map (·.1)).Nodup) (h : l.lookup id = some a) :
    (l.map (·.2)).Perm (a :: (l.filter (·.1 != id)).map (·.2)) := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x t ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases e : id = k
    · subst e
      have hv : v = a := by simpa [List.lookup] using h
      subst hv
      simp [filter_keep nd.1]
    · have hk : (k != id) = true := bne_iff_ne.mpr fun e' => e e'.symm
      have ht : t.lookup id = some a := by
        have : (id == k) = false := beq_false_of_ne e
        simpa [List.lookup, this] using h
      simp only [List.map_cons, List.filter_cons, hk, ↓reduceIte]
      exact ((ih nd.2 ht).cons v).trans (List.Perm.swap a v _)

private theorem length_filter {l : List (Nat × α)} {id : Nat} {a : α}
    (nd : (l.map (·.1)).Nodup) (h : l.lookup id = some a) :
    (l.filter (·.1 != id)).length + 1 = l.length := by
  have := (perm_filter nd h).length_eq
  simp only [List.length_map, List.length_cons] at this
  omega

private theorem keys_filter_sub {l : List (Nat × α)} {id : Nat} :
    ((l.filter (·.1 != id)).map (·.1)).Sublist (l.map (·.1)) :=
  List.filter_sublist.map _

private theorem mem_keys_filter {l : List (Nat × α)} {id k : Nat}
    (m : k ∈ (l.filter (·.1 != id)).map (·.1)) : k ∈ l.map (·.1) ∧ k ≠ id := by
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at m
  obtain ⟨⟨k', v⟩, ⟨mem, ne⟩, rfl⟩ := m
  exact ⟨List.mem_map.mpr ⟨_, mem, rfl⟩, ne⟩

/-! ## The world -/

/-- What a core's calls keep at every step. -/
def World.Sound (max : Nat) (w : World) : Prop :=
  w.Bounded max ∧ w.Counted ∧ w.Fresh ∧ w.Once ∧ w.Stopped

theorem World.sound_start (max : Nat) : ({} : World).Sound max := by
  simp [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]

private theorem sound_arrive (max : Nat) (w : World) (h : w.Sound max) :
    (step max w .arrive).Sound max := by
  obtain ⟨bounded, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩ := h
  have fresh : w.arrived ∉ w.pool.flying.map (·.2) ++ w.served := fun m => by
    have := olt _ m; omega
  have lt' : ∀ r ∈ w.pool.flying.map (·.2) ++ w.served, r < w.arrived + 1 := fun r m => by
    have := olt r m; omega
  have notRun : w.pool.next ∉ w.running := fun m => by have := rlt _ m; omega
  by_cases hs : w.stopped = true
  · simp only [step, hs, ↓reduceIte]
    dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
    refine ⟨bounded, by simp only [World.Counted] at *; omega, ⟨knd, rnd, rlt, krun⟩, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, ond⟩)
      · intro r m
        rcases List.mem_append.mp m with m | m
        · exact lt' r (List.mem_append_left _ m)
        · rcases List.mem_cons.mp m with rfl | m
          · omega
          · exact lt' r (List.mem_append_right _ m)
    · exact fun _ => stopped hs
  · simp only [Bool.not_eq_true] at hs
    simp only [step, hs, Bool.false_eq_true, ↓reduceIte]
    dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
    cases ht : take max w.running.length with
    | none =>
      simp only
      refine ⟨bounded, by simp only [World.Counted] at *; omega, ⟨knd, rnd, rlt, krun⟩, ?_, ?_⟩
      · refine ⟨List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, ond⟩), ?_⟩
        intro r m
        rcases List.mem_append.mp m with m | m
        · exact lt' r (List.mem_append_left _ m)
        · rcases List.mem_cons.mp m with rfl | m
          · omega
          · exact lt' r (List.mem_append_right _ m)
      · simp
    | some n =>
      have room : w.running.length < max := (take_isSome max _).mp (by simp [ht])
      simp only [start]
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [World.Counted, List.length_cons] at *; omega
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun m => notRun (krun _ m), knd⟩
      · exact List.nodup_cons.mpr ⟨notRun, rnd⟩
      · intro id m
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := rlt id m; omega
      · intro id m
        simp only [List.map_cons, List.mem_cons] at m ⊢
        rcases m with rfl | m
        · exact .inl rfl
        · exact .inr (krun id m)
      · simp only [List.map_cons, List.cons_append, List.nodup_cons]
        exact ⟨fresh, ond⟩
      · intro r m
        simp only [List.map_cons, List.cons_append, List.mem_cons] at m
        rcases m with rfl | m
        · omega
        · exact lt' r m
      · simp

private theorem sound_take {w : World} {id : Nat} {r : Nat} {served : List Nat}
    (ond : (w.pool.flying.map (·.2) ++ served).Nodup)
    (olt : ∀ x ∈ w.pool.flying.map (·.2) ++ served, x < w.arrived)
    (knd : (w.pool.flying.map (·.1)).Nodup) (h : w.pool.flying.lookup id = some r) :
    ((w.pool.flying.filter (·.1 != id)).map (·.2) ++ r :: served).Nodup
      ∧ ∀ x ∈ (w.pool.flying.filter (·.1 != id)).map (·.2) ++ r :: served, x < w.arrived := by
  have perm : (w.pool.flying.map (·.2) ++ served).Perm
      ((w.pool.flying.filter (·.1 != id)).map (·.2) ++ r :: served) :=
    ((perm_filter knd h).append_right served).trans List.perm_middle.symm
  exact ⟨perm.nodup_iff.mp ond, fun x m => olt x (perm.mem_iff.mpr m)⟩

private theorem sound_done (max : Nat) (w : World) (id : Nat) (outcome : Outcome Unit Unit)
    (h : w.Sound max) : (step max w (.done id outcome)).Sound max := by
  obtain ⟨bounded, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩ := h
  by_cases hr : id ∈ w.running
  · have bounded' : (w.running.erase id).length ≤ max := by
      have := List.length_erase_of_mem hr
      have := List.length_pos_of_mem hr
      simp only [World.Bounded] at bounded; omega
    have rnd' := rnd.erase id
    have rlt' : ∀ i ∈ w.running.erase id, i < w.pool.next := fun i m => rlt i (List.mem_of_mem_erase m)
    cases hl : w.pool.flying.lookup id with
    | none =>
      have nk := lookup_none hl
      simp only [step, hr, not_true_eq_false, ↓reduceIte, finish, hl]
      dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
      refine ⟨bounded', counted, ⟨knd, rnd', rlt', ?_⟩, ⟨ond, olt⟩, stopped⟩
      intro k m
      exact (List.mem_erase_of_ne fun e => by subst e; exact nk m).mpr (krun k m)
    | some r =>
      have len := length_filter knd hl
      have once := sound_take ond olt knd hl
      have knd' := knd.sublist (keys_filter_sub (id := id))
      have krun' : ∀ k ∈ (w.pool.flying.filter (·.1 != id)).map (·.1), k ∈ w.running.erase id :=
        fun k m => have ⟨m, ne⟩ := mem_keys_filter m; (List.mem_erase_of_ne ne).mpr (krun k m)
      have stopped' : w.stopped = true → w.pool.flying.filter (·.1 != id) = [] := fun s => by
        simp [stopped s]
      cases outcome <;>
        simp only [step, hr, not_true_eq_false, ↓reduceIte, finish, hl, classify] <;>
        exact ⟨bounded', by simp only [World.Counted] at *; omega, ⟨knd', rnd', rlt', krun'⟩,
          once, stopped'⟩
  · simp only [step, hr, not_false_eq_true, ↓reduceIte]
    dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
    exact ⟨bounded, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩

private theorem sound_expire (max : Nat) (w : World) (id : Nat) (h : w.Sound max) :
    (step max w (.expire id)).Sound max := by
  obtain ⟨bounded, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩ := h
  cases hl : w.pool.flying.lookup id with
  | none =>
    simp only [step, finish, hl]
    dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
    exact ⟨bounded, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩
  | some r =>
    have len := length_filter knd hl
    simp only [step, finish, hl]
    dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
    refine ⟨bounded, by simp only [World.Counted] at *; omega,
      ⟨knd.sublist (keys_filter_sub (id := id)), rnd, rlt, fun k m => krun k (mem_keys_filter m).1⟩,
      sound_take ond olt knd hl, fun s => by simp [stopped s]⟩

private theorem sound_stop (max : Nat) (w : World) (h : w.Sound max) :
    (step max w .stop).Sound max := by
  obtain ⟨bounded, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, _⟩ := h
  have perm : (w.pool.flying.map (·.2) ++ w.served).Perm
      ((w.pool.flying.map (·.2)).reverse ++ w.served) :=
    (List.reverse_perm _).symm.append_right _
  simp only [step, drop]
  dsimp only [World.Sound, World.Bounded, World.Counted, World.Fresh, World.Once, World.Stopped]
  refine ⟨bounded, by simp only [World.Counted, List.length_map, List.length_nil] at *; omega,
    ⟨by simp, rnd, rlt, by simp⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · simpa using perm.nodup_iff.mp ond
  · intro r m
    exact olt r (perm.mem_iff.mpr (by simpa using m))

theorem World.sound_step (max : Nat) (w : World) (event : Event) (h : w.Sound max) :
    (step max w event).Sound max := by
  cases event with
  | arrive => exact sound_arrive max w h
  | done id outcome => exact sound_done max w id outcome h
  | expire id => exact sound_expire max w id h
  | stop => exact sound_stop max w h

/-- In every run of a core's calls, at most `max` calls' work runs, every request that reached
the core is counted, each call has a number of its own, each request is served once at most and
with its own call's result, and after the stop no request waits for a call. -/
theorem World.sound_run (max : Nat) (events : List Event) :
    (events.foldl (step max) {}).Sound max := by
  suffices ∀ w : World, w.Sound max → (events.foldl (step max) w).Sound max from
    this _ (World.sound_start max)
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun w h => ih _ (World.sound_step max w e h)

/-- After the stop no request enters. -/
theorem World.step_stopsEntry (max : Nat) (w : World) (event : Event) (h : w.Sound max) :
    World.StopsEntry w (step max w event) := by
  intro s
  have empty := h.2.2.2.2 s
  cases event with
  | arrive => simp [step, s]
  | stop => rfl
  | expire id => simp only [step, finish, empty, List.lookup]
  | done id outcome =>
    by_cases hr : id ∈ w.running
    · simp [step, hr, finish, empty]
    · simp [step, hr]

end Lanes.Http.Offload
