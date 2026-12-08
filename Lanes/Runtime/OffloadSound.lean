/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Offload

/-! Proofs of a core's calls of work run off its thread (`Lanes/Runtime/Offload.lean`). -/

@[expose] public section

namespace Lanes.Runtime.Offload

/-- A call is taken exactly while the server has not stopped and fewer than `max` run. -/
theorem take_isSome (stopped : Bool) (max running : Nat) :
    (take stopped max running).isSome ↔ stopped = false ∧ running < max := by
  unfold take
  cases stopped <;> split <;> simp_all

/-- `finish` gives back for a call what `start` was given for it. -/
theorem finish_start (waiter : α) (p : Pool α) :
    (finish (start waiter p).1 (start waiter p).2).1 = some waiter := by
  simp [start, finish]

/-- What `finish` gives back for a call is what waits under its number. -/
theorem finish_lookup (id : Nat) (p : Pool α) : (finish id p).1 = p.flying.lookup id := rfl

/-- A request whose work let it in enters exactly as the work made it. -/
theorem classify_enter (told : Told (Except R Q)) (request : Q) :
    classify told = .enter request ↔ told = .done (.ok request) := by
  cases told with
  | done result => cases result <;> simp [classify]
  | failed | expired | stopped | refused => simp [classify]

/-- A thread runs a call's work exactly before the stop and while its waiter waits. -/
theorem runs_iff (stopped waits : Bool) : runs stopped waits = true ↔ stopped = false ∧ waits = true := by
  cases stopped <;> cases waits <;> simp [runs]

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
def World.Sound (max threads : Nat) (w : World) : Prop :=
  w.Bounded max ∧ w.Pooled threads ∧ w.Placed ∧ w.Counted ∧ w.Fresh ∧ w.Once ∧ w.Stopped

theorem World.sound_start (max threads : Nat) : ({} : World).Sound max threads := by
  simp [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
    World.Once, World.Stopped]

private theorem sound_served {w : World} {r : Nat}
    (ond : (w.pool.flying.map (·.2) ++ w.served).Nodup)
    (olt : ∀ x ∈ w.pool.flying.map (·.2) ++ w.served, x < w.arrived) (hr : r = w.arrived) :
    (w.pool.flying.map (·.2) ++ r :: w.served).Nodup
      ∧ ∀ x ∈ w.pool.flying.map (·.2) ++ r :: w.served, x < w.arrived + 1 := by
  subst hr
  have fresh : w.arrived ∉ w.pool.flying.map (·.2) ++ w.served := fun m => by
    have := olt _ m; omega
  refine ⟨List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, ond⟩), fun x m => ?_⟩
  rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp m) with rfl | m
  · omega
  · have := olt x m; omega

private theorem sound_arrive (max threads others : Nat) (w : World) (h : w.Sound max threads) :
    (step max threads w (.arrive others)).Sound max threads := by
  obtain ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, ⟨ond, olt⟩, stopped⟩ := h
  cases ht : take w.stopped max (others + w.running.length) with
  | none =>
    simp only [step, ht]
    dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
      World.Once, World.Stopped]
    exact ⟨bounded, pooled, placed, by simp only [World.Counted] at *; omega, ⟨knd, rnd, rlt, klt⟩,
      sound_served ond olt rfl, stopped⟩
  | some n =>
    have ⟨hs, room⟩ := (take_isSome w.stopped max (others + w.running.length)).mp (by simp [ht])
    simp only [step, ht, start]
    dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
      World.Once, World.Stopped]
    have notRun : w.pool.next ∉ w.running := fun m => by have := rlt _ m; omega
    have notKey : w.pool.next ∉ w.pool.flying.map (·.1) := fun m => by have := klt _ m; omega
    have fresh : w.arrived ∉ w.pool.flying.map (·.2) ++ w.served := fun m => by
      have := olt _ m; omega
    refine ⟨?_, pooled, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [World.Placed] at placed
      simp only [List.append_assoc, List.singleton_append]
      exact (placed.cons _).trans List.perm_middle.symm
    · simp only [World.Counted, List.length_cons] at *; omega
    · simp only [List.map_cons, List.nodup_cons]; exact ⟨notKey, knd⟩
    · exact List.nodup_cons.mpr ⟨notRun, rnd⟩
    · intro id m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := rlt id m; omega
    · intro id m
      simp only [List.map_cons, List.mem_cons] at m
      rcases m with rfl | m
      · omega
      · have := klt id m; omega
    · simp only [List.map_cons, List.cons_append, List.nodup_cons]; exact ⟨fresh, ond⟩
    · intro r m
      simp only [List.map_cons, List.cons_append, List.mem_cons] at m
      rcases m with rfl | m
      · omega
      · have := olt r m; omega
    · simp [hs]

private theorem sound_begin (max threads others : Nat) (late : Bool) (w : World)
    (h : w.Sound max threads) : (step max threads w (.begin others late)).Sound max threads := by
  obtain ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, once, stopped⟩ := h
  cases hq : w.queued with
  | nil =>
    simp only [step, hq]
    exact ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, once, stopped⟩
  | cons id rest =>
    simp only [World.Placed, hq, List.cons_append] at placed
    by_cases full : threads ≤ others + w.started.length
    · simp only [step, hq, full, ↓reduceIte]
      exact ⟨bounded, pooled, by simpa [World.Placed, hq] using placed, counted,
        ⟨knd, rnd, rlt, klt⟩, once, stopped⟩
    · by_cases r : runs (w.stopped || late) (decide (id ∈ w.pool.flying.map (·.1))) = true
      · simp only [step, hq, full, r, ↓reduceIte]
        dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted,
          World.Fresh, World.Once, World.Stopped]
        refine ⟨bounded, ?_, placed.trans List.perm_middle.symm, counted, ⟨knd, rnd, rlt, klt⟩,
          once, stopped⟩
        simp only [List.length_cons]; omega
      · simp only [step, hq, full, r, ↓reduceIte]
        dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted,
          World.Fresh, World.Once, World.Stopped]
        have erased : (w.running.erase id).Perm (rest ++ w.started) := by
          simpa using placed.erase id
        refine ⟨?_, pooled, erased, counted,
          ⟨knd, rnd.erase id, fun i m => rlt i (List.mem_of_mem_erase m), klt⟩, once, stopped⟩
        exact Nat.le_trans (List.length_erase_le ..) bounded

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

private theorem sound_done (max threads : Nat) (w : World) (id : Nat) (outcome : Outcome Unit)
    (h : w.Sound max threads) : (step max threads w (.done id outcome)).Sound max threads := by
  obtain ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, once, stopped⟩ := h
  by_cases hs : id ∈ w.started
  · simp only [step, hs, not_true_eq_false, ↓reduceIte]
    dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
      World.Once, World.Stopped]
    simp only [World.Placed] at placed
    have nd : (w.queued ++ w.started).Nodup := placed.nodup_iff.mp rnd
    have notQ : id ∉ w.queued := fun m => (List.nodup_append.mp nd).2.2 id m id hs rfl
    have erased : (w.running.erase id).Perm (w.queued ++ w.started.erase id) := by
      rw [← List.erase_append_right _ notQ]; exact placed.erase id
    refine ⟨?_, ?_, erased, counted,
      ⟨knd, rnd.erase id, fun i m => rlt i (List.mem_of_mem_erase m), klt⟩, once, stopped⟩
    · exact Nat.le_trans (List.length_erase_le ..) bounded
    · exact Nat.le_trans (List.length_erase_le ..) pooled
  · simp only [step, hs, not_false_eq_true, ↓reduceIte]
    exact ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, once, stopped⟩

private theorem sound_land (max threads : Nat) (w : World) (h : w.Sound max threads) :
    (step max threads w .land).Sound max threads := by
  obtain ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, ⟨ond, olt⟩, stopped⟩ := h
  cases hl : w.landed with
  | nil =>
    simp only [step, hl]
    exact ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, ⟨ond, olt⟩, stopped⟩
  | cons head rest =>
    obtain ⟨id, outcome⟩ := head
    cases hk : w.pool.flying.lookup id with
    | none =>
      simp only [step, hl, finish, hk]
      dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted,
        World.Fresh, World.Once, World.Stopped]
      exact ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, klt⟩, ⟨ond, olt⟩, stopped⟩
    | some r =>
      have len := length_filter knd hk
      have once := sound_take ond olt knd hk
      have knd' := knd.sublist (keys_filter_sub (id := id))
      have klt' : ∀ k ∈ (w.pool.flying.filter (·.1 != id)).map (·.1), k < w.pool.next :=
        fun k m => klt k (mem_keys_filter m).1
      have stopped' : w.stopped = true → w.pool.flying.filter (·.1 != id) = [] := fun s => by
        simp [stopped s]
      simp only [step, hl, finish, hk]
      dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted,
        World.Fresh, World.Once, World.Stopped]
      exact ⟨bounded, pooled, placed, by simp only [World.Counted] at *; omega,
        ⟨knd', rnd, rlt, klt'⟩, once, stopped'⟩

private theorem sound_expire (max threads : Nat) (w : World) (id : Nat) (h : w.Sound max threads) :
    (step max threads w (.expire id)).Sound max threads := by
  obtain ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩ := h
  cases hl : w.pool.flying.lookup id with
  | none =>
    simp only [step, finish, hl]
    dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
      World.Once, World.Stopped]
    exact ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, stopped⟩
  | some r =>
    have len := length_filter knd hl
    simp only [step, finish, hl]
    dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
      World.Once, World.Stopped]
    refine ⟨bounded, pooled, placed, by simp only [World.Counted] at *; omega,
      ⟨knd.sublist (keys_filter_sub (id := id)), rnd, rlt, fun k m => krun k (mem_keys_filter m).1⟩,
      sound_take ond olt knd hl, fun s => by simp [stopped s]⟩

private theorem sound_stop (max threads : Nat) (w : World) (h : w.Sound max threads) :
    (step max threads w .stop).Sound max threads := by
  obtain ⟨bounded, pooled, placed, counted, ⟨knd, rnd, rlt, krun⟩, ⟨ond, olt⟩, _⟩ := h
  have perm : (w.pool.flying.map (·.2) ++ w.served).Perm
      ((w.pool.flying.map (·.2)).reverse ++ w.served) :=
    (List.reverse_perm _).symm.append_right _
  simp only [step, drop]
  dsimp only [World.Sound, World.Bounded, World.Pooled, World.Placed, World.Counted, World.Fresh,
    World.Once, World.Stopped]
  refine ⟨bounded, pooled, placed,
    by simp only [World.Counted, List.length_map, List.length_nil] at *; omega,
    ⟨by simp, rnd, rlt, by simp⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · simpa using perm.nodup_iff.mp ond
  · intro r m
    exact olt r (perm.mem_iff.mpr (by simpa using m))

theorem World.sound_step (max threads : Nat) (w : World) (event : Event)
    (h : w.Sound max threads) : (step max threads w event).Sound max threads := by
  cases event with
  | arrive others => exact sound_arrive max threads others w h
  | begin others late => exact sound_begin max threads others late w h
  | done id outcome => exact sound_done max threads w id outcome h
  | land => exact sound_land max threads w h
  | expire id => exact sound_expire max threads w id h
  | stop => exact sound_stop max threads w h

/-- In every run of a core's calls, at most `max` calls wait or run and at most `threads` run,
each waits for a thread or runs, every request that reached the core is counted, each call has a
number of its own, each request is served once at most and with its own call's result, and
after the stop no request waits for a call. -/
theorem World.sound_run (max threads : Nat) (events : List Event) :
    (events.foldl (step max threads) {}).Sound max threads := by
  suffices ∀ w : World, w.Sound max threads → (events.foldl (step max threads) w).Sound max threads
    from this _ (World.sound_start max threads)
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun w h => ih _ (World.sound_step max threads w e h)

/-- After the stop no result is delivered. -/
theorem World.step_stopsEntry (max threads : Nat) (w : World) (event : Event)
    (h : w.Sound max threads) : World.StopsEntry w (step max threads w event) := by
  intro s
  have empty := h.2.2.2.2.2.2 s
  cases event with
  | arrive others =>
    cases ht : take w.stopped max (others + w.running.length) with
    | none => simp [step, ht]
    | some n => simp [take, s] at ht
  | begin others late =>
    cases hq : w.queued with
    | nil => simp [step, hq]
    | cons id rest =>
      simp only [step, hq]
      split <;> (try split) <;> rfl
  | stop => rfl
  | expire id => simp only [step, finish, empty, List.lookup]
  | done id outcome =>
    by_cases hr : id ∈ w.started
    · simp [step, hr]
    · simp [step, hr]
  | land =>
    cases hl : w.landed with
    | nil => simp [step, hl]
    | cons head rest => simp [step, hl, finish, empty]

/-- A thread starts no work after the stop, nor for a call whose waiter no longer waits, nor
when its clock says it is late: what `begin` starts was started before, or is a call that waits,
before the stop. -/
theorem World.begin_waits (max threads others : Nat) (late : Bool) (w : World) {id : Nat}
    (m : id ∈ (step max threads w (.begin others late)).started) :
    id ∈ w.started ∨ (w.stopped = false ∧ late = false ∧ id ∈ w.pool.flying.map (·.1)) := by
  cases hq : w.queued with
  | nil => simp only [step, hq] at m; exact .inl m
  | cons first rest =>
    simp only [step, hq] at m
    split at m
    · exact .inl m
    · split at m
      · rename_i r
        rcases List.mem_cons.mp m with rfl | m
        · have := (runs_iff _ _).mp r
          simp only [Bool.or_eq_false_iff] at this
          exact .inr ⟨this.1.1, this.1.2, by simpa using this.2⟩
        · exact .inl m
      · exact .inl m

end Lanes.Runtime.Offload
