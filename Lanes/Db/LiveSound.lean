/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Live

/-! # Live watches keep their bounds: at most `conns_max` connections, `watches_max` watches, `watches_per_conn_max` of a connection, and `log_max` commits -/

@[expose] public section

namespace Lanes.Db.Live

variable {C Q K V W R : Type} [DecidableEq C] [DecidableEq Q] (cfg : Config) (fp : Footprint K V W R)

/-- At most `watches_max` watches, at most `watches_per_conn_max` of each connection, at most
`log_max` commits in the log, and at most `conns_max` connections. -/
def Bounded (s : State C Q K V W R) : Prop :=
  s.watches.length ≤ cfg.watches_max ∧ (∀ c, held s c ≤ cfg.watches_per_conn_max) ∧
    s.log.length ≤ cfg.log_max ∧ s.conns.length ≤ cfg.conns_max

theorem log_bound (log : List (K × W)) :
    (log.drop (log.length - cfg.log_max)).length ≤ cfg.log_max := by
  simp only [List.length_drop]
  omega

omit [DecidableEq Q] in
theorem count_map (l : List (Watch C Q R)) (f : Watch C Q R → Watch C Q R)
    (hf : ∀ w, (f w).conn = w.conn) (c : C) :
    ((l.map f).filter (·.conn == c)).length = (l.filter (·.conn == c)).length := by
  induction l with
  | nil => rfl
  | cons w l ih => by_cases hc : (w.conn == c) = true <;> simp_all

omit [DecidableEq Q] in
theorem count_split (l : List (Watch C Q R)) (p : Watch C Q R → Bool) (f : Watch C Q R → Watch C Q R)
    (hf : ∀ w, (f w).conn = w.conn) (c : C) :
    ((l.filter (!p ·) ++ (l.filter p).map f).filter (·.conn == c)).length = (l.filter (·.conn == c)).length := by
  rw [List.filter_append, List.length_append, count_map _ f hf, List.filter_filter, List.filter_filter]
  induction l with
  | nil => rfl
  | cons w l ih => by_cases hp : p w <;> by_cases hc : (w.conn == c) = true <;> simp_all <;> omega

omit [DecidableEq C] [DecidableEq Q] in
theorem length_split (l : List (Watch C Q R)) (p : Watch C Q R → Bool) (f : Watch C Q R → Watch C Q R) :
    (l.filter (!p ·) ++ (l.filter p).map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.length_append, List.length_map] at ih ⊢
    by_cases hp : p w <;> simp_all <;> omega

omit [DecidableEq Q] in
theorem recheck_count (ws : List (Watch C Q R)) (c : C) :
    ((recheck cfg ws).filter (·.conn == c)).length = (ws.filter (·.conn == c)).length := by
  rw [recheck, List.filter_append, List.length_append, count_map _ (fun w => { w with dirty := true }) (fun _ => rfl),
    ← List.length_append,
    ← List.filter_append, List.take_append_drop]

omit [DecidableEq C] [DecidableEq Q] in
theorem recheck_length (ws : List (Watch C Q R)) : (recheck cfg ws).length = ws.length := by
  simp only [recheck, List.length_append, List.length_map]
  rw [← List.length_append, List.take_append_drop]

omit [DecidableEq Q] in
theorem tick_bound [Hashable C] {s : State C Q K V W R} (h : Bounded cfg s) : Bounded cfg (tick s).1 := by
  refine ⟨?_, fun c => ?_, h.2.2⟩
  · simp only [tick]; rw [length_split]; exact h.1
  · simp only [held, tick]
    rw [count_split _ _ (fun w => { w with dirty := false }) (fun _ => rfl)]
    exact h.2.1 c

theorem watch_bound {s : State C Q K V W R} (h : Bounded cfg s) (c : C) (q : Q) (reads : R) (v : V) :
    Bounded cfg (watch cfg fp s c q reads v).1 := by
  unfold watch
  split
  · refine ⟨by simpa using h.1, fun d => ?_, h.2.2⟩
    simp only [held]
    rw [count_map _ _ (fun w => by split <;> rfl)]
    exact h.2.1 d
  · split
    · exact h
    · next hroom =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_le] at hroom
      refine ⟨by simp; omega, fun d => ?_, h.2.2⟩
      have := h.2.1 d
      simp only [held, List.filter_append, List.length_append] at this hroom ⊢
      by_cases hd : c = d
      · subst hd; simp; omega
      · simp [hd]; exact this

omit [DecidableEq Q] in
theorem filter_bound {s : State C Q K V W R} (h : Bounded cfg s) (p : Watch C Q R → Bool) (cs : List C)
    (hcs : cs.length ≤ s.conns.length) : Bounded cfg { s with watches := s.watches.filter p, conns := cs } := by
  refine ⟨Nat.le_trans List.filter_sublist.length_le h.1, fun c => Nat.le_trans ?_ (h.2.1 c), h.2.2.1,
    Nat.le_trans hcs h.2.2.2⟩
  exact (List.filter_sublist.filter _).length_le

/-- Every step keeps the bounds. -/
theorem step_bound [Hashable C] {s : State C Q K V W R} (h : Bounded cfg s) (x : In C Q K V W R) :
    Bounded cfg (step cfg fp s x).1 := by
  cases x with
  | opened c =>
    simp only [step, opened]
    split
    · exact h
    · split
      · exact h
      · next hfull => exact ⟨h.1, h.2.1, h.2.2.1, by simp; omega⟩
  | watch c q reads v => exact watch_bound cfg fp h c q reads v
  | unwatch c q => exact filter_bound cfg h _ _ (Nat.le_refl _)
  | gone c => exact filter_bound cfg h _ _ List.filter_sublist.length_le
  | commit k writes =>
    refine ⟨by simpa [step, commit] using h.1, fun c => ?_, log_bound cfg _, h.2.2.2⟩
    simp only [step, commit, held]
    rw [count_map _ (fun w => { w with dirty := w.dirty || fp.touches writes w.reads }) (fun _ => rfl)]
    exact h.2.1 c
  | lost v => exact h
  | tick => exact tick_bound cfg h
  | recheck =>
    refine ⟨by simpa [step, recheck_length] using h.1, fun c => ?_, h.2.2⟩
    simp only [step, held]
    rw [recheck_count]
    exact h.2.1 c

omit [DecidableEq Q] in
theorem init_bound : Bounded (C := C) (Q := Q) (K := K) (V := V) (W := W) (R := R) cfg {} :=
  ⟨Nat.zero_le _, fun _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

end Lanes.Db.Live
