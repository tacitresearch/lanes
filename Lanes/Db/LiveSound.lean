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
  dsimp only [tick]
  split
  · exact h
  · refine ⟨?_, fun c => ?_, h.2.2⟩
    · rw [length_split]; exact h.1
    · simp only [held]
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

/-! ## Bounded re-check liveness (`Config.interval`) -/

/-- Watch `(c, q)` is notified in `outs`, either individually (`changed`) or via `resync`. -/
def Notified (c : C) (q : Q) (outs : List (Out C Q)) : Prop :=
  (∃ qs, Out.changed c qs ∈ outs ∧ q ∈ qs) ∨ Out.resync c ∈ outs

/-- One re-check followed by one tick, as the periodic timer drives `Live`. -/
def recheckTick [Hashable C] (s : State C Q K V W R) :
    State C Q K V W R × List (Out C Q) :=
  let s1 := (step cfg fp s .recheck).1
  step cfg fp s1 .tick

/-- Run `n` consecutive `(recheck; tick)` cycles, returning the state after `n` cycles. -/
def recheckTicks [Hashable C] (s : State C Q K V W R) : Nat → State C Q K V W R
  | 0 => s
  | n + 1 => recheckTicks (recheckTick cfg fp s).1 n

omit [DecidableEq Q] in
private theorem foldl_resync_inv [Hashable C] [LawfulHashable C]
    (ws : List (Watch C Q R)) (seen : Std.HashSet C) (acc : List (Out C Q))
    (hinv : ∀ c, seen.contains c = true → Out.resync c ∈ acc) :
    let res := ws.foldl (init := (seen, acc)) fun (seen, acc) w =>
      if seen.contains w.conn then (seen, acc)
      else (seen.insert w.conn, .resync w.conn :: acc)
    (∀ c, res.1.contains c = true → Out.resync c ∈ res.2) ∧
      (∀ c, seen.contains c = true → res.1.contains c = true) ∧
      (∀ w ∈ ws, Out.resync w.conn ∈ res.2) := by
  induction ws generalizing seen acc with
  | nil => exact ⟨hinv, fun _ h => h, fun _ hw => by cases hw⟩
  | cons w rest ih =>
    simp only [List.foldl_cons]
    by_cases hc : seen.contains w.conn = true
    · simp only [hc, ite_true]
      obtain ⟨h1, h2, h3⟩ := ih seen acc hinv
      refine ⟨h1, h2, fun w' hw' => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hmem
      · exact h1 _ (h2 _ hc)
      · exact h3 w' hmem
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hinv' : ∀ c, (seen.insert w.conn).contains c = true →
          Out.resync c ∈ Out.resync w.conn :: acc := by
        intro c hci
        rw [Std.HashSet.contains_insert] at hci
        simp only [Bool.or_eq_true, beq_iff_eq] at hci
        rcases hci with rfl | hprev
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv c hprev)
      obtain ⟨h1, h2, h3⟩ := ih (seen.insert w.conn) (.resync w.conn :: acc) hinv'
      refine ⟨h1, fun c hcs => h2 c (by rw [Std.HashSet.contains_insert]; simp [hcs]), fun w' hw' => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hmem
      · exact h1 _ (h2 _ (by rw [Std.HashSet.contains_insert]; simp))
      · exact h3 w' hmem

omit [DecidableEq Q] in
private theorem foldl_changed_inv [Hashable C] [LawfulHashable C]
    (ws : List (Watch C Q R)) (order : List C) (map : Std.HashMap C (List Q))
    (hdom : ∀ (c : C), map[c]?.isSome = true → c ∈ order) :
    let res := ws.foldl (init := (order, map)) fun (order, map) w =>
      match map[w.conn]? with
      | some qs => (order, map.insert w.conn (w.query :: qs))
      | none => (w.conn :: order, map.insert w.conn [w.query])
    (∀ (c : C), res.2[c]?.isSome = true → c ∈ res.1) ∧
      (∀ (c : C) qs, map[c]? = some qs → ∃ qs', res.2[c]? = some qs' ∧ ∀ q ∈ qs, q ∈ qs') ∧
      (∀ w ∈ ws, ∃ qs, res.2[w.conn]? = some qs ∧ w.query ∈ qs) := by
  induction ws generalizing order map with
  | nil =>
    exact ⟨hdom, fun _ qs h => ⟨qs, h, fun _ hq => hq⟩, fun _ hw => by cases hw⟩
  | cons w rest ih =>
    simp only [List.foldl_cons]
    cases hm : map[w.conn]? with
    | some qs =>
      have hdom' : ∀ (c : C), (map.insert w.conn (w.query :: qs))[c]?.isSome = true → c ∈ order := by
        intro c hci
        by_cases heq : w.conn = c
        · subst heq; exact hdom _ (by simp [hm])
        · rw [Std.HashMap.getElem?_insert] at hci; simp only [beq_iff_eq, heq, ↓reduceIte] at hci
          exact hdom c hci
      obtain ⟨h1, h2, h3⟩ := ih order (map.insert w.conn (w.query :: qs)) hdom'
      refine ⟨h1, fun c qs0 h0 => ?_, fun w' hw' => ?_⟩
      · by_cases heq : w.conn = c
        · subst heq
          rw [hm] at h0; cases h0
          obtain ⟨qs', hqs', hsub⟩ := h2 w.conn (w.query :: qs) (by rw [Std.HashMap.getElem?_insert]; simp)
          exact ⟨qs', hqs', fun q hq => hsub q (List.mem_cons_of_mem _ hq)⟩
        · exact h2 c qs0 (by rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq, heq, ↓reduceIte]; exact h0)
      · rcases List.mem_cons.mp hw' with rfl | hmem
        · obtain ⟨qs', hqs', hsub⟩ := h2 w'.conn (w'.query :: qs) (by rw [Std.HashMap.getElem?_insert]; simp)
          exact ⟨qs', hqs', hsub w'.query List.mem_cons_self⟩
        · exact h3 w' hmem
    | none =>
      have hdom' : ∀ (c : C), (map.insert w.conn [w.query])[c]?.isSome = true → c ∈ w.conn :: order := by
        intro c hci
        by_cases heq : w.conn = c
        · subst heq; exact List.mem_cons_self
        · rw [Std.HashMap.getElem?_insert] at hci; simp only [beq_iff_eq, heq, ↓reduceIte] at hci
          exact List.mem_cons_of_mem _ (hdom c hci)
      obtain ⟨h1, h2, h3⟩ := ih (w.conn :: order) (map.insert w.conn [w.query]) hdom'
      refine ⟨h1, fun c qs0 h0 => ?_, fun w' hw' => ?_⟩
      · by_cases heq : w.conn = c
        · subst heq; rw [hm] at h0; cases h0
        · exact h2 c qs0 (by rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq, heq, ↓reduceIte]; exact h0)
      · rcases List.mem_cons.mp hw' with rfl | hmem
        · obtain ⟨qs', hqs', hsub⟩ := h2 w'.conn [w'.query] (by rw [Std.HashMap.getElem?_insert]; simp)
          exact ⟨qs', hqs', hsub w'.query List.mem_cons_self⟩
        · exact h3 w' hmem

omit [DecidableEq Q] in
/-- Every watch in `ws` is notified by `tell s ws`. -/
theorem tell_notifies [Hashable C] [LawfulHashable C] (s : State C Q K V W R)
    (ws : List (Watch C Q R)) {w : Watch C Q R} (hw : w ∈ ws) :
    Notified w.conn w.query (tell s ws) := by
  unfold tell
  split
  · right
    have h := foldl_resync_inv ws ∅ [] (fun c hc => by simp at hc)
    exact List.mem_reverse.mpr (h.2.2 w hw)
  · left
    have h := foldl_changed_inv ws [] ∅ (fun c hc => by simp at hc)
    obtain ⟨qs, hqs, hmem⟩ := h.2.2 w hw
    have hc : w.conn ∈ (ws.foldl (init := ([], (∅ : Std.HashMap C (List Q)))) fun (order, map) w =>
        match map[w.conn]? with
        | some qs => (order, map.insert w.conn (w.query :: qs))
        | none => (w.conn :: order, map.insert w.conn [w.query])).1 :=
      h.1 w.conn (by simp [hqs])
    refine ⟨qs.reverse, ?_, List.mem_reverse.mpr hmem⟩
    have hgetD : (ws.foldl (init := ([], (∅ : Std.HashMap C (List Q)))) fun (order, map) w =>
        match map[w.conn]? with
        | some qs => (order, map.insert w.conn (w.query :: qs))
        | none => (w.conn :: order, map.insert w.conn [w.query])).2.getD w.conn [] = qs := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hqs]; rfl
    rw [← hgetD]
    exact List.mem_map.mpr ⟨w.conn, List.mem_reverse.mpr hc, rfl⟩

private theorem filter_index_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) {i : Nat} (hi : i < l.length), p l[i] = true →
      ∃ j, ∃ hj : j < (l.filter p).length, j ≤ i ∧ (l.filter p)[j] = l[i]
  | [], _, hi, _ => absurd hi (by simp)
  | x :: rest, 0, _, hp => by
    simp only [List.getElem_cons_zero] at hp
    refine ⟨0, ?_, Nat.le_refl _, ?_⟩
    · simp [hp]
    · simp [hp]
  | x :: rest, i + 1, hi, hp => by
    simp only [List.getElem_cons_succ] at hp
    have hi' : i < rest.length := by simpa using hi
    obtain ⟨j, hj, hle, heq⟩ := filter_index_le p rest hi' hp
    cases hx : p x with
    | false =>
      refine ⟨j, ?_, by omega, ?_⟩
      · simpa [hx] using hj
      · simpa [hx] using heq
    | true =>
      refine ⟨j + 1, ?_, by omega, ?_⟩
      · simpa [hx] using Nat.succ_lt_succ hj
      · simpa [hx] using heq

omit [DecidableEq C] [DecidableEq Q] in
private theorem told_watches_irrel (s : State C Q K V W R) (ws' : List (Watch C Q R)) :
    told { s with watches := ws' } = told s := rfl

omit [DecidableEq C] [DecidableEq Q] in
private theorem recheck_any_dirty {ws : List (Watch C Q R)} (hne : ws ≠ []) :
    (recheck cfg ws).any (·.dirty) = true := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w rest =>
    have hr : 0 < cfg.recheck := by unfold Config.recheck; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    simp [recheck, hk]

/-- In one `(recheck; tick)` cycle, a watch at index `i` is either notified immediately, or
strictly advances toward the front by at least `cfg.recheck` positions. -/
theorem recheckTick_advances [Hashable C] [LawfulHashable C] (s : State C Q K V W R)
    {i : Nat} (hi : i < s.watches.length) :
    let w := s.watches[i]
    let (s', outs) := recheckTick cfg fp s
    Notified w.conn w.query outs ∨
      (cfg.recheck ≤ i ∧ ∃ j, ∃ hj : j < s'.watches.length,
        j ≤ i - cfg.recheck ∧ s'.watches[j].conn = w.conn ∧ s'.watches[j].query = w.query) := by
  have hdirty : (recheck cfg s.watches).any (·.dirty) = true :=
    recheck_any_dirty cfg (List.ne_nil_of_length_pos (by omega))
  dsimp only [recheckTick, step, tick]
  simp only [hdirty, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [told_watches_irrel]
  have hrecheck : recheck cfg s.watches =
      (s.watches.take cfg.recheck).map ({ · with dirty := true }) ++ s.watches.drop cfg.recheck := rfl
  by_cases hlt : i < cfg.recheck
  · left
    have hw_take : s.watches[i] ∈ s.watches.take cfg.recheck := by
      have hlen : i < (s.watches.take cfg.recheck).length := by simp only [List.length_take]; omega
      have hget : (s.watches.take cfg.recheck)[i] = s.watches[i] := by simp [List.getElem_take]
      rw [← hget]
      exact List.getElem_mem hlen
    have hmem : { s.watches[i] with dirty := true } ∈
        (recheck cfg s.watches).filter (told s) := by
      rw [List.mem_filter]
      refine ⟨?_, by simp [told]⟩
      rw [hrecheck]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s.watches[i], hw_take, rfl⟩)
    exact tell_notifies (w := { s.watches[i] with dirty := true })
      { s with watches := recheck cfg s.watches } _ hmem
  · have hge : cfg.recheck ≤ i := Nat.le_of_not_lt hlt
    by_cases htold : told s s.watches[i] = true
    · left
      have hw_drop : s.watches[i] ∈ s.watches.drop cfg.recheck := by
        have hlen : i - cfg.recheck < (s.watches.drop cfg.recheck).length := by
          simp only [List.length_drop]; omega
        have hget : (s.watches.drop cfg.recheck)[i - cfg.recheck] = s.watches[i] := by
          simp only [List.getElem_drop, show cfg.recheck + (i - cfg.recheck) = i by omega]
        rw [← hget]
        exact List.getElem_mem hlen
      have hmem : s.watches[i] ∈ (recheck cfg s.watches).filter (told s) := by
        rw [List.mem_filter]
        refine ⟨?_, htold⟩
        rw [hrecheck]
        exact List.mem_append_right _ hw_drop
      exact tell_notifies { s with watches := recheck cfg s.watches } _ hmem
    · right
      refine ⟨hge, ?_⟩
      have htake_empty : ((s.watches.take cfg.recheck).map ({ · with dirty := true })).filter
          (!told s ·) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        simp [told]
      have hfilt : (recheck cfg s.watches).filter (!told s ·) =
          (s.watches.drop cfg.recheck).filter (!told s ·) := by
        rw [hrecheck, List.filter_append, htake_empty, List.nil_append]
      have hdrop_len : i - cfg.recheck < (s.watches.drop cfg.recheck).length := by
        simp only [List.length_drop]; omega
      have hdrop_eq : (s.watches.drop cfg.recheck)[i - cfg.recheck] = s.watches[i] := by
        simp only [List.getElem_drop, show cfg.recheck + (i - cfg.recheck) = i by omega]
      have hnot_told : (!told s (s.watches.drop cfg.recheck)[i - cfg.recheck]) = true := by
        rw [hdrop_eq]; simp [Bool.eq_false_iff.mpr htold]
      obtain ⟨j, hj, hle, hjeq⟩ := filter_index_le
        (!told s ·) (s.watches.drop cfg.recheck) hdrop_len hnot_told
      have hj_filt : j < ((recheck cfg s.watches).filter (!told s ·)).length := by
        rw [hfilt]; exact hj
      have hj' : j < ((recheck cfg s.watches).filter (!told s ·) ++
          ((recheck cfg s.watches).filter (told s)).map
            (fun x : Watch C Q R => { x with dirty := false })).length := by
        rw [List.length_append]; omega
      have hget : ((recheck cfg s.watches).filter (!told s ·) ++
          ((recheck cfg s.watches).filter (told s)).map
            (fun x : Watch C Q R => { x with dirty := false }))[j]'hj' = s.watches[i] := by
        rw [List.getElem_append_left hj_filt]
        simpa [hfilt, hdrop_eq] using hjeq
      exact ⟨j, hj', hle, congrArg Watch.conn hget, congrArg Watch.query hget⟩

private theorem recheck_notifies_aux [Hashable C] [LawfulHashable C] :
    ∀ (k : Nat) (s : State C Q K V W R) {i : Nat} (hi : i < s.watches.length),
      i < k * cfg.recheck →
      ∃ n < k, Notified s.watches[i].conn s.watches[i].query
        (recheckTick cfg fp (recheckTicks cfg fp s n)).2
  | 0, _, _, _, hlt => by simp at hlt
  | k + 1, s, i, hi, hlt => by
    rcases recheckTick_advances cfg fp s hi with hnow | ⟨hge, j, hj, hle, hc, hq⟩
    · exact ⟨0, Nat.zero_lt_succ k, hnow⟩
    · have hjlt : j < k * cfg.recheck := by
        have hr : 0 < cfg.recheck := by unfold Config.recheck; omega
        have : (k + 1) * cfg.recheck = k * cfg.recheck + cfg.recheck := Nat.succ_mul k cfg.recheck
        omega
      obtain ⟨n, hn, hnot⟩ := recheck_notifies_aux k (recheckTick cfg fp s).1 hj hjlt
      refine ⟨n + 1, Nat.succ_lt_succ hn, ?_⟩
      rw [← hc, ← hq]
      exact hnot

/-- **Every watch is notified within `cfg.interval` re-check cycles**, regardless of whether any
commit notification was heard. -/
theorem recheck_notifies_within_interval [Hashable C] [LawfulHashable C]
    {s : State C Q K V W R} (hb : Bounded cfg s) {w : Watch C Q R} (hw : w ∈ s.watches) :
    ∃ n < cfg.interval, Notified w.conn w.query
      (recheckTick cfg fp (recheckTicks cfg fp s n)).2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hlen : s.watches.length ≤ cfg.watches_max := hb.1
  have hr : 0 < cfg.recheck := by unfold Config.recheck; omega
  have hbound : cfg.watches_max ≤ cfg.interval * cfg.recheck := by
    unfold Config.interval
    have hdiv := Nat.div_add_mod (cfg.watches_max + cfg.recheck - 1) cfg.recheck
    have hmod := Nat.mod_lt (cfg.watches_max + cfg.recheck - 1) hr
    rw [Nat.mul_comm]
    omega
  exact recheck_notifies_aux cfg fp cfg.interval s hi (by omega)

end Lanes.Db.Live
