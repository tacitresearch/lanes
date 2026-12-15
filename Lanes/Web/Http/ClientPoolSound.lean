/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.ClientPool

/-!
Soundness theorems for `Lanes.Http.ClientPool`:
- `Origins`: bounded directory size (`size_bounded`), permanent closed rejection
  (`closed_rejects`, `closed_touch_rejects`, `closed_stays`), true LRU eviction
  (`lru_evicts_oldest`, `touch_promotes_mru`), key uniqueness (`nodup_preserved`),
  and positive admission witness (`acquire_fresh_admits`).
- `Attempt`: unsafe methods never retry stale connections (`unsafe_never_retries`,
  `unsafe_stale_fails`), safe methods retry stale connections at most once
  (`stale_retry_at_most_once`, `second_stale_fails`), bounded idle-skip loop
  (`idle_skip_bounded`, `idle_skip_exhausted_terminates`), deadline enforcement
  (`deadline_begin_fails`, `deadline_checkedOut_terminates`, `deadline_stale_fails`),
  and positive behavioral witness (`safe_retries_stale_once_and_succeeds`).
-/

@[expose] public section

namespace Lanes.Http.ClientPool

/-! ## `Origins` soundness -/

namespace Origins

private theorem takeKey_length {K V : Type} [DecidableEq K] (key : K) :
    ∀ (xs : List (K × V)),
      match takeKey key xs with
      | (some _, rest) => rest.length + 1 = xs.length
      | (none, rest) => rest = xs
  | [] => rfl
  | (k, v) :: tail => by
    simp only [takeKey]
    by_cases hk : k = key
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have ih := takeKey_length key tail
      cases h : takeKey key tail with
      | mk found rest' =>
        rw [h] at ih
        cases found with
        | none =>
          simp only at ih ⊢
          subst ih
          rfl
        | some p =>
          simp only [List.length_cons] at ih ⊢
          omega

private theorem takeKey_none_of_not_mem {K V : Type} [DecidableEq K] (key : K) :
    ∀ {xs : List (K × V)}, (∀ p ∈ xs, p.1 ≠ key) → takeKey key xs = (none, xs)
  | [], _ => rfl
  | (k, v) :: tail, h => by
    have hk : k ≠ key := h (k, v) (by simp)
    have htail : ∀ p ∈ tail, p.1 ≠ key := fun p hp => h p (by simp [hp])
    simp [takeKey, hk, takeKey_none_of_not_mem key htail]

private theorem takeKey_not_mem_of_none {K V : Type} [DecidableEq K] (key : K) :
    ∀ {xs rest : List (K × V)}, takeKey key xs = (none, rest) → ∀ p ∈ xs, p.1 ≠ key
  | [], _, _, _, hp => by simp at hp
  | (k, v) :: tail, rest, h, p, hp => by
    simp only [takeKey] at h
    split at h
    · simp at h
    · rename_i hne
      cases ht : takeKey key tail with
      | mk found rest' =>
        rw [ht] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hne
        · exact takeKey_not_mem_of_none key ht p hp

private theorem takeKey_mem_rest {K V : Type} [DecidableEq K] (key : K) :
    ∀ {ys zs : List (K × V)} {q : K × V},
      takeKey key ys = (some q, zs) → ∀ y ∈ zs, y ∈ ys
  | [], _, _, h0, _, _ => by simp [takeKey] at h0
  | (k, v) :: tail, zs, q, h0, y, hy => by
    simp only [takeKey] at h0
    split at h0
    · simp only [Prod.mk.injEq, Option.some.injEq] at h0
      obtain ⟨_, rfl⟩ := h0
      exact List.mem_cons_of_mem (k, v) hy
    · cases h1 : takeKey key tail with
      | mk f r =>
        rw [h1] at h0
        simp only [Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (takeKey_mem_rest key h1 y hy)

private theorem takeKey_some_fst {K V : Type} [DecidableEq K] (key : K) :
    ∀ {xs rest : List (K × V)} {p : K × V},
      takeKey key xs = (some p, rest) → p.1 = key
  | [], _, _, h => by simp [takeKey] at h
  | (k, v) :: tail, rest, p, h => by
    simp only [takeKey] at h
    split at h
    · rename_i heq
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact heq
    · cases ht : takeKey key tail with
      | mk found rest' =>
        rw [ht] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact takeKey_some_fst key ht

private theorem takeKey_some_spec {K V : Type} [DecidableEq K] (key : K) :
    ∀ {xs rest : List (K × V)} {p : K × V},
      takeKey key xs = (some p, rest) →
        (xs.map Prod.fst).Nodup →
          (rest.map Prod.fst).Nodup ∧ key ∉ rest.map Prod.fst
  | [], _, _, h, _ => by simp [takeKey] at h
  | (k, v) :: tail, rest, p, h, hnd => by
    simp only [takeKey] at h
    split at h
    · rename_i heq
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact ⟨hnd.2, heq ▸ hnd.1⟩
    · rename_i hne
      cases ht : takeKey key tail with
      | mk found rest' =>
        rw [ht] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.map_cons, List.nodup_cons] at hnd
        have ⟨hnd', hnotmem⟩ := takeKey_some_spec key ht hnd.2
        have hsub : ∀ x ∈ rest'.map Prod.fst, x ∈ tail.map Prod.fst := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact List.mem_map.mpr ⟨q, takeKey_mem_rest key ht q hq, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hk => hnd.1 (hsub k hk), hnd'⟩
        · simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨Ne.symm hne, hnotmem⟩

/-- Every step of `Origins.step` preserves `entries.length ≤ hosts_max`. -/
theorem size_bounded {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (ev : Event K V) (h : s.entries.length ≤ hosts_max) :
    (step hosts_max s ev).1.entries.length ≤ hosts_max := by
  cases ev with
  | close =>
    simp [step]
  | touch key =>
    simp only [step]
    split
    · exact h
    · have hlen := takeKey_length key s.entries
      cases htk : takeKey key s.entries with
      | mk found rest =>
        rw [htk] at hlen
        cases found with
        | none => exact h
        | some p =>
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
  | acquire key fresh =>
    simp only [step]
    split
    · exact h
    · rename_i hopen
      have hpos : hosts_max ≠ 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hopen
        exact hopen.2
      have hlen := takeKey_length key s.entries
      cases htk : takeKey key s.entries with
      | mk found rest =>
        rw [htk] at hlen
        cases found with
        | some p =>
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        | none =>
          simp only
          split
          · simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil]
            omega

/-- Once closed, `acquire` rejects immediately without modifying state. -/
theorem closed_rejects {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (key : K) (fresh : V) (hclosed : s.closed = true) :
    step hosts_max s (.acquire key fresh) = (s, .rejected (some fresh)) := by
  simp [step, hclosed]

/-- Once closed, `touch` rejects immediately without modifying state. -/
theorem closed_touch_rejects {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (key : K) (hclosed : s.closed = true) :
    step hosts_max s (.touch key) = (s, .rejected none) := by
  simp [step, hclosed]

/-- Once closed, the origin directory stays permanently closed across all events. -/
theorem closed_stays {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (ev : Event K V) (hclosed : s.closed = true) :
    (step hosts_max s ev).1.closed = true := by
  cases ev <;> simp [step, hclosed]

/-- When full and open, acquiring a new origin evicts the least-recently-used (head) entry
and appends the new origin at the most-recently-used (tail) position. -/
theorem lru_evicts_oldest {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (oldK : K) (oldV : V) (rest : List (K × V)) (key : K) (fresh : V)
    (hopen : s.closed = false)
    (hpos : 0 < hosts_max)
    (hentries : s.entries = (oldK, oldV) :: rest)
    (hfull : s.entries.length = hosts_max)
    (hnew : ∀ p ∈ s.entries, p.1 ≠ key) :
    step hosts_max s (.acquire key fresh) =
      ({ entries := rest ++ [(key, fresh)], closed := false },
       .use fresh [(oldK, oldV)] none) := by
  have hne0 : hosts_max ≠ 0 := Nat.ne_of_gt hpos
  have htk : takeKey key s.entries = (none, s.entries) := takeKey_none_of_not_mem key hnew
  have hnotlt : ¬ s.entries.length < hosts_max := by omega
  have hdrop : s.entries.length + 1 - hosts_max = 1 := by omega
  simp only [step, hopen, Bool.false_or, beq_iff_eq, hne0, ↓reduceIte, htk, hnotlt, hdrop]
  simp only [hentries, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]

/-- Positive witness: when open and below `hosts_max`, acquiring a fresh origin admits it
with no evictions. -/
theorem acquire_fresh_admits {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (key : K) (fresh : V)
    (hopen : s.closed = false)
    (hroom : s.entries.length < hosts_max)
    (hnew : ∀ p ∈ s.entries, p.1 ≠ key) :
    step hosts_max s (.acquire key fresh) =
      ({ entries := s.entries ++ [(key, fresh)], closed := false },
       .use fresh [] none) := by
  have hne0 : hosts_max ≠ 0 := by omega
  have htk : takeKey key s.entries = (none, s.entries) := takeKey_none_of_not_mem key hnew
  simp only [step, hopen, Bool.false_or, beq_iff_eq, hne0, ↓reduceIte, htk, hroom]

/-- Touching the oldest origin promotes it to the MRU (tail) position, protecting it from the
next LRU eviction. -/
theorem touch_promotes_mru {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (key : K) (v : V) (rest : List (K × V))
    (hopen : s.closed = false)
    (hpos : 0 < hosts_max)
    (hentries : s.entries = (key, v) :: rest) :
    step hosts_max s (.touch key) =
      ({ entries := rest ++ [(key, v)], closed := false }, .use v [] none) := by
  have hne0 : hosts_max ≠ 0 := Nat.ne_of_gt hpos
  simp [step, hopen, hne0, hentries, takeKey]

private theorem nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (hnot : a ∉ xs) : (xs ++ [a]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst hy
  intro hEq
  exact hnot (hEq ▸ hx)

private theorem nodup_drop {α : Type} {xs : List α} (n : Nat) (hnd : xs.Nodup) :
    (xs.drop n).Nodup := by
  induction xs generalizing n with
  | nil => simp
  | cons x tail ih =>
    cases n with
    | zero => simpa using hnd
    | succ k =>
      simp only [List.drop_succ_cons]
      exact ih k (List.nodup_cons.mp hnd).2

/-- Every step preserves uniqueness of origin keys in `entries`. -/
theorem nodup_preserved {K V : Type} [DecidableEq K] (hosts_max : Nat) (s : State K V)
    (ev : Event K V) (hnd : (s.entries.map Prod.fst).Nodup) :
    ((step hosts_max s ev).1.entries.map Prod.fst).Nodup := by
  cases ev with
  | close =>
    simp [step]
  | touch key =>
    simp only [step]
    split
    · exact hnd
    · cases htk : takeKey key s.entries with
      | mk found rest =>
        cases found with
        | none => exact hnd
        | some p =>
          have hp1 : p.1 = key := takeKey_some_fst key htk
          have ⟨hnd', hnot⟩ := takeKey_some_spec key htk hnd
          simp only [List.map_append, List.map_cons, List.map_nil, hp1]
          exact nodup_append_singleton hnd' hnot
  | acquire key fresh =>
    simp only [step]
    split
    · exact hnd
    · cases htk : takeKey key s.entries with
      | mk found rest =>
        cases found with
        | some p =>
          have hp1 : p.1 = key := takeKey_some_fst key htk
          have ⟨hnd', hnot⟩ := takeKey_some_spec key htk hnd
          simp only [List.map_append, List.map_cons, List.map_nil, hp1]
          exact nodup_append_singleton hnd' hnot
        | none =>
          have hnotmem : key ∉ s.entries.map Prod.fst := by
            intro hm
            rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
            exact takeKey_not_mem_of_none key htk p hp hpeq
          simp only
          split
          · simp only [List.map_append, List.map_cons, List.map_nil]
            exact nodup_append_singleton hnd hnotmem
          · simp only [List.map_append, List.map_cons, List.map_nil]
            have hdrop_nd : ((s.entries.drop (s.entries.length + 1 - hosts_max)).map Prod.fst).Nodup := by
              rw [List.map_drop]
              exact nodup_drop _ hnd
            have hdrop_not : key ∉ (s.entries.drop (s.entries.length + 1 - hosts_max)).map Prod.fst := by
              intro hm
              rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
              exact hnotmem (List.mem_map.mpr ⟨p, List.mem_of_mem_drop hp, hpeq⟩)
            exact nodup_append_singleton hdrop_nd hdrop_not

end Origins

/-! ## `Attempt` soundness -/

namespace Attempt

/-- An unsafe HTTP method (`isSafe = false`, e.g. `POST`, `PUT`, `PATCH`, `DELETE`) never
increments `staleRetries` on any event. -/
theorem unsafe_never_retries (s : State) (ev : Event)
    (hunsafe : s.isSafe = false) (hzero : s.staleRetries = 0) :
    (step s ev).1.staleRetries = 0 := by
  cases hdone : s.done with
  | true => simp [step, hdone, hzero]
  | false =>
    cases ev with
    | begin now_ms =>
      simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
      split <;> exact hzero
    | poolRefused why =>
      simp [step, hdone, hzero]
    | checkedOut reusable lastUsed_ms now_ms =>
      simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · split <;> exact hzero
        · exact hzero
      · split <;> exact hzero
    | exchangeResult outcome now_ms =>
      cases outcome with
      | ok =>
        simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
        split <;> exact hzero
      | err why => simp [step, hdone, hzero]
      | stale => simp [step, hdone, hunsafe, hzero]

/-- On an unsafe method, a stale pooled connection immediately terminates with `.incomplete`. -/
theorem unsafe_stale_fails (s : State) (now_ms : Nat)
    (hopen : s.done = false) (hunsafe : s.isSafe = false) :
    step s (.exchangeResult .stale now_ms) = ({ s with done := true }, .fail .incomplete) := by
  simp [step, hopen, hunsafe]

/-- Even a safe method retries a stale pooled connection at most once (`staleRetries ≤ 1`). -/
theorem stale_retry_at_most_once (s : State) (ev : Event) (h : s.staleRetries ≤ 1) :
    (step s ev).1.staleRetries ≤ 1 := by
  cases hdone : s.done with
  | true => simp [step, hdone, h]
  | false =>
    cases ev with
    | begin now_ms =>
      simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
      split <;> exact h
    | poolRefused why =>
      simp [step, hdone, h]
    | checkedOut reusable lastUsed_ms now_ms =>
      simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · split <;> exact h
        · exact h
      · split <;> exact h
    | exchangeResult outcome now_ms =>
      cases outcome with
      | ok =>
        simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
        split <;> exact h
      | err why => simp [step, hdone, h]
      | stale =>
        simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          split
          · exact h
          · simp only [hcond.2]; omega
        · exact h

/-- Once one stale retry has already occurred (`staleRetries = 1`), a second stale error
terminates immediately with `.incomplete`. -/
theorem second_stale_fails (s : State) (now_ms : Nat)
    (hopen : s.done = false) (hretried : s.staleRetries = 1) :
    step s (.exchangeResult .stale now_ms) = ({ s with done := true }, .fail .incomplete) := by
  simp [step, hopen, hretried]

/-- Every step preserves `idleSkips ≤ skip_max`. -/
theorem idle_skip_bounded (s : State) (ev : Event) (h : s.idleSkips ≤ s.skip_max) :
    (step s ev).1.idleSkips ≤ (step s ev).1.skip_max := by
  cases hdone : s.done with
  | true => simp [step, hdone, h]
  | false =>
    cases ev with
    | begin now_ms =>
      simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
      split <;> exact h
    | poolRefused why =>
      simp [step, hdone, h]
    | checkedOut reusable lastUsed_ms now_ms =>
      simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · rename_i hlt
          split <;> (simp only; omega)
        · exact h
      · split <;> exact h
    | exchangeResult outcome now_ms =>
      cases outcome with
      | ok =>
        simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
        split <;> exact h
      | err why => simp [step, hdone, h]
      | stale =>
        simp only [step, hdone, Bool.false_eq_true, ↓reduceIte]
        split
        · split
          · exact h
          · simp
        · exact h

/-- Once `idleSkips` reaches `skip_max`, another expired idle connection terminates the
attempt with `.discardAndFail .noConnection`. -/
theorem idle_skip_exhausted_terminates (s : State) (reusable : Bool) (lastUsed_ms now_ms : Nat)
    (hopen : s.done = false)
    (hexpired : (!reusable || isIdleExpired s.idle_ms lastUsed_ms now_ms) = true)
    (hfull : s.idleSkips = s.skip_max) :
    step s (.checkedOut reusable lastUsed_ms now_ms) =
      ({ s with done := true }, .discardAndFail .noConnection) := by
  have hnotlt : ¬ s.idleSkips < s.skip_max := by omega
  simp [step, hopen, hexpired, hnotlt]

/-- Once the deadline has elapsed (`deadline_ms ≤ now_ms`), `.begin` fails with `.timedOut`. -/
theorem deadline_begin_fails (s : State) (now_ms : Nat)
    (hopen : s.done = false) (hdead : s.deadline_ms ≤ now_ms) :
    step s (.begin now_ms) = ({ s with done := true }, .fail .timedOut) := by
  simp [step, hopen, hdead]

/-- Once the deadline has elapsed, `.checkedOut` always terminates (`done = true`) with
either `.timedOut` or `.noConnection`. -/
theorem deadline_checkedOut_terminates (s : State) (reusable : Bool) (lastUsed_ms now_ms : Nat)
    (hopen : s.done = false) (hdead : s.deadline_ms ≤ now_ms) :
    (step s (.checkedOut reusable lastUsed_ms now_ms)).1.done = true := by
  simp only [step, hopen, hdead, Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> rfl
  · rfl

/-- Once the deadline has elapsed, a stale error on a safe method fails with `.timedOut`
instead of retrying. -/
theorem deadline_stale_fails (s : State) (now_ms : Nat)
    (hopen : s.done = false) (hsafe : s.isSafe = true) (hzero : s.staleRetries = 0)
    (hdead : s.deadline_ms ≤ now_ms) :
    step s (.exchangeResult .stale now_ms) = ({ s with done := true }, .fail .timedOut) := by
  simp [step, hopen, hsafe, hzero, hdead]

/-- Once the deadline has elapsed (`deadline_ms ≤ now_ms`), even an `.ok` exchange
completes as `.fail .timedOut` rather than `.succeed`. -/
theorem deadline_ok_fails (s : State) (now_ms : Nat)
    (hopen : s.done = false) (hdead : s.deadline_ms ≤ now_ms) :
    step s (.exchangeResult .ok now_ms) = ({ s with done := true }, .fail .timedOut) := by
  simp [step, hopen, hdead]

/-- Strictly before the deadline (`now_ms < deadline_ms`), an `.ok` exchange succeeds. -/
theorem ok_before_deadline_succeeds (s : State) (now_ms : Nat)
    (hopen : s.done = false) (hbefore : now_ms < s.deadline_ms) :
    step s (.exchangeResult .ok now_ms) = ({ s with done := true }, .succeed) := by
  have hnotdead : ¬ s.deadline_ms ≤ now_ms := by omega
  simp [step, hopen, hnotdead]

/-- Positive behavioral witness: a safe HTTP method (`GET`/`HEAD`/`OPTIONS`) that receives
a stale pooled connection *does* retry once on a fresh connection and succeeds. -/
theorem safe_retries_stale_once_and_succeeds (start_ms budget_ms idle_ms perHostMax : Nat)
    (hbudget : 0 < budget_ms) (hidle : 0 < idle_ms) :
    let s0 := init true start_ms budget_ms idle_ms perHostMax
    let (s1, a1) := step s0 (.begin start_ms)
    let (s2, a2) := step s1 (.checkedOut true start_ms start_ms)
    let (s3, a3) := step s2 (.exchangeResult .stale start_ms)
    let (s4, a4) := step s3 (.checkedOut true start_ms start_ms)
    let (s5, a5) := step s4 (.exchangeResult .ok start_ms)
    a1 = .checkout budget_ms ∧
    a2 = .send budget_ms ∧
    a3 = .checkout budget_ms ∧
    s3.staleRetries = 1 ∧
    a4 = .send budget_ms ∧
    a5 = .succeed ∧
    s5.done = true := by
  have hnotdead : ¬ start_ms + budget_ms ≤ start_ms := by omega
  have hnotexp : isIdleExpired idle_ms start_ms start_ms = false := by
    simp [isIdleExpired]
    omega
  simp [init, step, hnotdead, hnotexp]

end Attempt

end Lanes.Http.ClientPool
