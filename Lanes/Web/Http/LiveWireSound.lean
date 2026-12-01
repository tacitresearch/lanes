/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.LiveWire

/-! # Live routes' decisions are sound: a watch kept because it covers what a response read misses no write to it, and a pull loses no change or refusal waiting for its stream -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

theorem within_meets {n o : Span} {c : Change} (h : Span.within n o = true) (hn : c.meets n = true) :
    c.meets o = true := by
  cases n with
  | key t k =>
    cases o with
    | key t' k' =>
      simp only [Span.within, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hn
    | range t' conds =>
      simp only [Span.within, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨rfl, hc⟩ := h
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hn ⊢
      refine ⟨hn.1, fun ⟨i, cond⟩ hi => ?_⟩
      have hk := hc ⟨i, cond⟩ hi
      simp only [Option.any_eq_true] at hk
      obtain ⟨v, hv, hholds⟩ := hk
      have hlt : i < k.length := (List.getElem?_eq_some_iff.mp hv).1
      have hcell := hn.2 i hlt
      cases hci : c.cell i with
      | none => rfl
      | some x =>
        rw [hci] at hcell
        simp only [Option.all_some, beq_iff_eq] at hcell
        rw [List.getD_eq_getElem?_getD, hv, Option.getD_some] at hcell
        simp only [Option.all_some]
        rw [hcell]
        exact hholds
  | range t cs =>
    cases o with
    | key t' k' => simp [Span.within] at h
    | range t' ds =>
      simp only [Span.within, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨rfl, hd⟩ := h
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hn ⊢
      exact ⟨hn.1, fun d hdm => hn.2 d (hd d hdm)⟩

/-- A watch kept because its spans cover what a response read is touched by every commit that
touches what the response read. -/
theorem covered_touches {old new : List Span} {cs : List Change} (h : covered old new = true)
    (ht : Change.touches cs new = true) : Change.touches cs old = true := by
  simp only [covered, List.all_eq_true, List.any_eq_true] at h
  simp only [Change.touches, List.any_eq_true] at ht ⊢
  obtain ⟨c, hc, n, hn, hmeets⟩ := ht
  obtain ⟨o, ho, hwithin⟩ := h n hn
  exact ⟨c, hc, o, ho, within_meets hwithin hmeets⟩

theorem mem_addNew {l : List Nat} {q p : Nat} : p ∈ addNew l q ↔ p ∈ l ∨ p = q := by
  unfold addNew
  split
  · next h => simp only [List.contains_iff_mem] at h; constructor
              · exact .inl
              · rintro (h' | rfl) <;> assumption
  · simp

/-- A change waiting for a stream is told by the event its pull sends, or waits for the next. -/
theorem next_changed {p rest : Pending} {e : String × String} {q : Nat} (hq : q ∈ p.changed)
    (h : p.next = some (e, rest)) :
    e.1 = "full" ∨ e.1 = "resync" ∨ e.1 = "changed" ∨ q ∈ p.refused ∨ q ∈ rest.changed := by
  unfold Pending.next at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inl (by rw [← h.1])
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inl (by rw [← h.1]))
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        by_cases hr : q ∈ p.refused
        · exact .inr (.inr (.inr (.inl hr)))
        · refine .inr (.inr (.inr (.inr ?_)))
          simp only [List.mem_filter, hq, true_and, Bool.not_eq_true']
          simpa using hr
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inr (.inl (by rw [← h.1])))
        · simp at h

/-- A refusal waiting for a stream is told by the event its pull sends, or waits for the next. -/
theorem next_refused {p rest : Pending} {e : String × String} {q : Nat} (hq : q ∈ p.refused)
    (h : p.next = some (e, rest)) : e.1 = "full" ∨ e.1 = "refused" ∨ q ∈ rest.refused := by
  unfold Pending.next at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inl (by rw [← h.1])
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .inr (.inr hq)
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inl (by rw [← h.1]))
      · next hne => simp_all

/-- A pull with something waiting sends an event. -/
theorem next_some {p : Pending} (h : p.full ∨ p.resync ∨ p.refused ≠ [] ∨ p.changed ≠ []) :
    p.next.isSome := by
  unfold Pending.next
  by_cases hf : p.full <;> by_cases hr : p.resync <;> simp_all <;>
    by_cases hd : p.refused = [] <;> simp_all

end Lanes.Http.Live
