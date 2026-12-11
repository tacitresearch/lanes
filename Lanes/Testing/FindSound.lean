/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.FindDb

/-! A typed `DbM` counterexample found refutes invariant preservation, and a search that ended without one leaves none within its bounds. -/

@[expose] public section

namespace Lanes.Find

open Lanes.Db

namespace Db

/-- **A typed counterexample is a real one**: the `DbM` handler does not preserve the invariant. -/
theorem Counterexample.refutes {S E Q A : Type} [Lanes.Db.DbState S] {h : Moment → Q → DbM .write S E A}
    {cs : List (Lanes.Db.Invariant S)} (e : Counterexample h cs) :
    ¬ ∀ m q db ids i a db' i', All cs db → (h m q).run m ids i db = .ok (a, db', i') → All cs db' :=
  fun hp => e.breaks (hp e.moment e.request e.before (idStream e.ids) 0 e.answer e.after e.nextId e.holds e.runs)

namespace Problem

variable {S Q A E : Type} [Lanes.Db.DbState S] [BEq S] (p : Problem S Q A E)

private theorem over_spend {α : Type} {t : Tally α} {w : Nat} (h : (t.spend w).over = false) :
    t.over = false := by
  unfold Tally.spend at h
  unfold Tally.over at h ⊢
  split at h <;> simp_all

private theorem over_count {α : Type} {t : Tally α} {k : String} {ok ch : Bool}
    (h : (t.count k ok ch).over = false) : t.over = false := by
  simpa [Tally.count, Tally.over] using h

private theorem over_leaf {q : Q} {m : Moment} {ids : List Int64} {db : S} {t : p.Found}
    (h : (p.leaf q m ids db t).over = false) : t.over = false := by
  unfold leaf at h
  by_cases h1 : t.over = true
  · simp [h1] at h
  · exact Bool.eq_false_iff.mpr h1

private theorem leaf_keeps {q : Q} {m : Moment} {ids : List Int64} {db : S} {t : p.Found}
    (h : (p.leaf q m ids db t).over = false) (hpre : All p.invariants db)
    {a : A} {db' : S} {n' : Nat}
    (hrun : (p.handler m q).run m (idStream ids) 0 db = .ok (a, db', n')) :
    All p.invariants db' := by
  unfold leaf at h
  have ht : t.over = false := over_leaf p h
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hs : (t.spend p.work_max).over = true
  · simp [hs] at h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, hpre, ↓reduceDIte] at h
    split at h
    · rename_i answer after nextId runs
      rw [hrun] at runs
      cases runs
      split at h
      · assumption
      · simp [Tally.over] at h
    · rename_i e runs
      rw [hrun] at runs
      cases runs

private theorem foldl_over {α β : Type} {f : Tally α → β → Tally α}
    (hmono : ∀ t x, (f t x).over = false → t.over = false) :
    ∀ {l : List β} {t : Tally α}, (l.foldl f t).over = false →
      t.over = false ∧ ∀ x ∈ l, ∃ t', (f t' x).over = false
  | [], _, h => ⟨h, fun _ hx => by cases hx⟩
  | x :: xs, t, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := foldl_over hmono (l := xs) (t := f t x) h
    exact ⟨hmono t x h1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨t, h1⟩
      · exact h2 y hy⟩

/-- **A typed search that ended without a counterexample leaves none within its bounds**: every
candidate database, request, moment, and id stream tried keeps the invariant. -/
theorem search_none (hfound : p.search.found = none) (hstop : p.search.stopped = false)
    {db : S} (hdb : db ∈ p.dbs) {q : Q} (hq : q ∈ p.requests)
    {m : Moment} (hm : m ∈ p.moments) {ids : List Int64} (hids : ids ∈ p.idStreams)
    (hpre : All p.invariants db) {a : A} {db' : S} {n' : Nat}
    (hrun : (p.handler m q).run m (idStream ids) 0 db = .ok (a, db', n')) :
    All p.invariants db' := by
  have h : p.search.over = false := by simp [Tally.over, hfound, hstop]
  have h1 : ∀ q m db t, (p.idStreams.foldl (init := t) fun t ids => p.leaf q m ids db t).over = false →
      t.over = false ∧ ∀ ids ∈ p.idStreams, ∃ t', (p.leaf q m ids db t').over = false :=
    fun q m db t h => foldl_over (fun _ _ => over_leaf p) h
  have h2 : ∀ q db t, (p.moments.foldl (init := t) fun t m =>
      p.idStreams.foldl (init := t) fun t ids => p.leaf q m ids db t).over = false →
      t.over = false ∧ ∀ m ∈ p.moments, ∃ t',
        (p.idStreams.foldl (init := t') fun t ids => p.leaf q m ids db t).over = false :=
    fun q db t h => foldl_over (fun t m hm => (h1 q m db t hm).1) h
  have h3 : ∀ db t, (p.requests.foldl (init := t) fun t q =>
      p.moments.foldl (init := t) fun t m =>
        p.idStreams.foldl (init := t) fun t ids => p.leaf q m ids db t).over = false →
      t.over = false ∧ ∀ q ∈ p.requests, ∃ t',
        (p.moments.foldl (init := t') fun t m =>
          p.idStreams.foldl (init := t) fun t ids => p.leaf q m ids db t).over = false :=
    fun db t h => foldl_over (fun t q hq => (h2 q db t hq).1) h
  have hstep : ∀ t db, (if t.over || !decide (All p.invariants db) then t else
      p.requests.foldl (init := t) fun t q =>
        p.moments.foldl (init := t) fun t m =>
          p.idStreams.foldl (init := t) fun t ids => p.leaf q m ids db t).over = false →
      t.over = false := by
    intro t db h
    split at h
    · exact h
    · exact (h3 db t h).1
  obtain ⟨-, hdbs⟩ := foldl_over hstep h
  obtain ⟨t0, ht0⟩ := hdbs db hdb
  have hdec : decide (All p.invariants db) = true := decide_eq_true hpre
  have ht0over : t0.over = false := hstep t0 db ht0
  simp only [ht0over, hdec, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at ht0
  obtain ⟨t1, ht1⟩ := (h3 db t0 ht0).2 q hq
  obtain ⟨t2, ht2⟩ := (h2 q db t1 ht1).2 m hm
  obtain ⟨t3, ht3⟩ := (h1 q m db t2 ht2).2 ids hids
  exact p.leaf_keeps ht3 hpre hrun

end Problem

end Db

end Lanes.Find
