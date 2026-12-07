/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.ParserSound
public import Lanes.Lib.Log
import all Lanes.Lib.Log

/-!
What a rendered log line is: one line, since it holds no control character
(`Log.render_printable`), and the JSON text of its canonical record `Record.json`, which the JSON
parser reads back (`Log.parse_render`). Escaping is what makes both hold whatever a message or an
attribute holds: a newline, a quote or a control character in a string is written escaped.
-/

@[expose] public section

namespace Lanes.Log

private theorem mem_dedupAttrs {p : String × Json} :
    ∀ {l : List (String × Json)}, p ∈ dedupAttrs l → p ∈ l
  | [], h => by cases h
  | (k, v) :: rest, h => by
    unfold dedupAttrs at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupAttrs h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupAttrs h)

private theorem pairwise_dedupAttrs :
    ∀ (l : List (String × Json)), (dedupAttrs l).Pairwise (fun a b => a.1 ≠ b.1)
  | [] => .nil
  | (k, v) :: rest => by
    unfold dedupAttrs
    split
    · exact pairwise_dedupAttrs rest
    · rename_i hno
      refine List.pairwise_cons.mpr ⟨fun b hb heq => ?_, pairwise_dedupAttrs rest⟩
      have hmem := mem_dedupAttrs hb
      exact hno (List.any_eq_true.mpr ⟨b, hmem, by simpa using heq.symm⟩)

private theorem fields_distinct (r : Record) :
    r.fields.Pairwise (fun a b => a.1 ≠ b.1) := by
  have hattrs := pairwise_dedupAttrs (r.attrs.filter fun (k, _) => !reservedKeys.contains k)
  have hnotRes : ∀ p ∈ dedupAttrs (r.attrs.filter fun (k, _) => !reservedKeys.contains k),
      p.1 ∉ reservedKeys := by
    intro p hp hres
    have hmem := mem_dedupAttrs hp
    have hfilt := (List.mem_filter.mp hmem).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfilt
    exact hfilt hres
  have hhead : [("time", Json.str (time r.time_ms)), ("level", Json.str r.level.name),
      ("msg", Json.str r.msg)].Pairwise (fun a b => a.1 ≠ b.1) := by
    simp [List.pairwise_cons]
  unfold Record.fields
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hhead, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hattrs, ?_, ?_⟩
    · cases r.requestId <;> simp
    · intro a ha b hb heq
      cases hreq : r.requestId with
      | none => simp [hreq] at hb
      | some id =>
        simp only [hreq, Option.map_some, Option.toList_some, List.mem_singleton] at hb
        subst hb
        exact hnotRes a ha (by rw [heq]; simp [reservedKeys])
  · intro a ha b hb heq
    have haRes : a.1 ∈ reservedKeys := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [reservedKeys]
    rcases List.mem_append.mp hb with hb | hb
    · exact hnotRes b hb (heq ▸ haRes)
    · cases hreq : r.requestId with
      | none => simp [hreq] at hb
      | some id =>
        simp only [hreq, Option.map_some, Option.toList_some, List.mem_singleton] at hb
        subst hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp at heq

private theorem dedupFields_of_pairwise_ne :
    ∀ {l : List (String × Json)}, l.Pairwise (fun a b => a.1 ≠ b.1) → Json.dedupFields l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    obtain ⟨hab, hrest⟩ := List.pairwise_cons.mp h
    have hne : a.1 ≠ b.1 := hab b (by simp)
    rw [Json.dedupFields_cons_cons, ite_eq_right hne, dedupFields_of_pairwise_ne hrest]

private theorem sortFields_perm (l : List (String × Json)) :
    (Json.sortFields l).Perm l :=
  List.mergeSort_perm l _

private theorem pairwise_ne_of_perm {l₁ l₂ : List (String × Json)} (hp : l₁.Perm l₂)
    (h : l₂.Pairwise (fun a b => a.1 ≠ b.1)) : l₁.Pairwise (fun a b => a.1 ≠ b.1) := by
  have hnodup : (l₂.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]; exact h
  have hnodup' : (l₁.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mpr hnodup
  rw [List.Nodup, List.pairwise_map] at hnodup'
  exact hnodup'

private theorem mkObj_fields_perm (r : Record) :
    (Json.dedupFields (Json.sortFields r.fields)).Perm r.fields := by
  have hp := sortFields_perm r.fields
  have hpw := pairwise_ne_of_perm hp (fields_distinct r)
  rw [dedupFields_of_pairwise_ne hpw]
  exact hp

private theorem foldl_max_comm {α : Type} (f : α → Nat) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → ∀ (init : Nat),
      l₁.foldl (fun acc x => max acc (f x)) init = l₂.foldl (fun acc x => max acc (f x)) init := by
  intro l₁ l₂ hp
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih => intro init; simp only [List.foldl_cons]; exact ih _
  | swap x y l =>
    intro init
    simp only [List.foldl_cons]
    congr 1
    omega
  | trans _ _ ih1 ih2 => intro init; exact (ih1 init).trans (ih2 init)

private theorem sortFields_sorted (l : List (String × Json)) :
    (Json.sortFields l).Pairwise (fun a b => a.1 ≤ b.1) := by
  have := List.pairwise_mergeSort (le := fun a b : String × Json => decide (a.1 ≤ b.1))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact Std.le_trans h1 h2)
    (fun a b => by rcases Std.le_total (a := a.1) (b := b.1) with h | h <;> simp [h]) l
  exact this.imp (by simp)

private theorem eq_of_perm_sorted_distinct :
    ∀ {l₁ l₂ : List (String × Json)},
      l₁.Perm l₂ →
      l₁.Pairwise (fun a b => a.1 ≤ b.1) →
      l₁.Pairwise (fun a b => a.1 ≠ b.1) →
      l₂.Pairwise (fun a b => a.1 ≤ b.1) →
      l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hp, _, _, _ => by simpa using hp.length_eq
  | _ :: _, [], hp, _, _, _ => by simpa using hp.length_eq
  | a :: l₁, b :: l₂, hp, hs1, hd1, hs2 => by
    have hmem_b : b ∈ a :: l₁ := hp.symm.subset List.mem_cons_self
    have hmem_a : a ∈ b :: l₂ := hp.subset List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.mp hmem_b with rfl | hb1
      · rfl
      · rcases List.mem_cons.mp hmem_a with rfl | ha2
        · rfl
        · have h1 : a.1 ≤ b.1 := (List.pairwise_cons.mp hs1).1 b hb1
          have h2 : b.1 ≤ a.1 := (List.pairwise_cons.mp hs2).1 a ha2
          have hne : a.1 ≠ b.1 := (List.pairwise_cons.mp hd1).1 b hb1
          exact absurd (Std.le_antisymm h1 h2) hne
    subst hab
    congr 1
    exact eq_of_perm_sorted_distinct (hp.cons_inv)
      (List.pairwise_cons.mp hs1).2 (List.pairwise_cons.mp hd1).2 (List.pairwise_cons.mp hs2).2

private theorem ordered_depth_eq (r : Record) : r.ordered.depth = r.json.depth := by
  unfold Record.ordered Record.json Json.mkObj
  simp only [Json.depth, List.foldl_toArray]
  congr 1
  exact (foldl_max_comm (fun p : String × Json => p.2.depth) (mkObj_fields_perm r) 0).symm

private theorem ordered_digits_eq (r : Record) : r.ordered.digits = r.json.digits := by
  unfold Record.ordered Record.json Json.mkObj
  simp only [Json.digits, List.foldl_toArray]
  exact (foldl_max_comm (fun p : String × Json => p.2.digits) (mkObj_fields_perm r) 0).symm

private theorem ordered_normalize_eq (r : Record) : r.ordered.normalize = r.json.normalize := by
  have hp := sortFields_perm r.fields
  have hpw := pairwise_ne_of_perm hp (fields_distinct r)
  have hdedup : Json.dedupFields (Json.sortFields r.fields) = Json.sortFields r.fields :=
    dedupFields_of_pairwise_ne hpw
  let fn := fun p : String × Json => (p.1, p.2.normalize)
  have hdist_map : (r.fields.map fn).Pairwise (fun a b => a.1 ≠ b.1) := by
    rw [List.pairwise_map]; exact fields_distinct r
  have hp1 : (Json.sortFields (r.fields.map fn)).Perm (r.fields.map fn) := sortFields_perm _
  have hp2 : ((Json.sortFields r.fields).map fn).Perm (r.fields.map fn) := hp.map fn
  have hp3 : (Json.sortFields ((Json.sortFields r.fields).map fn)).Perm ((Json.sortFields r.fields).map fn) :=
    sortFields_perm _
  have hperm_both : (Json.sortFields (r.fields.map fn)).Perm
      (Json.sortFields ((Json.sortFields r.fields).map fn)) :=
    hp1.trans (hp2.symm.trans hp3.symm)
  have hpw1 := pairwise_ne_of_perm hp1 hdist_map
  have hpw3 := pairwise_ne_of_perm (hp3.trans hp2) hdist_map
  have hsort_eq : Json.sortFields (r.fields.map fn) =
      Json.sortFields ((Json.sortFields r.fields).map fn) :=
    eq_of_perm_sorted_distinct hperm_both (sortFields_sorted _) hpw1 (sortFields_sorted _)
  unfold Record.ordered Record.json Json.mkObj
  rw [hdedup]
  simp only [Json.normalize, Json.mkObj]
  rw [dedupFields_of_pairwise_ne hpw1, dedupFields_of_pairwise_ne hpw3, hsort_eq]

/-- A line holds no control character, whatever its record holds. -/
theorem render_printable (r : Record) : ∀ c ∈ (render r).toList, Json.Printable c :=
  Json.compress_printable r.ordered

/-- A record is one line: no newline and no carriage return. -/
theorem render_oneLine (r : Record) : '\n' ∉ (render r).toList ∧ '\r' ∉ (render r).toList :=
  ⟨fun h => absurd (render_printable r _ h) (by decide),
   fun h => absurd (render_printable r _ h) (by decide)⟩

/-- A line is the JSON text of its canonical record: the parser reads it back as `r.json.normalize`,
for any record whose attributes nest within the parser's limits. -/
theorem parse_render (r : Record) {maxDepth maxDigits : Nat} (hd : r.json.depth ≤ maxDepth)
    (hm : r.json.digits ≤ maxDigits) :
    Json.parse (render r) maxDepth maxDigits = .ok r.json.normalize := by
  rw [← ordered_normalize_eq]
  exact Json.parse_compress r.ordered (ordered_depth_eq r ▸ hd) (ordered_digits_eq r ▸ hm)

/-- A record whose attribute values are all flat (depth 0) has JSON depth 1. -/
theorem Record.depth_of_flat (r : Record) (h : ∀ p ∈ r.attrs, p.2.depth = 0) : r.json.depth = 1 := by
  rw [← ordered_depth_eq]
  unfold Record.ordered
  simp only [Json.depth, List.foldl_toArray]
  have hzero : ∀ l : List (String × Json), (∀ p ∈ l, p.2.depth = 0) →
      l.foldl (fun d field => max d field.2.depth) 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.foldl_cons, hl p List.mem_cons_self, Nat.max_self]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  have hfields : ∀ p ∈ r.fields, p.2.depth = 0 := by
    intro p hp
    unfold Record.fields at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp [Json.depth]
      · have hmem := mem_dedupAttrs hp
        exact h p (List.mem_filter.mp hmem).1
    · cases hreq : r.requestId with
      | none => simp [hreq] at hp
      | some id =>
        simp only [hreq, Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp; simp [Json.depth]
  rw [hzero r.fields hfields]

end Lanes.Log
