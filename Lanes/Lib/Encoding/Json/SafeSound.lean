/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.BasicSound
public import Lanes.Lib.Encoding.Json.Classes
public import Lanes.Lib.Encoding.Json.ParserSound

/-!
`SafeJson` and compressed-length bounds (`depth_le_compress_length`, `digits_le_compress_length`,
`normalize_mkObj_of_normalized`) proving round-trip `Json.parse (Json.compress (toJson a))` for
typed payloads (`Jobs.Payload.ofJson`, `Jobs.Payload.json`).
-/

@[expose] public section

namespace Lanes.Json

/-- A JSON value whose numbers have zero scientific exponent (all integers produced by `ToJson` for
`Nat`, `Int`, `Int64`, `Fin`, and structures/inductives built from them). -/
def NoExponent : Json → Prop
  | .num n => n.exponent = 0
  | .arr elems => ∀ e ∈ elems.toList, NoExponent e
  | .obj fields => ∀ f ∈ fields.toList, NoExponent f.2
  | _ => True
termination_by j => j
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp ‹_›)
       simp only [arr.sizeOf_spec]; omega)
    | (have := sizeOf_field_lt (Array.mem_toList_iff.mp ‹_›)
       simp only [obj.sizeOf_spec]; omega)

private theorem length_le_intercalate {α : Type} (sep : List α) {l : List (List α)} {x : List α}
    (hx : x ∈ l) : x.length ≤ (sep.intercalate l).length := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      simp [List.intercalate]
    | cons b bs =>
      have hstep : sep.intercalate (a :: b :: bs) = a ++ sep ++ sep.intercalate (b :: bs) := by
        simp [List.intercalate, List.intersperse, List.append_assoc]
      rw [hstep]
      simp only [List.length_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih hx; omega

private theorem foldl_max_le {α : Type} (f : α → Nat) (l : List α) (init bound : Nat)
    (hi : init ≤ bound) (hl : ∀ x ∈ l, f x ≤ bound) :
    l.foldl (fun d x => max d (f x)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hi
  | cons a rest ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hl a (by simp)⟩
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

theorem depth_le_compress_length : (j : Json) → j.depth ≤ (compress j).length
  | .null | .bool _ | .num _ | .str _ => by simp [depth]
  | .arr elems => by
    rw [depth, ← String.length_toList, compress_arr, ← Array.foldl_toList]
    simp only [List.length_cons, List.length_append]
    have hmax : elems.toList.foldl (fun d e => max d e.depth) 0 ≤
        ([','].intercalate (elems.toList.map fun e => (compress e).toList)).length := by
      apply foldl_max_le _ _ _ _ (Nat.zero_le _)
      intro e he
      have ih := depth_le_compress_length e
      have hmem : (compress e).toList ∈ elems.toList.map (fun e => (compress e).toList) :=
        List.mem_map_of_mem he
      have hle := length_le_intercalate [','] hmem
      rw [String.length_toList] at hle
      omega
    omega
  | .obj fields => by
    rw [depth, ← String.length_toList, compress_obj, ← Array.foldl_toList]
    simp only [List.length_cons, List.length_append]
    have hmax : fields.toList.foldl (fun d f => max d f.2.depth) 0 ≤
        ([','].intercalate (fields.toList.map fun f =>
          (renderString f.1 "").toList ++ ':' :: (compress f.2).toList)).length := by
      apply foldl_max_le _ _ _ _ (Nat.zero_le _)
      intro f hf
      have ih := depth_le_compress_length f.2
      have hmem := List.mem_map_of_mem
        (f := fun f : String × Json =>
          (renderString f.1 "").toList ++ ':' :: (compress f.2).toList) hf
      have hle := length_le_intercalate [','] hmem
      simp only [List.length_append, List.length_cons, String.length_toList] at hle
      omega
    omega
termination_by j => j
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp ‹_›)
       simp only [arr.sizeOf_spec]; omega)
    | (have := sizeOf_field_lt (Array.mem_toList_iff.mp ‹_›)
       simp only [obj.sizeOf_spec]; omega)

private theorem natDigits_le_intRepr (m : Int) :
    (Nat.toDigits 10 m.natAbs).length ≤ m.repr.length := by
  rw [← String.length_toList, Int.repr_eq_ite]
  split
  · next h =>
    rw [Nat.toList_repr]
    have hnat : m.toNat = m.natAbs := by omega
    rw [hnat]
    exact Nat.le_refl _
  · next h =>
    rw [String.toList_append, List.length_append, Nat.toList_repr]
    have hnat : (-m).toNat = m.natAbs := by omega
    rw [hnat]
    omega

theorem digits_le_compress_length : (j : Json) → NoExponent j → j.digits ≤ (compress j).length
  | .null, _ | .bool _, _ | .str _, _ => by simp [digits]
  | .num n, hne => by
    simp only [NoExponent] at hne
    have hcomp : compress (.num n) = n.mantissa.repr := by
      simp [compress, compressTo, JsonNumber.toString, hne, Int.toString_eq_repr]
    simp only [digits, JsonNumber.digits, hne, Nat.add_zero, hcomp]
    exact natDigits_le_intRepr n.mantissa
  | .arr elems, hne => by
    simp only [NoExponent] at hne
    rw [digits, ← String.length_toList, compress_arr, ← Array.foldl_toList]
    simp only [List.length_cons, List.length_append]
    have hmax : elems.toList.foldl (fun d e => max d e.digits) 0 ≤
        ([','].intercalate (elems.toList.map fun e => (compress e).toList)).length := by
      apply foldl_max_le _ _ _ _ (Nat.zero_le _)
      intro e he
      have ih := digits_le_compress_length e (hne e he)
      have hmem : (compress e).toList ∈ elems.toList.map (fun e => (compress e).toList) :=
        List.mem_map_of_mem he
      have hle := length_le_intercalate [','] hmem
      rw [String.length_toList] at hle
      omega
    omega
  | .obj fields, hne => by
    simp only [NoExponent] at hne
    rw [digits, ← String.length_toList, compress_obj, ← Array.foldl_toList]
    simp only [List.length_cons, List.length_append]
    have hmax : fields.toList.foldl (fun d f => max d f.2.digits) 0 ≤
        ([','].intercalate (fields.toList.map fun f =>
          (renderString f.1 "").toList ++ ':' :: (compress f.2).toList)).length := by
      apply foldl_max_le _ _ _ _ (Nat.zero_le _)
      intro f hf
      have ih := digits_le_compress_length f.2 (hne f hf)
      have hmem := List.mem_map_of_mem
        (f := fun f : String × Json =>
          (renderString f.1 "").toList ++ ':' :: (compress f.2).toList) hf
      have hle := length_le_intercalate [','] hmem
      simp only [List.length_append, List.length_cons, String.length_toList] at hle
      omega
    omega
termination_by j => j
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp ‹_›)
       simp only [arr.sizeOf_spec]; omega)
    | (have := sizeOf_field_lt (Array.mem_toList_iff.mp ‹_›)
       simp only [obj.sizeOf_spec]; omega)

/-- Every `ToJson` value of `α` has no scientific exponent and decodes back after `Json.normalize`. -/
class SafeJson (α : Type) [ToJson α] [FromJson α] : Prop where
  from_normalize : ∀ a : α, FromJson.fromJson? (ToJson.toJson a).normalize = .ok a
  no_exponent : ∀ a : α, NoExponent (ToJson.toJson a)

private theorem mem_dedupFields : ∀ {l : List (String × Json)} {x : String × Json},
    x ∈ dedupFields l → x ∈ l
  | [], _, h => by simp [dedupFields] at h
  | [_], _, h => by simpa [dedupFields] using h
  | a :: b :: bs, x, h => by
    rw [dedupFields_cons_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupFields h)
    · rcases List.mem_cons.mp h with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupFields hx)

private theorem nodup_dedupFields : ∀ {l : List (String × Json)},
    l.Pairwise (fun a b => a.1 ≤ b.1) → ((dedupFields l).map Prod.fst).Nodup
  | [], _ => by simp [dedupFields]
  | [_], _ => by simp [dedupFields]
  | a :: b :: bs, hpw => by
    rw [dedupFields_cons_cons]
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    split
    · exact nodup_dedupFields hpw_rest
    · rename_i hne
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_dedupFields hpw_rest⟩
      intro hmem
      obtain ⟨q, hq, hqa⟩ := List.mem_map.mp hmem
      have hq_in : q ∈ b :: bs := mem_dedupFields hq
      have hab : a.1 ≤ b.1 := (List.pairwise_cons.mp hpw).1 b (by simp)
      rcases List.mem_cons.mp hq_in with rfl | hq_bs
      · exact hne hqa.symm
      · have hbq : b.1 ≤ q.1 := (List.pairwise_cons.mp hpw_rest).1 q hq_bs
        exact hne (Std.le_antisymm hab (hqa ▸ hbq))

private theorem pairwise_sortFields (fields : List (String × Json)) :
    (sortFields fields).Pairwise (fun a b => a.1 ≤ b.1) := by
  have := List.pairwise_mergeSort (le := fun a b : String × Json => decide (a.1 ≤ b.1))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact Std.le_trans h1 h2)
    (fun a b => by rcases Std.le_total (a := a.1) (b := b.1) with h | h <;> simp [h]) fields
  exact this.imp (by simp)

theorem noExponent_mkObj {fields : List (String × Json)}
    (h : ∀ f ∈ fields, NoExponent f.2) : NoExponent (mkObj fields) := by
  simp only [mkObj, NoExponent]
  intro f hf
  have hf' : f ∈ sortFields fields := mem_dedupFields hf
  exact h f ((List.mergeSort_perm fields _).mem_iff.mp hf')

private theorem map_normalize_eq_self : ∀ {l : List (String × Json)},
    (∀ p ∈ l, p.2.normalize = p.2) → (l.map fun p => (p.1, p.2.normalize)) = l
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.map_cons, map_normalize_eq_self (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    exact congrArg (· :: rest) (Prod.ext rfl (h a (by simp)))

private theorem dedupFields_of_nodup : ∀ {l : List (String × Json)},
    (l.map Prod.fst).Nodup → dedupFields l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: bs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : a.1 ≠ b.1 := fun heq => hnd.1 (by simp [heq])
    rw [dedupFields_cons_cons, ite_eq_right hne, dedupFields_of_nodup hnd.2]

theorem normalize_mkObj_of_normalized {fields : List (String × Json)}
    (h : ∀ f ∈ fields, f.2.normalize = f.2) : (mkObj fields).normalize = mkObj fields := by
  have h1 : (mkObj fields).normalize =
      mkObj ((dedupFields (sortFields fields)).map fun p => (p.1, p.2.normalize)) := by
    simp [mkObj, normalize]
  rw [h1]
  have hmap : ((dedupFields (sortFields fields)).map fun p => (p.1, p.2.normalize)) =
      dedupFields (sortFields fields) :=
    map_normalize_eq_self fun p hp =>
      h p ((List.mergeSort_perm fields _).mem_iff.mp (mem_dedupFields hp))
  rw [hmap]
  have hpw := pairwise_sortFields fields
  have hnd := nodup_dedupFields hpw
  have hsub : ∀ l : List (String × Json), l.Pairwise (fun a b => a.1 ≤ b.1) →
      (dedupFields l).Pairwise (fun a b => a.1 ≤ b.1) := by
    intro l
    induction l with
    | nil => intro _; simp [dedupFields]
    | cons a rest ih =>
      cases rest with
      | nil => intro _; simp [dedupFields]
      | cons b bs =>
        intro hpw'
        rw [dedupFields_cons_cons]
        have hpw_rest := (List.pairwise_cons.mp hpw').2
        split
        · exact ih hpw_rest
        · exact List.pairwise_cons.mpr ⟨fun y hy =>
            (List.pairwise_cons.mp hpw').1 y (mem_dedupFields hy), ih hpw_rest⟩
  have hpw_d := hsub (sortFields fields) hpw
  have hsort_id : sortFields (dedupFields (sortFields fields)) = dedupFields (sortFields fields) := by
    unfold sortFields
    exact List.mergeSort_of_pairwise (hpw_d.imp fun h => by simpa using h)
  simp only [mkObj, hsort_id, dedupFields_of_nodup hnd]

/-- Build a `SafeJson` witness for any `ToJson`/`FromJson`/`LawfulJson` triple whose `toJson`
produces already-normalized JSON with zero-exponent numbers. -/
theorem SafeJson.ofNormalized {α : Type} [ToJson α] [FromJson α] [LawfulJson α]
    (hnorm : ∀ a : α, (ToJson.toJson a).normalize = ToJson.toJson a)
    (hnoexp : ∀ a : α, NoExponent (ToJson.toJson a)) : SafeJson α where
  from_normalize a := by rw [hnorm, LawfulJson.fromJson?_toJson]
  no_exponent := hnoexp

instance : SafeJson Unit :=
  SafeJson.ofNormalized (fun _ => by simp [toJson, normalize, mkObj, sortFields, dedupFields])
    (fun _ => by simp [toJson, NoExponent])

instance : SafeJson Bool :=
  SafeJson.ofNormalized (fun b => by cases b <;> simp [toJson, normalize])
    (fun b => by cases b <;> simp [toJson, NoExponent])

instance : SafeJson String :=
  SafeJson.ofNormalized (fun _ => by simp [toJson, normalize]) (fun _ => by simp [toJson, NoExponent])

instance : SafeJson Nat :=
  SafeJson.ofNormalized (fun _ => by simp [toJson, normalize])
    (fun _ => by simp [toJson, NoExponent, JsonNumber.fromNat, JsonNumber.fromInt])

instance : SafeJson Int :=
  SafeJson.ofNormalized (fun _ => by simp [toJson, normalize])
    (fun _ => by simp [toJson, NoExponent, JsonNumber.fromInt])

instance : SafeJson Int64 :=
  SafeJson.ofNormalized (fun _ => by simp [toJson, normalize])
    (fun _ => by simp [toJson, NoExponent, JsonNumber.fromInt])

instance {n : Nat} : SafeJson (Fin n) :=
  SafeJson.ofNormalized (fun _ => by simp [toJson, normalize])
    (fun _ => by simp [toJson, NoExponent, JsonNumber.fromNat, JsonNumber.fromInt])

instance {α : Type} [ToJson α] [FromJson α] [SafeJson α] [NonNullJson α] : SafeJson (Option α) where
  from_normalize
    | none => by simp [toJson, normalize, fromJson?]
    | some a => by
      have hne : (toJson a).normalize ≠ .null := by
        cases h : toJson a with
        | null => exact absurd h (NonNullJson.toJson_ne_null a)
        | bool _ | num _ | str _ | arr _ | obj _ => simp [normalize, mkObj]
      cases h : (toJson a).normalize with
      | null => exact absurd h hne
      | _ =>
        have hok := SafeJson.from_normalize a
        rw [h] at hok
        simp only [fromJson?, hok]
        rfl
  no_exponent
    | none => by simp [toJson, NoExponent]
    | some a => SafeJson.no_exponent a

private theorem mapM_fromJson_normalize {α : Type} [ToJson α] [FromJson α] [SafeJson α]
    (xs : List α) : (xs.map fun a => (toJson a).normalize).mapM fromJson? = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, SafeJson.from_normalize]
    change Except.bind (Except.ok x)
      (fun a => Except.bind ((xs.map fun a => (toJson a).normalize).mapM fromJson?)
        (fun as => .ok (a :: as))) = .ok (x :: xs)
    rw [ih]
    rfl

instance {α : Type} [ToJson α] [FromJson α] [SafeJson α] : SafeJson (List α) where
  from_normalize xs := by
    simp only [toJson, normalize, fromJson?]
    change Except.bind (Except.ok ((xs.map toJson).toArray.map normalize))
      (fun elems => elems.toList.mapM fromJson?) = .ok xs
    simp only [Except.bind, Array.toList_map, List.map_map]
    exact mapM_fromJson_normalize xs
  no_exponent xs := by
    simp only [toJson, NoExponent, List.mem_map]
    rintro _ ⟨a, _, rfl⟩
    exact SafeJson.no_exponent a

instance {α : Type} [ToJson α] [FromJson α] [SafeJson α] : SafeJson (Array α) where
  from_normalize xs := by
    simp only [toJson, normalize, fromJson?]
    rw [Array.mapM_eq_mapM_toList]
    simp only [Array.toList_map, List.map_map]
    have hm := mapM_fromJson_normalize xs.toList
    have hcomp : (normalize ∘ toJson : α → Json) = fun a => (toJson a).normalize := rfl
    rw [hcomp, hm]
    rfl
  no_exponent xs := by
    simp only [toJson, NoExponent, Array.toList_map, List.mem_map]
    rintro _ ⟨a, _, rfl⟩
    exact SafeJson.no_exponent a

instance {α β : Type} [ToJson α] [FromJson α] [SafeJson α]
    [ToJson β] [FromJson β] [SafeJson β] : SafeJson (α × β) where
  from_normalize p := by
    simp [toJson, normalize, fromJson?, Json.getArr?, SafeJson.from_normalize]
  no_exponent p := by
    simp [toJson, NoExponent]
    exact ⟨SafeJson.no_exponent p.1, SafeJson.no_exponent p.2⟩

instance {α : Type} {p : α → Prop} [DecidablePred p] [ToJson α] [FromJson α] [SafeJson α] :
    SafeJson { a : α // p a } where
  from_normalize a := by
    simp [toJson, fromJson?, SafeJson.from_normalize, a.property]
  no_exponent a := SafeJson.no_exponent a.val

end Lanes.Json
