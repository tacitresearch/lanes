/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.ParserSound
public import Lanes.Lib.Encoding.Json.Text

/-! A plain value's text is at least as long as it is deep and as its numbers have digits, so
the text's length is a limit under which the parser reads it back (`Json.parse_compress_plain`),
and a plain value's `Json.text` reads back as it (`Json.ofText?_text`). -/

@[expose] public section

namespace Lanes.Json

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

/-- A plain value's text gives it back, with the text's own length for both limits. -/
theorem parse_compress_plain {j : Json} (h : j.Plain) :
    parse (compress j) (compress j).length (compress j).length = .ok j := by
  rw [parse_compress j (depth_le_compress_length j) (digits_le_compress_length j h.2), h.1]

/-- A lawful, plain value's text reads back as it: the round trip of every `lanes_data` type of
plain fields, proved once. -/
theorem ofText?_text {α : Type} [ToJson α] [FromJson α] [LawfulJson α] [PlainJson α] (a : α) :
    ofText? (text a) = some a := by
  simp [ofText?, text, parse_compress_plain (toJson_plain a), Except.toOption, fromJson?_toJson]

end Lanes.Json
