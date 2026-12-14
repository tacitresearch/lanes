/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
How many bytes UTF-8 makes of a string: at most four for each character (`utf8ByteSize_ofList_le`),
the bound code that builds text under a byte limit, such as an S3 key (`S3.Key.numbered`), needs.
-/

public section

namespace Lanes

theorem utf8ByteSize_ofList_le (cs : List Char) : (String.ofList cs).utf8ByteSize ≤ 4 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [show c :: cs = [c] ++ cs from rfl, String.ofList_append, String.utf8ByteSize_append,
      ← String.singleton_eq_ofList, String.utf8ByteSize_singleton]
    have := Char.utf8Size_le_four c
    simp only [List.length_cons, List.nil_append, List.cons_append] at ih ⊢
    omega

end Lanes
