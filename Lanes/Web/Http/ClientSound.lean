/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Client

/-! Soundness of `Http.Client.joinChunks`, `Http.Client.canDefer`, and `Http.Client.isSafeToRetry`. -/

@[expose] public section

namespace Lanes.Http.Client

private theorem emptyWithCapacity_append (cap : Nat) (b : ByteArray) :
    ByteArray.emptyWithCapacity cap ++ b = b := by
  have h : ByteArray.emptyWithCapacity cap = ByteArray.empty := by
    apply ByteArray.ext
    rfl
  rw [h, ByteArray.empty_append]

theorem joinChunks_eq (base : ByteArray) (revChunks : List ByteArray) (total : Nat) :
    joinChunks base revChunks total = revChunks.reverse.foldl (fun acc c => acc ++ c) base := by
  unfold joinChunks
  cases revChunks with
  | nil => simp
  | cons c cs =>
    simp [emptyWithCapacity_append]

theorem canDefer_false_of_ended (seen : Response.Seen) (total limit : Nat) :
    canDefer seen true total limit = false := by
  simp [canDefer]

theorem canDefer_false_of_over_limit (seen : Response.Seen) (ended : Bool) (total limit : Nat)
    (h : limit < total) :
    canDefer seen ended total limit = false := by
  simp [canDefer, h]

theorem canDefer_true_iff (seen : Response.Seen) (ended : Bool) (total limit : Nat) :
    canDefer seen ended total limit = true →
      ended = false ∧ total ≤ limit ∧
        ((∃ stop, seen = .length stop ∧ total < stop) ∨ seen = .toEnd) := by
  intro h
  unfold canDefer at h
  cases ended with
  | true => simp at h
  | false =>
    by_cases hlt : limit < total
    · simp [hlt] at h
    · have hle : total ≤ limit := Nat.le_of_not_lt hlt
      simp only [Bool.false_or, decide_eq_true_iff, hlt, ↓reduceIte] at h
      cases seen with
      | length stop => exact ⟨rfl, hle, .inl ⟨stop, rfl, by simpa using h⟩⟩
      | toEnd => exact ⟨rfl, hle, .inr rfl⟩
      | head _ _ => simp at h
      | chunks _ => simp at h
      | trailer _ _ => simp at h

theorem canDefer_resume_more (body : Bool) (limit : Nat) (bytes : ByteArray) (ended : Bool)
    (seen : Response.Seen) (h : canDefer seen ended bytes.size limit = true) :
    Response.resume body limit bytes ended seen = (.more, seen) := by
  rcases canDefer_true_iff seen ended bytes.size limit h with ⟨rfl, hle, hseen⟩
  have hnotlt : ¬ limit < bytes.size := Nat.not_lt.mpr hle
  rcases hseen with ⟨stop, rfl, hlt⟩ | rfl
  · simp [Response.resume, Response.look, hnotlt, hlt]
  · simp [Response.resume, Response.look, hnotlt]

theorem isSafeToRetry_mutating_false (call : Call) (hnotHead : call.headOnly = false)
    (hmut : call.request.method ∈ [Method.post, .put, .patch, .delete]) :
    isSafeToRetry call = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmut
  rcases hmut with hm | hm | hm | hm <;> simp [isSafeToRetry, hnotHead, hm]

end Lanes.Http.Client
