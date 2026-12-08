/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Multipart
public import Lanes.Services.S3.MultipartModel

/-!
The server's multipart flow beside the model of the store (`Flow.failed_makes_nothing`).
-/

@[expose] public section

namespace Lanes.S3.Multipart.Flow

variable {K V T : Type}

private def isComplete : Multipart.Request K V T → Bool
  | .complete .. => true
  | _ => false

private def isRejected : Rpc.Reply (Multipart.Answer V T) → Bool
  | .answer .rejected => true
  | _ => false

abbrev RStep (K V T : Type) := Rpc.Step (Multipart.Request K V T) (Multipart.Answer V T) Empty

private def completeId? : RStep K V T → Option Nat
  | .call c => if isComplete c.request then some c.id else none
  | _ => none

private def rejectedId? : RStep K V T → Option Nat
  | .reply id r => if isRejected r then some id else none
  | _ => none

private theorem completeIds_length (steps : List (RStep K V T)) :
    (steps.filterMap completeId?).length = Multipart.completesCalled steps := by
  induction steps with
  | nil => rfl
  | cons st rest ih =>
    simp only [Multipart.completesCalled, List.filterMap_cons, List.countP_cons] at ih ⊢
    cases st with
    | call c =>
      rcases c with ⟨cid, dl, req⟩
      cases req <;> simp [completeId?, isComplete, ih]
    | reply _ _ => simp [completeId?, ih]
    | event e => exact e.elim

private theorem rejectedIds_length (steps : List (RStep K V T)) :
    (steps.filterMap rejectedId?).length = Multipart.rejections steps := by
  induction steps with
  | nil => rfl
  | cons st rest ih =>
    simp only [Multipart.rejections, List.filterMap_cons, List.countP_cons] at ih ⊢
    cases st with
    | reply cid reply =>
      cases reply with
      | unknown => simp [rejectedId?, isRejected, ih]
      | answer a => cases a <;> simp [rejectedId?, isRejected, ih]
    | call _ => simp [rejectedId?, ih]
    | event e => exact e.elim

private theorem completeIds_count_le (steps : List (RStep K V T)) (id : Nat) :
    (steps.filterMap completeId?).count id ≤ Rpc.called id steps := by
  induction steps with
  | nil => simp [Rpc.called, Model.Rpc.called]
  | cons st rest ih =>
    simp only [Rpc.called, Model.Rpc.called, List.filterMap_cons, List.countP_cons] at ih ⊢
    cases st with
    | call c =>
      rcases c with ⟨cid, dl, req⟩
      cases req with
      | complete _ _ _ =>
        simp only [completeId?, isComplete, ↓reduceIte, List.count_cons]
        by_cases hcid : cid = id
        · subst hcid; simp only [beq_self_eq_true, ↓reduceIte]; omega
        · have hne : (cid == id) = false := beq_false_of_ne hcid
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
      | _ =>
        simp only [completeId?, isComplete, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
    | reply _ _ => simpa [completeId?] using ih
    | event e => exact e.elim

private theorem nodup_of_count_le_one :
    ∀ {l : List Nat}, (∀ a ∈ l, l.count a ≤ 1) → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, nodup_of_count_le_one fun a ha => ?_⟩
    · have h1 := h x List.mem_cons_self
      have hpos : 0 < xs.count x := List.count_pos_iff.mpr hx
      simp only [List.count_cons_self] at h1
      omega
    · have h1 := h a (List.mem_cons_of_mem _ ha)
      simp only [List.count_cons] at h1
      split at h1 <;> omega

private theorem length_le_of_nodup_subset :
    ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hnd
    have hx : x ∈ l₂ := hsub x List.mem_cons_self
    have hsub' : ∀ a ∈ xs, a ∈ l₂.erase x := fun a ha =>
      (List.mem_erase_of_ne (a := a) (b := x) (fun heq => hx_not (heq ▸ ha))).mpr
        (hsub a (List.mem_cons_of_mem _ ha))
    have ih := length_le_of_nodup_subset hxs hsub'
    have hlen := List.length_erase_of_mem hx
    have hpos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- A flow that ends `failed` made no object: whatever the store lost, refused or delayed, every
object read in a run of the store where the flow's calls are the only ones, each Complete call
carries its own id, and a Complete refused for good by the flow (`Rejects`) is answered `rejected`
by the store, was there before the run. -/
theorem failed_makes_nothing [DecidableEq K] [DecidableEq V] [DecidableEq T] (tag : V → T)
    (present : List (K × List V)) (request : Step → Multipart.Request K V T)
    (hrequest : ∀ step key upload listing, request step = .complete key upload listing →
      ∃ id m, step = .complete id m)
    {f : Flow} {answers : List (Option Answer)} {why : String}
    (hfailed : (answers.foldl answer f).phase = .failed why)
    {steps : List (RStep K V T)} {d : Rpc.State (Multipart.State K V T)}
    (hcalls : ∀ call : Rpc.Call (Multipart.Request K V T), Lanes.Model.Rpc.Step.call call ∈ steps →
      (∃ key, call.request = .get key) ∨ ∃ before later step, answers = before ++ later
        ∧ (before.foldl answer f).next = some step ∧ call.request = request step)
    (hreplies : ∀ call : Rpc.Call (Multipart.Request K V T), Lanes.Model.Rpc.Step.call call ∈ steps →
      ∀ key upload listing, call.request = .complete key upload listing →
        Rpc.called call.id steps ≤ 1
          ∧ ∀ before a rest id m, answers = before ++ a :: rest →
            (before.foldl answer f).next = some (.complete id m) →
            Rejects a → Lanes.Model.Rpc.Step.reply call.id (.answer .rejected) ∈ steps)
    (h : (Multipart.server tag present).run steps = some d) :
    ∀ key vs, (key, vs) ∈ d.server.read → (key, vs) ∈ present := by
  refine Multipart.read_rejected tag present ?_ h
  rw [← completeIds_length steps, ← rejectedIds_length steps]
  have hmem_complete : ∀ cid ∈ steps.filterMap completeId?,
      ∃ call key upload listing, Lanes.Model.Rpc.Step.call call ∈ steps
        ∧ call.request = .complete key upload listing ∧ call.id = cid := by
    intro cid hcid
    obtain ⟨st, hst, hmap⟩ := List.mem_filterMap.mp hcid
    cases st with
    | call call =>
      simp only [completeId?] at hmap
      cases hreq : call.request with
      | complete key upload listing =>
        simp only [hreq, isComplete, ↓reduceIte, Option.some.injEq] at hmap
        exact ⟨call, key, upload, listing, hst, hreq, hmap⟩
      | _ => simp [hreq, isComplete] at hmap
    | reply _ _ => simp [completeId?] at hmap
    | event e => exact e.elim
  refine length_le_of_nodup_subset ?_ ?_
  · refine nodup_of_count_le_one fun cid hcid => ?_
    obtain ⟨call, key, upload, listing, hst, hreq, rfl⟩ := hmem_complete cid hcid
    exact Nat.le_trans (completeIds_count_le steps call.id)
      (hreplies call hst key upload listing hreq).1
  · intro cid hcid
    obtain ⟨call, key, upload, listing, hst, hreq, rfl⟩ := hmem_complete cid hcid
    rcases hcalls call hst with ⟨_, hg⟩ | ⟨before, later, step, hans, hnext, hstep⟩
    · rw [hg] at hreq; cases hreq
    · obtain ⟨id, m, rfl⟩ := hrequest step key upload listing (hstep.symm.trans hreq)
      obtain ⟨-, a, rest, rfl, hrej⟩ := failed_unsent (hans ▸ hfailed) hnext
      have hx := (hreplies call hst key upload listing hreq).2 before a rest id m hans hnext hrej
      exact List.mem_filterMap.mpr ⟨_, hx, by simp [rejectedId?, isRejected]⟩

end Lanes.S3.Multipart.Flow
