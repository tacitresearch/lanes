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

private def completeId? {In Out : Type}
    (port : Rpc.Port In Out (Multipart.Request K V T) (Multipart.Answer V T) Empty) :
    Out ⊕ In → Option Nat
  | .inl out => (port.called out).bind fun c =>
    if isComplete c.request then some c.id else none
  | .inr _ => none

private def rejectedId? {In Out : Type}
    (port : Rpc.Port In Out (Multipart.Request K V T) (Multipart.Answer V T) Empty) :
    Out ⊕ In → Option Nat
  | .inr x => (port.replied x).bind fun r =>
    if isRejected r.2 then some r.1 else none
  | .inl _ => none

private theorem option_cases {α : Type} (x : Option α) : x = none ∨ ∃ a, x = some a := by
  cases x with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a, rfl⟩

private theorem completeIds_length {In Out : Type}
    (port : Rpc.Port In Out (Multipart.Request K V T) (Multipart.Answer V T) Empty)
    (tr : List (Out ⊕ In)) :
    (tr.filterMap (completeId? port)).length = Multipart.completesCalled port tr := by
  induction tr with
  | nil => rfl
  | cons item rest ih =>
    simp only [Multipart.completesCalled, List.filterMap_cons, List.countP_cons] at ih ⊢
    cases item with
    | inl o =>
      rcases option_cases (port.called o) with h | ⟨⟨cid, dl, req⟩, h⟩
      · simp [completeId?, h, ih]
      · cases req <;> simp [completeId?, isComplete, h, ih]
    | inr _ => simp [completeId?, ih]

private theorem rejectedIds_length {In Out : Type}
    (port : Rpc.Port In Out (Multipart.Request K V T) (Multipart.Answer V T) Empty)
    (tr : List (Out ⊕ In)) :
    (tr.filterMap (rejectedId? port)).length = Multipart.rejections port tr := by
  induction tr with
  | nil => rfl
  | cons item rest ih =>
    simp only [Multipart.rejections, List.filterMap_cons, List.countP_cons] at ih ⊢
    cases item with
    | inr y =>
      rcases option_cases (port.replied y) with h | ⟨⟨cid, reply⟩, h⟩
      · simp [rejectedId?, h, ih]
      · cases reply with
        | unknown => simp [rejectedId?, isRejected, h, ih]
        | answer a => cases a <;> simp [rejectedId?, isRejected, h, ih]
    | inl _ => simp [rejectedId?, ih]

private theorem completeIds_count_le {In Out : Type}
    (port : Rpc.Port In Out (Multipart.Request K V T) (Multipart.Answer V T) Empty)
    (tr : List (Out ⊕ In)) (id : Nat) :
    (tr.filterMap (completeId? port)).count id ≤ Rpc.called port id tr := by
  induction tr with
  | nil => simp [Rpc.called, Model.Rpc.called, Model.Rpc.Port.trace]
  | cons item rest ih =>
    simp only [Rpc.called, Model.Rpc.called, Model.Rpc.Port.trace, List.filterMap_cons] at ih ⊢
    cases item with
    | inl o =>
      rcases option_cases (port.called o) with h | ⟨⟨cid, dl, req⟩, h⟩
      · simpa [completeId?, h] using ih
      · cases req with
        | complete _ _ _ =>
          simp only [completeId?, h, Option.bind_some, isComplete, ↓reduceIte, List.count_cons,
            Option.map_some, List.countP_cons]
          by_cases hcid : cid = id
          · subst hcid; simp only [beq_self_eq_true, ↓reduceIte]; omega
          · have hne : (cid == id) = false := beq_false_of_ne hcid
            simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
        | _ =>
          simp only [completeId?, h, Option.bind_some, isComplete, Bool.false_eq_true, ↓reduceIte,
            Option.map_some, List.countP_cons]
          split <;> omega
    | inr y =>
      simp only [completeId?]
      cases port.inEvent y <;> simpa using ih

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
object read in a run where the flow's calls are the only ones, each Complete call carries its own
id, and a Complete refused for good by the flow (`Rejects`) is answered `rejected` by the store,
was there before the run. -/
theorem failed_makes_nothing [DecidableEq K] [DecidableEq V] [DecidableEq T] {In Out : Type}
    (port : Rpc.Port In Out (Multipart.Request K V T) (Multipart.Answer V T) Empty) (tag : V → T)
    (present : List (K × List V)) (request : Step → Multipart.Request K V T)
    (hrequest : ∀ step key upload listing, request step = .complete key upload listing →
      ∃ id m, step = .complete id m)
    {f : Flow} {answers : List (Option Answer)} {why : String}
    (hfailed : (answers.foldl answer f).phase = .failed why)
    {tr : List (Out ⊕ In)} {d : Rpc.State (Multipart.State K V T)}
    (hcalls : ∀ out, Sum.inl out ∈ tr → ∀ call, port.called out = some call →
      (∃ key, call.request = .get key) ∨ ∃ before later step, answers = before ++ later
        ∧ (before.foldl answer f).next = some step ∧ call.request = request step)
    (hreplies : ∀ out, Sum.inl out ∈ tr → ∀ call, port.called out = some call →
      ∀ key upload listing, call.request = .complete key upload listing →
        Rpc.called port call.id tr ≤ 1
          ∧ ∀ before a rest id m, answers = before ++ a :: rest →
            (before.foldl answer f).next = some (.complete id m) →
            Rejects a →
            ∃ x, Sum.inr x ∈ tr ∧ port.replied x = some (call.id, .answer .rejected))
    (h : (Rpc.outside port (Multipart.server tag present)).after tr = some d) :
    ∀ key vs, (key, vs) ∈ d.server.read → (key, vs) ∈ present := by
  refine Multipart.read_rejected port tag present ?_ h
  rw [← completeIds_length port tr, ← rejectedIds_length port tr]
  have hmem_complete : ∀ cid ∈ tr.filterMap (completeId? port),
      ∃ out call key upload listing, Sum.inl out ∈ tr ∧ port.called out = some call
        ∧ call.request = .complete key upload listing ∧ call.id = cid := by
    intro cid hcid
    obtain ⟨item, hitem, hmap⟩ := List.mem_filterMap.mp hcid
    cases item with
    | inl out =>
      simp only [completeId?] at hmap
      cases hcall : port.called out with
      | none => simp [hcall] at hmap
      | some call =>
        simp only [hcall, Option.bind_some] at hmap
        cases hreq : call.request with
        | complete key upload listing =>
          simp only [hreq, isComplete, ↓reduceIte, Option.some.injEq] at hmap
          exact ⟨out, call, key, upload, listing, hitem, hcall, hreq, hmap⟩
        | _ => simp [hreq, isComplete] at hmap
    | inr _ => simp [completeId?] at hmap
  refine length_le_of_nodup_subset ?_ ?_
  · refine nodup_of_count_le_one fun cid hcid => ?_
    obtain ⟨out, call, key, upload, listing, hitem, hcall, hreq, rfl⟩ := hmem_complete cid hcid
    exact Nat.le_trans (completeIds_count_le port tr call.id)
      (hreplies out hitem call hcall key upload listing hreq).1
  · intro cid hcid
    obtain ⟨out, call, key, upload, listing, hitem, hcall, hreq, rfl⟩ := hmem_complete cid hcid
    rcases hcalls out hitem call hcall with ⟨_, hg⟩ | ⟨before, later, step, hans, hnext, hstep⟩
    · rw [hg] at hreq; cases hreq
    · obtain ⟨id, m, rfl⟩ := hrequest step key upload listing (hstep.symm.trans hreq)
      obtain ⟨-, a, rest, rfl, hrej⟩ := failed_unsent (hans ▸ hfailed) hnext
      obtain ⟨x, hx, hrep⟩ := (hreplies out hitem call hcall key upload listing hreq).2
        before a rest id m hans hnext hrej
      exact List.mem_filterMap.mpr ⟨.inr x, hx, by simp [rejectedId?, isRejected, hrep]⟩

end Lanes.S3.Multipart.Flow
