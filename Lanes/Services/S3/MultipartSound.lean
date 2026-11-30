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

variable {K V T : Type} [DecidableEq K] [DecidableEq V] [DecidableEq T]

/-- A flow that ends `failed` made no object: whatever the store lost, refused or delayed, every
object read in a run where the flow's calls are the only ones was there before it. -/
theorem failed_makes_nothing {σ : Signature}
    (port : Rpc.Port σ (Multipart.Request K V T) (Multipart.Answer V T) Empty) (tag : V → T)
    (present : List (K × List V)) (request : Step → Multipart.Request K V T)
    (hrequest : ∀ step key upload listing, request step = .complete key upload listing →
      ∃ id m, step = .complete id m)
    {f : Flow} {answers : List (Option Answer)} {why : String}
    (hfailed : (answers.foldl answer f).phase = .failed why)
    {events : List (Event σ)} {d : Rpc.State (Multipart.State K V T)}
    (hcalls : ∀ out, Event.output out ∈ events → ∀ call, port.called out = some call →
      (∃ key, call.request = .get key) ∨ ∃ before later step, answers = before ++ later
        ∧ (before.foldl answer f).next = some step ∧ call.request = request step)
    (h : (Rpc.outside port (Multipart.server tag present)).after events = some d) :
    ∀ key vs, (key, vs) ∈ d.server.read → (key, vs) ∈ present := by
  refine Multipart.read_unsent port tag present (fun out hout call hcall key upload listing hc => ?_) h
  rcases hcalls out hout call hcall with ⟨_, hg⟩ | ⟨before, later, step, rfl, hnext, hr⟩
  · rw [hg] at hc; cases hc
  · obtain ⟨id, m, rfl⟩ := hrequest step key upload listing (hr ▸ hc)
    exact failed_unsent hfailed id m hnext

end Lanes.S3.Multipart.Flow
