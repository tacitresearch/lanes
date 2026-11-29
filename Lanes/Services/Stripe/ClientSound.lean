/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Stripe.Client
public import Lanes.Web.Http.MediaTypeSound

/-!
What the Stripe client's pure part keeps: the request is a form that reads back as exactly the
fields given, under the key given; a `4xx` other than a `402` is refused or rejected, and nothing else is
rejected; two jobs never share an idempotency key, and none is sent
after Stripe may have forgotten it; a webhook is taken
only with the HMAC of its time and body, within the tolerance; and an event read is one the
payment model reports.
-/

@[expose] public section

namespace Lanes.Stripe

open Lanes.Http Lanes.Payments

def formType : MediaType := { type := "application", subtype := "x-www-form-urlencoded" }

theorem parse_formType : MediaType.parse "application/x-www-form-urlencoded" = some formType := by
  have h := MediaType.parse_format (m := formType) (by decide)
  rwa [show formType.format = "application/x-www-form-urlencoded" by decide,
    show formType.lower = formType by decide] at h

/-- The form Stripe is sent reads back as exactly the fields of the payment. -/
theorem call_form (a : Account) (key : String) (c : Create) :
    (call a key c).request.form = c.fields := by
  have htype : (call a key c).request.header? "content-type"
      = some "application/x-www-form-urlencoded" := by simp [call, Request.header?, keyHeader]
  exact Request.form_encodeForm rfl (by simp [Request.boundary?, htype, parse_formType, formType])

/-- The request carries the idempotency key it was given. -/
theorem call_key (a : Account) (key : String) (c : Create) :
    (call a key c).request.header? keyHeader = some key := by
  simp [call, Request.header?, keyHeader]

/-- Two jobs never share an idempotency key, of one application or of two. -/
theorem jobKey_injective {a b : Name} {i j : Int64} (h : jobKey a i = jobKey b j) :
    a = b ∧ i = j := by
  have := congrArg keyPayload.decode h
  simpa [jobKey, keyPayload.decode_encode] using this

/-- An attempt sent is sent before Stripe forgets a key first sent when its work was made. -/
theorem sendable_live {key_ms : Fin keyLifetime_ms} {made_ms now_ms : Nat}
    (h : sendable key_ms made_ms now_ms = true) : now_ms < made_ms + keyLifetime_ms := by
  have := key_ms.isLt
  simp only [sendable, decide_eq_true_eq] at h
  omega

theorem intent?_made {j : Json} {a : Answer} (h : intent? j = some a) : ∃ id status, a = .made id status := by
  simp only [intent?] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    exact ⟨_, _, rfl⟩
  · simp at h

theorem refusal_rejected {s status : Nat} {c code : String} (h : refusal s c = .rejected status code) :
    status = s ∧ 400 ≤ s ∧ s < 500 ∧ s ≠ 402 := by
  simp only [refusal] at h
  split at h
  · next hs => exact ⟨by cases h; rfl, hs⟩
  · cases h

/-- A `4xx` other than a `402` is never read as uncertain: it is a repeat refused, or rejected
under its status. -/
theorem interpret_4xx {r : Response} (hlow : 400 ≤ r.status) (hhigh : r.status < 500)
    (h402 : r.status ≠ 402) : interpret r = .refused ∨ ∃ code, interpret r = .rejected r.status code := by
  have hrefusal : ∀ code, refusal r.status code = .rejected r.status code := fun code => by
    simp [refusal, hlow, hhigh, h402]
  simp only [interpret, show r.status ≠ 200 by omega, ↓reduceIte]
  split
  · simp only [failure, h402, ↓reduceIte, Option.getD_none, hrefusal]
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, hrefusal _⟩

theorem getD_rejected {o : Option Answer} {d : Answer} {status : Nat} {code : String}
    (ho : ∀ a, o = some a → ∃ id status, a = .made id status) (h : o.getD d = .rejected status code) :
    d = .rejected status code := by
  cases o with
  | none => exact h
  | some a => obtain ⟨_, _, rfl⟩ := ho a rfl; cases h

/-- An answer is read as rejected only when it is a `4xx` other than a `402`, and under its
own status: a `5xx`, a `200` that is not read and a `402` without its payment are not. -/
theorem interpret_rejected {r : Response} {status : Nat} {code : String}
    (h : interpret r = .rejected status code) :
    status = r.status ∧ 400 ≤ r.status ∧ r.status < 500 ∧ r.status ≠ 402 := by
  simp only [interpret] at h
  split at h
  · cases getD_rejected (fun _ => intent?_made) h
  · split at h
    · simp only [failure] at h
      split at h
      · cases h
      · refine refusal_rejected (getD_rejected (fun a ha => ?_) h)
        split at ha
        · obtain ⟨_, -, hj⟩ := Option.bind_eq_some_iff.mp ha
          exact intent?_made hj
        · cases ha
    · exact refusal_rejected h

/-- A webhook is taken only when its header carries the HMAC, under the endpoint's secret, of
its body and a time no more than the tolerance ago. -/
theorem verified_signed {secret : Secret} {tolerance_s now_s : Nat} {header : String}
    {body : ByteArray} (h : verified secret tolerance_s now_s header body = true) :
    ∃ t signatures, signatures? header = some (t, signatures) ∧ now_s ≤ t + tolerance_s ∧
      signature secret t body ∈ signatures := by
  unfold verified at h
  split at h
  · next t signatures hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bytes.same_iff] at h
    obtain ⟨hnow, s, hmem, hsame⟩ := h
    exact ⟨t, signatures, hs, hnow, String.toByteArray_inj.mp hsame ▸ hmem⟩
  · simp at h

/-- An event read from a webhook is one the payment model reports. -/
theorem event?_reported {body : ByteArray} {e : Event} (h : event? body = some e) :
    Payments.lifecycle.reported e.status = true := by
  simp only [event?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨type, e'⟩, -, h⟩ := h
  split at h
  · next hevent =>
    obtain rfl := Option.some.inj h
    simp [Payments.lifecycle, hevent]
  · simp at h

end Lanes.Stripe
