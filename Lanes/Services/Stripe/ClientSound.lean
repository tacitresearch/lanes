/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Stripe.Client
public import Lanes.Web.Http.MediaTypeSound

/-!
What the Stripe client's pure part keeps: the request is a form that reads back as exactly the
fields given, under the key given; two jobs never share an idempotency key, and none is sent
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

/-- Two runs never share an idempotency key, of one job or of two, of one application or of
two. -/
theorem jobKey_injective {a b : Name} {i j : Db.Jobs.Run} (h : jobKey a i = jobKey b j) :
    a = b ∧ i = j := by
  have := congrArg keyPayload.decode h
  simpa [jobKey, keyPayload.decode_encode] using this

/-- An attempt sent is sent before Stripe forgets a key first sent when its work was made. -/
theorem sendable_live {key_ms : Fin keyLifetime_ms} {made_ms now_ms : Nat}
    (h : sendable key_ms made_ms now_ms = true) : now_ms < made_ms + keyLifetime_ms := by
  have := key_ms.isLt
  simp only [sendable, decide_eq_true_eq] at h
  omega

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
