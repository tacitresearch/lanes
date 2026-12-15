/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Mail
public import Lanes.Db.JobsSound

/-!
Soundness theorems for `Lanes.Mail`:
- header-injection freedom (`Address.no_crlf`, `Subject.no_crlf`, `Address.headerSafe`,
  `Subject.headerSafe`),
- length bounds (`Address.length_le`, `Subject.length_le`),
- lossless JSON round-trip and `Jobs.Payload.Lawful` for `Mail.Message`,
- HTTP status verdict classification (`Transport.httpVerdict_*`), and
- idempotency-key header presence for `Transport.httpJson?`.
-/

@[expose] public section

namespace Lanes.Mail

open Lanes Lanes.Db Lanes.Http

theorem headerSafeChar_ne_cr {c : Char} (h : headerSafeChar c = true) : c ≠ '\r' := by
  intro rfl; simp [headerSafeChar] at h

theorem headerSafeChar_ne_lf {c : Char} (h : headerSafeChar c = true) : c ≠ '\n' := by
  intro rfl; simp [headerSafeChar] at h

theorem headerSafeChar_ne_nul {c : Char} (h : headerSafeChar c = true) : c ≠ '\x00' := by
  intro rfl; simp [headerSafeChar] at h

theorem Address.headerSafeChar_of_safeChar {c : Char} (h : Address.safeChar c = true) :
    headerSafeChar c = true := by
  simp only [Address.safeChar, headerSafeChar, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h ⊢
  omega

/-- Every character of a valid `Address` is header-safe (no CR, LF, NUL, or control chars). -/
theorem Address.headerSafe (a : Address) : ∀ c ∈ a.val.toList, headerSafeChar c = true := by
  have h := a.ok
  simp only [Address.valid, Bool.and_eq_true] at h
  have hall : ∀ c ∈ a.val.toList, Address.safeChar c = true := List.all_eq_true.mp h.1.2
  intro c hc
  exact Address.headerSafeChar_of_safeChar (hall c hc)

/-- A valid `Address` never contains CR (`\r`), LF (`\n`), or NUL (`\0`). -/
theorem Address.no_crlf (a : Address) :
    '\r' ∉ a.val.toList ∧ '\n' ∉ a.val.toList ∧ '\x00' ∉ a.val.toList := by
  refine ⟨fun h => headerSafeChar_ne_cr (a.headerSafe _ h) rfl,
          fun h => headerSafeChar_ne_lf (a.headerSafe _ h) rfl,
          fun h => headerSafeChar_ne_nul (a.headerSafe _ h) rfl⟩

/-- A valid `Address` has bounded length (`≤ Address.maxLen`). -/
theorem Address.length_le (a : Address) : a.val.length ≤ Address.maxLen := by
  have h := a.ok
  simp only [Address.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- Every character of a valid `Subject` is header-safe (no CR, LF, NUL, or control chars). -/
theorem Subject.headerSafe (s : Subject) : ∀ c ∈ s.val.toList, headerSafeChar c = true := by
  have h := s.ok
  simp only [Subject.valid, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2

/-- A valid `Subject` never contains CR (`\r`), LF (`\n`), or NUL (`\0`). -/
theorem Subject.no_crlf (s : Subject) :
    '\r' ∉ s.val.toList ∧ '\n' ∉ s.val.toList ∧ '\x00' ∉ s.val.toList := by
  refine ⟨fun h => headerSafeChar_ne_cr (s.headerSafe _ h) rfl,
          fun h => headerSafeChar_ne_lf (s.headerSafe _ h) rfl,
          fun h => headerSafeChar_ne_nul (s.headerSafe _ h) rfl⟩

/-- A valid `Subject` has bounded length (`≤ Subject.maxLen`). -/
theorem Subject.length_le (s : Subject) : s.val.length ≤ Subject.maxLen := by
  have h := s.ok
  simp only [Subject.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- `Mail.Message` JSON serialization is lossless. -/
theorem Message.fromJson?_toJson (m : Message) : fromJson? (toJson m) = .ok m :=
  LawfulJson.fromJson?_toJson m

/-- `Mail.Message` JSON serialization produces plain JSON, so `Jobs.Queue.json` is lawful. -/
theorem Message.toJson_plain (m : Message) : (toJson m).Plain :=
  PlainJson.toJson_plain m

/-- `Jobs.Payload.json` for `Mail.Message` is lawful (decode-encode round-trip). -/
theorem Message.payload_lawful : Jobs.Payload.Lawful (Jobs.Payload.json (W := Message)) :=
  inferInstance

theorem Transport.httpVerdict_2xx {resp : Http.Response}
    (hlo : 200 ≤ resp.status) (hhi : resp.status < 300) :
    Transport.httpVerdict (.ok resp) = .ok := by
  simp [Transport.httpVerdict, hlo, hhi]

theorem Transport.httpVerdict_429 {resp : Http.Response} (h : resp.status = 429) :
    Transport.httpVerdict (.ok resp) = .retry s!"HTTP {resp.status}" := by
  simp [Transport.httpVerdict, h]

theorem Transport.httpVerdict_5xx {resp : Http.Response} (h : 500 ≤ resp.status) :
    Transport.httpVerdict (.ok resp) = .retry s!"HTTP {resp.status}" := by
  have hnot : ¬ (200 ≤ resp.status ∧ resp.status < 300) := by omega
  simp [Transport.httpVerdict, hnot, h]

theorem Transport.httpVerdict_4xx_permanent {resp : Http.Response}
    (hlo : 400 ≤ resp.status) (hhi : resp.status < 500)
    (h408 : resp.status ≠ 408) (h429 : resp.status ≠ 429) :
    Transport.httpVerdict (.ok resp) = .fatal s!"HTTP {resp.status}" := by
  have hnot1 : ¬ (200 ≤ resp.status ∧ resp.status < 300) := by omega
  have hnot2 : ¬ (500 ≤ resp.status) := by omega
  simp [Transport.httpVerdict, hnot1, hnot2, h408, h429]

theorem Transport.httpVerdict_failure (f : Http.Client.Failure) :
    Transport.httpVerdict (.error f) = .retry (toString f) := rfl

/-- Every call constructed by `Transport.httpJson?` carries `(cfg.idempotencyHeader, key)` in
its request headers. -/
theorem Transport.httpJson?_carries_key {cfg : HttpJsonConfig} {t : Transport}
    (h : Transport.httpJson? cfg = some t) (key : String) (msg : Message) :
    (cfg.idempotencyHeader, key) ∈ (t.call key msg).request.headers := by
  simp only [Transport.httpJson?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨template, _, rfl⟩ := h
  simp

end Lanes.Mail
