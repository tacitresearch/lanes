/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Cors

/-! # Soundness theorems for `Lanes.Http.Cors` -/

@[expose] public section

namespace Lanes.Http.Cors

/-- Wildcard `Access-Control-Allow-Origin: *` and `Access-Control-Allow-Credentials: true` can
never be emitted together for any `Cors.Config` and any `Request`. -/
theorem never_wildcard_with_credentials (cfg : Config) (request : Request)
    {acao : String} {creds vary : Bool}
    (h : cfg.allowOrigin? request = some (acao, creds, vary)) :
    ¬ (acao = "*" ∧ creds = true) := by
  unfold Config.allowOrigin? at h
  cases ho : request.header? "origin" with
  | none => simp [ho] at h
  | some orig =>
    simp only [ho] at h
    split at h
    · cases h
    · cases horg : cfg.origins with
      | any =>
        simp only [horg, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h
        intro ⟨_, hc⟩
        cases hc
      | allowList allowed allowCreds =>
        simp only [horg] at h
        split at h
        · rename_i hok
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
          intro ⟨hstar, _⟩
          exact hok.1 hstar
        · cases h

/-- Under `.allowList`, every granted origin is an exact member of the allow-list, is never `*`,
and sets `Vary: Origin`. -/
theorem allowList_exact (cfg : Config) (request : Request)
    {allowed : List String} {allowCreds : Bool} {acao : String} {creds vary : Bool}
    (horg : cfg.origins = .allowList allowed allowCreds)
    (h : cfg.allowOrigin? request = some (acao, creds, vary)) :
    acao ∈ allowed ∧ acao ≠ "*" ∧ creds = allowCreds ∧ vary = true := by
  unfold Config.allowOrigin? at h
  cases ho : request.header? "origin" with
  | none => simp [ho] at h
  | some orig =>
    simp only [ho] at h
    split at h
    · cases h
    · simp only [horg] at h
      split at h
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at hok
        exact ⟨hok.2, hok.1, rfl, rfl⟩
      · cases h

/-- When `request`'s origin is not allowed, `Config.apply` leaves `response` untouched. -/
theorem disallowed_origin_unchanged (cfg : Config) (request : Request) (response : Response)
    (h : cfg.allowOrigin? request = none) :
    cfg.apply request response = response := by
  simp [Config.apply, h]

/-- A preflight request from a disallowed origin fails closed with `403` and no CORS headers. -/
theorem preflight_disallowed_forbidden (cfg : Config) (request : Request)
    (hpre : isPreflight request = true) (hno : cfg.allowOrigin? request = none) :
    cfg.preflight? request = some (Response.text "cors forbidden\n" 403) := by
  simp [Config.preflight?, hpre, hno]

/-- A non-`OPTIONS` request is never a CORS preflight. -/
theorem preflight_none_of_ne_options (cfg : Config) (request : Request)
    (hne : request.method ≠ .options) :
    cfg.preflight? request = none := by
  have hbeq : (request.method == .options) = false := beq_eq_false_iff_ne.mpr hne
  simp [Config.preflight?, isPreflight, hbeq]

end Lanes.Http.Cors
