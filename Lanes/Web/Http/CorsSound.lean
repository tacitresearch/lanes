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
  cases ho : request.singleHeader? "origin" with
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
  cases ho : request.singleHeader? "origin" with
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

/-- Duplicate `Origin` headers are never granted CORS access. -/
theorem duplicate_origin_disallowed (cfg : Config) (request : Request) {a b : String} {rest : List String}
    (hdup : request.headerValues "origin" = a :: b :: rest) :
    cfg.allowOrigin? request = none := by
  simp [Config.allowOrigin?, Request.singleHeader?, hdup]

private theorem mem_addVaryOrigin {hs : List (String × String)} {kv : String × String}
    (h : kv ∈ addVaryOrigin hs) : kv ∈ hs ∨ kv = ("vary", "Origin") := by
  unfold addVaryOrigin at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · simp only [List.mem_append, List.mem_singleton] at h
    exact h

/-- When `request`'s origin is not allowed, `Config.apply` leaves status and body untouched and
adds at most `Vary: Origin` (never `Access-Control-Allow-Origin` or credentials). -/
theorem disallowed_origin_unchanged (cfg : Config) (request : Request) (response : Response)
    (h : cfg.allowOrigin? request = none) :
    (cfg.apply request response).status = response.status
      ∧ (cfg.apply request response).body = response.body
      ∧ ∀ kv ∈ (cfg.apply request response).headers,
          kv ∈ response.headers ∨ kv = ("vary", "Origin") := by
  simp only [Config.apply, h]
  cases cfg.origins with
  | any => exact ⟨rfl, rfl, fun _ hmem => Or.inl hmem⟩
  | allowList _ _ => exact ⟨rfl, rfl, fun _ hmem => mem_addVaryOrigin hmem⟩

/-- A preflight request from a disallowed origin fails closed with `403` and no CORS grant. -/
theorem preflight_disallowed_forbidden (cfg : Config) (request : Request)
    (hpre : isPreflight request = true) (hno : cfg.allowOrigin? request = none) :
    ∃ r, cfg.preflight? request = some r ∧ r.status = 403
      ∧ ∀ k v, (k, v) ∈ r.headers →
          k ≠ "access-control-allow-origin" ∧ k ≠ "access-control-allow-credentials" := by
  simp only [Config.preflight?, hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hno]
  cases cfg.origins with
  | any =>
    refine ⟨Response.text "cors forbidden\n" 403, by simp, rfl, fun k v hmem => ?_⟩
    simp only [Response.text, Response.ofText, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _⟩ := hmem
    exact ⟨by decide, by decide⟩
  | allowList _ _ =>
    let base := Response.text "cors forbidden\n" 403
    refine ⟨{ base with headers := addVaryOrigin base.headers }, by simp [base], rfl, fun k v hmem => ?_⟩
    rcases mem_addVaryOrigin hmem with hbase | hvary
    · simp only [base, Response.text, Response.ofText, List.mem_singleton, Prod.mk.injEq] at hbase
      obtain ⟨rfl, _⟩ := hbase
      exact ⟨by decide, by decide⟩
    · simp only [Prod.mk.injEq] at hvary
      obtain ⟨rfl, _⟩ := hvary
      exact ⟨by decide, by decide⟩

/-- A non-`OPTIONS` request is never a CORS preflight. -/
theorem preflight_none_of_ne_options (cfg : Config) (request : Request)
    (hne : request.method ≠ .options) :
    cfg.preflight? request = none := by
  have hbeq : (request.method == .options) = false := beq_eq_false_iff_ne.mpr hne
  simp [Config.preflight?, isPreflight, hbeq]

end Lanes.Http.Cors
