/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Totp

/-!
Soundness theorems for RFC 6238 TOTP (`Lanes/Web/Auth/Totp.lean`):

- **`verify_in_window`**: `verify` accepts a code only for a step `s` within
  `[cfg.stepOf now_s - cfg.window, cfg.stepOf now_s + cfg.window]` whose `codeForStep` equals
  the supplied code.
- **`verify_step_strictly_advances`**: when `lastUsedStep = some prev`, `verify` accepts only
  steps `s > prev`, so no time step can ever be accepted twice.
- **`verify_codeAt`**: positive behavioral witness — `codeAt cfg secret now_s` is accepted when
  `lastUsedStep` has not reached `cfg.stepOf now_s`.
- **`decodeSecret_encodeSecret`**: Base32 secret round-trip.
-/

@[expose] public section

namespace Lanes.Auth.Totp

private theorem foldl_first_eq_some {α : Type} (p : α → Bool) (xs : List α) (init : Option α)
    (s : α)
    (h : xs.foldl (fun acc x => acc.elim (if p x then some x else none) some) init = some s) :
    init = some s ∨ (init = none ∧ s ∈ xs ∧ p s = true) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil] at h
    exact .inl h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    cases init with
    | some v =>
      rcases ih (some v) h with h1 | ⟨h2, -⟩
      · exact .inl h1
      · cases h2
    | none =>
      cases hpx : p x with
      | true =>
        simp only [Option.elim, hpx, ↓reduceIte] at h
        rcases ih (some x) h with h1 | ⟨h2, -⟩
        · injection h1 with hxs
          subst hxs
          exact .inr ⟨rfl, List.mem_cons_self, hpx⟩
        · cases h2
      | false =>
        simp only [Option.elim, hpx, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih none h with h1 | ⟨-, hmem, hps⟩
        · cases h1
        · exact .inr ⟨rfl, List.mem_cons_of_mem x hmem, hps⟩

private theorem foldl_first_some_const {α : Type} (p : α → Bool) (xs : List α) (v : α) :
    xs.foldl (fun acc x => acc.elim (if p x then some x else none) some) (some v) = some v := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa [Option.elim] using ih

private theorem foldl_first_isSome_of_mem {α : Type} (p : α → Bool) (xs : List α) (init : Option α)
    {s : α} (hmem : s ∈ xs) (hp : p s = true) :
    (xs.foldl (fun acc x => acc.elim (if p x then some x else none) some) init).isSome = true := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases init with
    | some v =>
      simp only [Option.elim_some, foldl_first_some_const, Option.isSome_some]
    | none =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp only [Option.elim_none, hp, ↓reduceIte, foldl_first_some_const, Option.isSome_some]
      · cases hpx : p x with
        | true =>
          simp only [Option.elim_none, ↓reduceIte, foldl_first_some_const, Option.isSome_some]
        | false =>
          simp only [Option.elim_none, Bool.false_eq_true, ↓reduceIte]
          exact ih none htail

private theorem verify_spec (cfg : Config) (secret : ByteArray) (now_s : Nat) (code : String)
    (lastUsedStep : Option Nat) {s : Nat}
    (h : verify cfg secret now_s code lastUsedStep = some s) :
    cfg.stepOf now_s - cfg.window ≤ s ∧
    s ≤ cfg.stepOf now_s + cfg.window ∧
    stepAllowed lastUsedStep s = true ∧
    codeForStep cfg secret s = code := by
  unfold verify at h
  dsimp only at h
  rcases foldl_first_eq_some
      (fun x => stepAllowed lastUsedStep x && Bytes.same (codeForStep cfg secret x).toUTF8 code.toUTF8)
      _ none s h with hnone | ⟨-, hmem, hok⟩
  · cases hnone
  · simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨k, hk, rfl⟩ := hmem
    simp only [Bool.and_eq_true, Bytes.same_iff, String.toUTF8_eq_toByteArray,
      String.toByteArray_inj] at hok
    exact ⟨by omega, by omega, hok.1, hok.2⟩

/-- **`verify` accepts a code only within the configured skew window `[nowStep - window, nowStep + window]`,
and only when the code matches `codeForStep` at the accepted step.** -/
theorem verify_in_window (cfg : Config) (secret : ByteArray) (now_s : Nat) (code : String)
    (lastUsedStep : Option Nat) {s : Nat}
    (h : verify cfg secret now_s code lastUsedStep = some s) :
    cfg.stepOf now_s - cfg.window ≤ s ∧
    s ≤ cfg.stepOf now_s + cfg.window ∧
    codeForStep cfg secret s = code := by
  obtain ⟨hlo, hhi, -, hcode⟩ := verify_spec cfg secret now_s code lastUsedStep h
  exact ⟨hlo, hhi, hcode⟩

/-- **Replay guard: when `lastUsedStep = some prev`, `verify` accepts only steps `s > prev`.**
No time step can ever be accepted twice once the caller persists the returned step. -/
theorem verify_step_strictly_advances (cfg : Config) (secret : ByteArray) (now_s : Nat)
    (code : String) (prev s : Nat)
    (h : verify cfg secret now_s code (some prev) = some s) :
    prev < s := by
  obtain ⟨-, -, hallow, -⟩ := verify_spec cfg secret now_s code (some prev) h
  simpa [stepAllowed] using hallow

/-- **Positive witness: `codeAt cfg secret now_s` is accepted** whenever `lastUsedStep` is either
`none` or strictly behind `cfg.stepOf now_s`. -/
theorem verify_codeAt (cfg : Config) (secret : ByteArray) (now_s : Nat)
    (lastUsedStep : Option Nat)
    (hfresh : ∀ prev, lastUsedStep = some prev → prev < cfg.stepOf now_s) :
    ∃ s, verify cfg secret now_s (codeAt cfg secret now_s) lastUsedStep = some s := by
  have hmem : cfg.stepOf now_s ∈
      (List.range (cfg.stepOf now_s + cfg.window - (cfg.stepOf now_s - cfg.window) + 1)).map
        (· + (cfg.stepOf now_s - cfg.window)) := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨cfg.stepOf now_s - (cfg.stepOf now_s - cfg.window), by omega, by omega⟩
  have hallow : stepAllowed lastUsedStep (cfg.stepOf now_s) = true := by
    cases lastUsedStep with
    | none => rfl
    | some prev => simp [stepAllowed, hfresh prev rfl]
  have hok : (stepAllowed lastUsedStep (cfg.stepOf now_s) &&
      Bytes.same (codeForStep cfg secret (cfg.stepOf now_s)).toUTF8
        (codeAt cfg secret now_s).toUTF8) = true := by
    simp [hallow, codeAt, Bytes.same_iff]
  have hisSome : (verify cfg secret now_s (codeAt cfg secret now_s) lastUsedStep).isSome = true := by
    unfold verify
    dsimp only
    exact foldl_first_isSome_of_mem
      (fun x => stepAllowed lastUsedStep x &&
        Bytes.same (codeForStep cfg secret x).toUTF8 (codeAt cfg secret now_s).toUTF8)
      _ none hmem hok
  cases h : verify cfg secret now_s (codeAt cfg secret now_s) lastUsedStep with
  | none => simp [h] at hisSome
  | some s => exact ⟨s, rfl⟩

/-- Base32 secret round-trip: `decodeSecret (encodeSecret secret) = some secret`. -/
theorem decodeSecret_encodeSecret (secret : ByteArray) :
    decodeSecret (encodeSecret secret) = some secret := by
  simp [decodeSecret, encodeSecret, Base32.decode_encode, Option.orElse]

end Lanes.Auth.Totp
