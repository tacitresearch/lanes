/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
Arithmetic bound lemmas for `Int64` so bounded increments (`a < b → a + 1 ≤ b`) prove without
round-tripping through `.toInt.toNat`.
-/

@[expose] public section

namespace Int64

theorem toInt_add_of_bounds {a b : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  have h : (a.toInt + b.toInt).bmod (2 ^ 64) = a.toInt + b.toInt := by
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  exact h

theorem toInt_add_one_of_lt {a b : Int64} (h : a < b) :
    (a + 1).toInt = a.toInt + 1 := by
  have hlt : a.toInt < b.toInt := Int64.lt_iff_toInt_lt.mp h
  have hlo : -(2 ^ 63 : Int) ≤ a.toInt := Int64.le_toInt a
  have hhi : b.toInt < 2 ^ 63 := Int64.toInt_lt b
  have h1 : (1 : Int64).toInt = 1 := rfl
  rw [toInt_add_of_bounds (by omega) (by omega), h1]

theorem add_one_le_of_lt {a b : Int64} (h : a < b) :
    a + 1 ≤ b := by
  rw [Int64.le_iff_toInt_le, toInt_add_one_of_lt h]
  have := Int64.lt_iff_toInt_lt.mp h
  omega

theorem nonneg_add_one_of_lt {a b : Int64} (h0 : (0 : Int64) ≤ a) (h : a < b) :
    (0 : Int64) ≤ a + 1 := by
  rw [Int64.le_iff_toInt_le, toInt_add_one_of_lt h]
  have := Int64.le_iff_toInt_le.mp h0
  have hz : (0 : Int64).toInt = 0 := rfl
  omega

theorem lt_add_one_of_lt {a b : Int64} (h : a < b) :
    a < a + 1 := by
  rw [Int64.lt_iff_toInt_lt, toInt_add_one_of_lt h]
  omega

theorem toInt_sub_of_bounds {a b : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_sub_one_of_gt {a b : Int64} (h : b < a) :
    (a - 1).toInt = a.toInt - 1 := by
  have hlt : b.toInt < a.toInt := Int64.lt_iff_toInt_lt.mp h
  have hlo : -(2 ^ 63 : Int) ≤ b.toInt := Int64.le_toInt b
  have hhi : a.toInt < 2 ^ 63 := Int64.toInt_lt a
  have h1 : (1 : Int64).toInt = 1 := rfl
  rw [Int64.toInt_sub, h1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

end Int64

/-- Discharge `Int64` order, equality, range, and bounded arithmetic goals by rewriting `Int64`
relations and conversions to `Int` and calling `omega`. -/
macro "int64_omega" : tactic =>
  `(tactic| (
    try simp (discharger := omega) only [
      ne_eq,
      Int64.le_iff_toInt_le,
      Int64.lt_iff_toInt_lt,
      ← Int64.toInt_inj,
      Int64.toInt_zero,
      Int64.toInt_one,
      Int64.toInt_minValue,
      Int64.toInt_maxValue,
      Int64.toInt_neg,
      Int64.toInt_ofNat_of_lt,
      Int64.toInt_ofNat,
      Int64.size,
      Int.bmod_eq_of_le,
      Int64.toInt_ofInt_of_le
    ] at *
    try simp (discharger := omega) only [
      Int64.toInt_add_of_bounds,
      Int64.toInt_sub_of_bounds,
      Int64.toInt_ofNat_of_lt,
      Int64.toInt_ofInt_of_le
    ] at *
    omega
  ))
