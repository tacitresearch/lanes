/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Time
public import Lanes.Db.Columns
public import Lanes.Db.DbMSound

/-!
# Soundness of `Instant` and `Duration`

Codec round-trip laws (`Scalar`, `Int64Scalar`, `LawfulJson`, `PlainJson`), SQL ordering agreement,
bounded exact arithmetic, checked arithmetic, saturating arithmetic, `Nat` conversion round-trips,
and `DbM.now` weakest-precondition laws.
-/

@[expose] public section

namespace Lanes.TimeSound

open Lanes.Db

private theorem minValue_toInt : Int64.minValue.toInt = -(2 ^ 63 : Int) := by decide
private theorem maxValue_toInt : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide

private theorem checkedInt64_eq_some_iff {n : Int} {x : Int64} :
    checkedInt64 n = some x ↔
      Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt ∧ x.toInt = n := by
  have hmin := minValue_toInt
  have hmax := maxValue_toInt
  unfold checkedInt64
  split
  · rename_i h
    constructor
    · intro hx
      cases hx
      refine ⟨h.1, h.2, ?_⟩
      exact Int64.toInt_ofInt_of_le (by omega) (by omega)
    · intro ⟨_, _, hx⟩
      congr 1
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_ofInt_of_le (by omega) (by omega), hx]
  · rename_i h
    constructor
    · intro hx; cases hx
    · intro ⟨hlo, hhi, _⟩; exact absurd ⟨hlo, hhi⟩ h

private theorem checkedInt64_isSome_iff {n : Int} :
    (checkedInt64 n).isSome = true ↔
      Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt := by
  unfold checkedInt64
  split <;> simp_all

private theorem map_checkedInt64_isSome_iff {α : Type} (mk : Int64 → α) {n : Int} :
    (mk <$> checkedInt64 n).isSome = true ↔
      Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt := by
  change (Option.map mk (checkedInt64 n)).isSome = true ↔ _
  rw [Option.isSome_map]
  exact checkedInt64_isSome_iff

private theorem map_checkedInt64_eq_some_iff {α : Type} (mk : Int64 → α) (ms : α → Int64)
    (hmk : ∀ x, ms (mk x) = x) (hms : ∀ a, mk (ms a) = a) {n : Int} {r : α} :
    (mk <$> checkedInt64 n) = some r ↔
      Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt ∧ (ms r).toInt = n := by
  change Option.map mk (checkedInt64 n) = some r ↔ _
  cases hc : checkedInt64 n with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
    intro hlo hhi hms_eq
    have hsome : checkedInt64 n = some (ms r) := checkedInt64_eq_some_iff.mpr ⟨hlo, hhi, hms_eq⟩
    rw [hc] at hsome
    cases hsome
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    have ⟨hlo, hhi, hx⟩ := checkedInt64_eq_some_iff.mp hc
    constructor
    · intro h
      subst h
      exact ⟨hlo, hhi, by rw [hmk, hx]⟩
    · intro ⟨_, _, hr⟩
      have hx' : x = ms r := Int64.toInt_inj.mp (hx.trans hr.symm)
      rw [hx', hms]

private theorem clampInt64_toInt_eq_of_bounds {n : Int}
    (hlo : Int64.minValue.toInt ≤ n) (hhi : n ≤ Int64.maxValue.toInt) :
    (clampInt64 n).toInt = n := by
  have hmin := minValue_toInt
  have hmax := maxValue_toInt
  unfold clampInt64
  have h1 : ¬ (n < Int64.minValue.toInt) := by omega
  have h2 : ¬ (Int64.maxValue.toInt < n) := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem clampInt64_ge_of_le {a : Int64} {n : Int} (h : a.toInt ≤ n) :
    a ≤ clampInt64 n := by
  rw [Int64.le_iff_toInt_le]
  unfold clampInt64
  have ha_lo := Int64.le_toInt a
  have ha_hi := Int64.toInt_lt a
  have hmin := minValue_toInt
  have hmax := maxValue_toInt
  split
  · omega
  · split
    · omega
    · rename_i h1 h2
      rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
      exact h

private theorem clampInt64_le_of_ge {a : Int64} {n : Int} (h : n ≤ a.toInt) :
    clampInt64 n ≤ a := by
  rw [Int64.le_iff_toInt_le]
  unfold clampInt64
  have ha_lo := Int64.le_toInt a
  have ha_hi := Int64.toInt_lt a
  have hmin := minValue_toInt
  have hmax := maxValue_toInt
  split
  · omega
  · split
    · omega
    · rename_i h1 h2
      rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
      exact h

private theorem int_value_compare (a b : Int64) :
    (Sql.Value.int a).compare (Sql.Value.int b) = compare a b := by
  simp only [Sql.Value.compare, Ord.compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt,
    ← Int64.toInt_inj]

/-- `Instant` round-trips through SQL `Scalar` values without loss. -/
theorem instant_scalar_roundtrip (t : Instant) :
    Scalar.ofValue (Scalar.toValue t) = some t :=
  Scalar.ofValue_toValue t

/-- `Duration` round-trips through SQL `Scalar` values without loss. -/
theorem duration_scalar_roundtrip (d : Duration) :
    Scalar.ofValue (Scalar.toValue d) = some d :=
  Scalar.ofValue_toValue d

/-- `Instant` `Int64Scalar` encoding is injective. -/
theorem instant_int64Scalar_inj {a b : Instant}
    (h : Int64Scalar.toInt64 a = Int64Scalar.toInt64 b) : a = b :=
  Int64Scalar.toInt64_inj h

/-- `Duration` `Int64Scalar` encoding is injective. -/
theorem duration_int64Scalar_inj {a b : Duration}
    (h : Int64Scalar.toInt64 a = Int64Scalar.toInt64 b) : a = b :=
  Int64Scalar.toInt64_inj h

/-- SQL `Sql.Value.compare` on encoded `Instant` values matches `Ord Instant`. -/
theorem instant_value_compare (a b : Instant) :
    (Scalar.toValue a).compare (Scalar.toValue b) = compare a b :=
  int_value_compare a.ms b.ms

/-- SQL `Sql.Value.compare` on encoded `Duration` values matches `Ord Duration`. -/
theorem duration_value_compare (a b : Duration) :
    (Scalar.toValue a).compare (Scalar.toValue b) = compare a b :=
  int_value_compare a.ms b.ms

/-- `Instant` round-trips through JSON without loss. -/
theorem instant_json_roundtrip (t : Instant) :
    fromJson? (toJson t) = .ok t :=
  fromJson?_toJson t

/-- `Duration` round-trips through JSON without loss. -/
theorem duration_json_roundtrip (d : Duration) :
    fromJson? (toJson d) = .ok d :=
  fromJson?_toJson d

/-- `Instant` JSON is always plain (safe for canonical JSON text storage). -/
theorem instant_json_plain (t : Instant) : (toJson t).Plain :=
  toJson_plain t

/-- `Duration` JSON is always plain (safe for canonical JSON text storage). -/
theorem duration_json_plain (d : Duration) : (toJson d).Plain :=
  toJson_plain d

/-- Adding a duration within `Int64` bounds advances `Instant.ms.toInt` exactly. -/
theorem instant_add_toInt {t : Instant} {d : Duration}
    (hlo : -(2 ^ 63 : Int) ≤ t.ms.toInt + d.ms.toInt)
    (hhi : t.ms.toInt + d.ms.toInt < 2 ^ 63) :
    (t + d).ms.toInt = t.ms.toInt + d.ms.toInt :=
  Int64.toInt_add_of_bounds hlo hhi

/-- Subtracting a duration within `Int64` bounds shifts `Instant.ms.toInt` exactly. -/
theorem instant_sub_toInt {t : Instant} {d : Duration}
    (hlo : -(2 ^ 63 : Int) ≤ t.ms.toInt - d.ms.toInt)
    (hhi : t.ms.toInt - d.ms.toInt < 2 ^ 63) :
    (t - d).ms.toInt = t.ms.toInt - d.ms.toInt :=
  Int64.toInt_sub_of_bounds hlo hhi

/-- Differencing two instants within `Int64` bounds equals the exact integer difference. -/
theorem instant_diff_toInt {a b : Instant}
    (hlo : -(2 ^ 63 : Int) ≤ a.ms.toInt - b.ms.toInt)
    (hhi : a.ms.toInt - b.ms.toInt < 2 ^ 63) :
    (a - b).ms.toInt = a.ms.toInt - b.ms.toInt :=
  Int64.toInt_sub_of_bounds hlo hhi

/-- Adding a non-negative duration without overflow never moves an instant backwards. -/
theorem instant_le_add_of_nonneg {t : Instant} {d : Duration}
    (hd : Duration.zero ≤ d)
    (hhi : t.ms.toInt + d.ms.toInt < 2 ^ 63) :
    t ≤ t + d := by
  have hd' : 0 ≤ d.ms.toInt := by
    simpa [Duration.le_iff] using Int64.le_iff_toInt_le.mp hd
  have hlo : -(2 ^ 63 : Int) ≤ t.ms.toInt + d.ms.toInt := by
    have := Int64.le_toInt t.ms
    omega
  rw [Instant.le_iff, Int64.le_iff_toInt_le, instant_add_toInt hlo hhi]
  omega

/-- Adding a positive duration without overflow strictly advances an instant. -/
theorem instant_lt_add_of_pos {t : Instant} {d : Duration}
    (hd : Duration.zero < d)
    (hhi : t.ms.toInt + d.ms.toInt < 2 ^ 63) :
    t < t + d := by
  have hd' : 0 < d.ms.toInt := by
    simpa [Duration.lt_iff] using Int64.lt_iff_toInt_lt.mp hd
  have hlo : -(2 ^ 63 : Int) ≤ t.ms.toInt + d.ms.toInt := by
    have := Int64.le_toInt t.ms
    omega
  rw [Instant.lt_iff, Int64.lt_iff_toInt_lt, instant_add_toInt hlo hhi]
  omega

/-- `Instant.checkedAdd` succeeds with `r` iff the mathematical sum lies in `Int64` bounds and
equals `r.ms.toInt`. -/
theorem instant_checkedAdd_eq_some_iff {t : Instant} {d : Duration} {r : Instant} :
    t.checkedAdd d = some r ↔
      Int64.minValue.toInt ≤ t.ms.toInt + d.ms.toInt ∧
      t.ms.toInt + d.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = t.ms.toInt + d.ms.toInt :=
  map_checkedInt64_eq_some_iff Instant.mk Instant.ms (fun _ => rfl) (fun _ => rfl)

/-- `Instant.checkedAdd` returns `some _` iff the mathematical sum lies within both `Int64` bounds. -/
theorem instant_checkedAdd_isSome_iff {t : Instant} {d : Duration} :
    (t.checkedAdd d).isSome = true ↔
      Int64.minValue.toInt ≤ t.ms.toInt + d.ms.toInt ∧
      t.ms.toInt + d.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Instant.mk

/-- `Instant.checkedAdd` returns the exact integer sum when it succeeds. -/
theorem instant_checkedAdd_toInt {t : Instant} {d : Duration} {r : Instant}
    (h : t.checkedAdd d = some r) :
    r.ms.toInt = t.ms.toInt + d.ms.toInt :=
  (instant_checkedAdd_eq_some_iff.mp h).2.2

/-- `Instant.checkedAdd` returns `none` when the sum overflows `Int64`. -/
theorem instant_checkedAdd_none_of_overflow {t : Instant} {d : Duration}
    (h : Int64.maxValue.toInt < t.ms.toInt + d.ms.toInt) :
    t.checkedAdd d = none := by
  unfold Instant.checkedAdd checkedInt64
  rw [ite_eq_right (by omega)]
  rfl

/-- `Instant.checkedSub` succeeds with `r` iff the mathematical difference lies in `Int64` bounds
and equals `r.ms.toInt`. -/
theorem instant_checkedSub_eq_some_iff {t : Instant} {d : Duration} {r : Instant} :
    t.checkedSub d = some r ↔
      Int64.minValue.toInt ≤ t.ms.toInt - d.ms.toInt ∧
      t.ms.toInt - d.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = t.ms.toInt - d.ms.toInt :=
  map_checkedInt64_eq_some_iff Instant.mk Instant.ms (fun _ => rfl) (fun _ => rfl)

/-- `Instant.checkedSub` returns `some _` iff the mathematical difference lies within both `Int64`
bounds. -/
theorem instant_checkedSub_isSome_iff {t : Instant} {d : Duration} :
    (t.checkedSub d).isSome = true ↔
      Int64.minValue.toInt ≤ t.ms.toInt - d.ms.toInt ∧
      t.ms.toInt - d.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Instant.mk

/-- `Instant.checkedSub` returns the exact integer difference when it succeeds. -/
theorem instant_checkedSub_toInt {t : Instant} {d : Duration} {r : Instant}
    (h : t.checkedSub d = some r) :
    r.ms.toInt = t.ms.toInt - d.ms.toInt :=
  (instant_checkedSub_eq_some_iff.mp h).2.2

/-- `Instant.checkedDiff` succeeds with `r` iff the mathematical difference lies in `Int64` bounds
and equals `r.ms.toInt`. -/
theorem instant_checkedDiff_eq_some_iff {a b : Instant} {r : Duration} :
    a.checkedDiff b = some r ↔
      Int64.minValue.toInt ≤ a.ms.toInt - b.ms.toInt ∧
      a.ms.toInt - b.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = a.ms.toInt - b.ms.toInt :=
  map_checkedInt64_eq_some_iff Duration.mk Duration.ms (fun _ => rfl) (fun _ => rfl)

/-- `Instant.checkedDiff` returns `some _` iff the mathematical difference lies within both `Int64`
bounds. -/
theorem instant_checkedDiff_isSome_iff {a b : Instant} :
    (a.checkedDiff b).isSome = true ↔
      Int64.minValue.toInt ≤ a.ms.toInt - b.ms.toInt ∧
      a.ms.toInt - b.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Duration.mk

/-- `Instant.checkedDiff` returns the exact integer difference when it succeeds. -/
theorem instant_checkedDiff_toInt {a b : Instant} {r : Duration}
    (h : a.checkedDiff b = some r) :
    r.ms.toInt = a.ms.toInt - b.ms.toInt :=
  (instant_checkedDiff_eq_some_iff.mp h).2.2

/-- `Duration.checkedAdd` succeeds with `r` iff the mathematical sum lies in `Int64` bounds and
equals `r.ms.toInt`. -/
theorem duration_checkedAdd_eq_some_iff {a b r : Duration} :
    a.checkedAdd b = some r ↔
      Int64.minValue.toInt ≤ a.ms.toInt + b.ms.toInt ∧
      a.ms.toInt + b.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = a.ms.toInt + b.ms.toInt :=
  map_checkedInt64_eq_some_iff Duration.mk Duration.ms (fun _ => rfl) (fun _ => rfl)

/-- `Duration.checkedAdd` returns `some _` iff the mathematical sum lies within both `Int64`
bounds. -/
theorem duration_checkedAdd_isSome_iff {a b : Duration} :
    (a.checkedAdd b).isSome = true ↔
      Int64.minValue.toInt ≤ a.ms.toInt + b.ms.toInt ∧
      a.ms.toInt + b.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Duration.mk

/-- `Duration.checkedAdd` returns the exact integer sum when it succeeds. -/
theorem duration_checkedAdd_toInt {a b r : Duration}
    (h : a.checkedAdd b = some r) :
    r.ms.toInt = a.ms.toInt + b.ms.toInt :=
  (duration_checkedAdd_eq_some_iff.mp h).2.2

/-- `Duration.checkedSub` succeeds with `r` iff the mathematical difference lies in `Int64` bounds
and equals `r.ms.toInt`. -/
theorem duration_checkedSub_eq_some_iff {a b r : Duration} :
    a.checkedSub b = some r ↔
      Int64.minValue.toInt ≤ a.ms.toInt - b.ms.toInt ∧
      a.ms.toInt - b.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = a.ms.toInt - b.ms.toInt :=
  map_checkedInt64_eq_some_iff Duration.mk Duration.ms (fun _ => rfl) (fun _ => rfl)

/-- `Duration.checkedSub` returns `some _` iff the mathematical difference lies within both `Int64`
bounds. -/
theorem duration_checkedSub_isSome_iff {a b : Duration} :
    (a.checkedSub b).isSome = true ↔
      Int64.minValue.toInt ≤ a.ms.toInt - b.ms.toInt ∧
      a.ms.toInt - b.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Duration.mk

/-- `Duration.checkedSub` returns the exact integer difference when it succeeds. -/
theorem duration_checkedSub_toInt {a b r : Duration}
    (h : a.checkedSub b = some r) :
    r.ms.toInt = a.ms.toInt - b.ms.toInt :=
  (duration_checkedSub_eq_some_iff.mp h).2.2

/-- `Duration.checkedScale` succeeds with `r` iff the mathematical product lies in `Int64` bounds
and equals `r.ms.toInt`. -/
theorem duration_checkedScale_eq_some_iff {n : Nat} {d r : Duration} :
    d.checkedScale n = some r ↔
      Int64.minValue.toInt ≤ (n : Int) * d.ms.toInt ∧
      (n : Int) * d.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = (n : Int) * d.ms.toInt :=
  map_checkedInt64_eq_some_iff Duration.mk Duration.ms (fun _ => rfl) (fun _ => rfl)

/-- `Duration.checkedScale` returns `some _` iff the mathematical product lies within both `Int64`
bounds. -/
theorem duration_checkedScale_isSome_iff {n : Nat} {d : Duration} :
    (d.checkedScale n).isSome = true ↔
      Int64.minValue.toInt ≤ (n : Int) * d.ms.toInt ∧
      (n : Int) * d.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Duration.mk

/-- `Duration.checkedScale` returns the exact integer product when it succeeds. -/
theorem duration_checkedScale_toInt {n : Nat} {d r : Duration}
    (h : d.checkedScale n = some r) :
    r.ms.toInt = (n : Int) * d.ms.toInt :=
  (duration_checkedScale_eq_some_iff.mp h).2.2

/-- `Duration.checkedNeg` succeeds with `r` iff `-d.ms.toInt` lies in `Int64` bounds and equals
`r.ms.toInt`. -/
theorem duration_checkedNeg_eq_some_iff {d r : Duration} :
    d.checkedNeg = some r ↔
      Int64.minValue.toInt ≤ -d.ms.toInt ∧
      -d.ms.toInt ≤ Int64.maxValue.toInt ∧
      r.ms.toInt = -d.ms.toInt :=
  map_checkedInt64_eq_some_iff Duration.mk Duration.ms (fun _ => rfl) (fun _ => rfl)

/-- `Duration.checkedNeg` returns `some _` iff `-d.ms.toInt` lies within both `Int64` bounds. -/
theorem duration_checkedNeg_isSome_iff {d : Duration} :
    d.checkedNeg.isSome = true ↔
      Int64.minValue.toInt ≤ -d.ms.toInt ∧
      -d.ms.toInt ≤ Int64.maxValue.toInt :=
  map_checkedInt64_isSome_iff Duration.mk

/-- `Duration.checkedNeg` returns the exact negated integer when it succeeds. -/
theorem duration_checkedNeg_toInt {d r : Duration}
    (h : d.checkedNeg = some r) :
    r.ms.toInt = -d.ms.toInt :=
  (duration_checkedNeg_eq_some_iff.mp h).2.2

/-- Within `Int64` bounds, `Instant.saturatingAdd` agrees with `t + d`. -/
theorem instant_saturatingAdd_eq_add_of_bounds {t : Instant} {d : Duration}
    (hlo : -(2 ^ 63 : Int) ≤ t.ms.toInt + d.ms.toInt)
    (hhi : t.ms.toInt + d.ms.toInt < 2 ^ 63) :
    t.saturatingAdd d = t + d := by
  apply Instant.ext
  apply Int64.toInt_inj.mp
  have hmin := minValue_toInt
  have hmax := maxValue_toInt
  rw [Instant.saturatingAdd, clampInt64_toInt_eq_of_bounds (by omega) (by omega),
    instant_add_toInt hlo hhi]

/-- Unconditionally: saturating addition of a non-negative duration never moves an instant
backwards, even at `Int64.maxValue`. -/
theorem instant_saturatingAdd_ge_of_nonneg {t : Instant} {d : Duration}
    (hd : Duration.zero ≤ d) :
    t ≤ t.saturatingAdd d := by
  have hd' : 0 ≤ d.ms.toInt := by
    simpa [Duration.le_iff] using Int64.le_iff_toInt_le.mp hd
  exact clampInt64_ge_of_le (by omega)

/-- Unconditionally: saturating addition of a non-positive duration never moves an instant
forwards, even at `Int64.minValue`. -/
theorem instant_saturatingAdd_le_of_nonpos {t : Instant} {d : Duration}
    (hd : d ≤ Duration.zero) :
    t.saturatingAdd d ≤ t := by
  have hd' : d.ms.toInt ≤ 0 := by
    simpa [Duration.le_iff] using Int64.le_iff_toInt_le.mp hd
  exact clampInt64_le_of_ge (by omega)

/-- Unconditionally: saturating subtraction of a non-negative duration never moves an instant
forwards, even at `Int64.minValue`. -/
theorem instant_saturatingSub_le_of_nonneg {t : Instant} {d : Duration}
    (hd : Duration.zero ≤ d) :
    t.saturatingSub d ≤ t := by
  have hd' : 0 ≤ d.ms.toInt := by
    simpa [Duration.le_iff] using Int64.le_iff_toInt_le.mp hd
  exact clampInt64_le_of_ge (by omega)

/-- Within `Int64` bounds, `Duration.saturatingAdd` agrees with `a + b`. -/
theorem duration_saturatingAdd_eq_add_of_bounds {a b : Duration}
    (hlo : -(2 ^ 63 : Int) ≤ a.ms.toInt + b.ms.toInt)
    (hhi : a.ms.toInt + b.ms.toInt < 2 ^ 63) :
    a.saturatingAdd b = a + b := by
  apply Duration.ext
  apply Int64.toInt_inj.mp
  have hmin := minValue_toInt
  have hmax := maxValue_toInt
  rw [Duration.saturatingAdd, clampInt64_toInt_eq_of_bounds (by omega) (by omega),
    Duration.add_ms, Int64.toInt_add_of_bounds hlo hhi]

/-- Unconditionally: saturating addition of a non-negative duration never decreases a duration. -/
theorem duration_saturatingAdd_ge_of_nonneg {a b : Duration}
    (hb : Duration.zero ≤ b) :
    a ≤ a.saturatingAdd b := by
  have hb' : 0 ≤ b.ms.toInt := by
    simpa [Duration.le_iff] using Int64.le_iff_toInt_le.mp hb
  exact clampInt64_ge_of_le (by omega)

/-- For non-negative `Instant`, `toNatMs` is exact when `0 ≤ t.ms`. -/
theorem instant_ofNatMs_toNatMs {t : Instant} (h : Instant.zero ≤ t) :
    Instant.ofNatMs t.toNatMs = t := by
  apply Instant.ext
  exact Int64.ofNat_toNatClampNeg t.ms h

/-- For non-negative `Duration`, `toNatMs` is exact when `0 ≤ d.ms`. -/
theorem duration_ofNatMs_toNatMs {d : Duration} (h : Duration.zero ≤ d) :
    Duration.ofNatMs d.toNatMs = d := by
  apply Duration.ext
  exact Int64.ofNat_toNatClampNeg d.ms h

/-- `Instant.toNatMs` preserves `ofNatMs` for any natural number below `2^63`. -/
theorem instant_toNatMs_ofNatMs {n : Nat} (h : n < 2 ^ 63) :
    (Instant.ofNatMs n).toNatMs = n := by
  unfold Instant.toNatMs Instant.ofNatMs
  have htoInt : (Int64.ofNat n).toInt = (n : Int) := Int64.toInt_ofNat_of_lt h
  simp [Int64.toNatClampNeg, htoInt]

/-- `Duration.toNatMs` preserves `ofNatMs` for any natural number below `2^63`. -/
theorem duration_toNatMs_ofNatMs {n : Nat} (h : n < 2 ^ 63) :
    (Duration.ofNatMs n).toNatMs = n := by
  unfold Duration.toNatMs Duration.ofNatMs
  have htoInt : (Int64.ofNat n).toInt = (n : Int) := Int64.toInt_ofNat_of_lt h
  simp [Int64.toNatClampNeg, htoInt]

/-- `DbM.now` returns the moment's `Instant` and leaves the database untouched. -/
theorem dbM_now_sound {Db E : Type} [DbState Db] (m : Moment) (db : Db) :
    (DbM.now : QueryM Db E Instant).runQuery m db = .ok m.instant :=
  DbM.runQuery_now m db

end Lanes.TimeSound
