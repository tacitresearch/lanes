/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Float
public import Lanes.Proof.Utf8

/-!
What `Lanes.Binary64` is proved to do: `nearest` gives the one magnitude that is `Nearest`
(`nearest_iff`), `parse` reads the bits `format` wrote for every binary64 but a NaN
(`parse_format`), and no decimal that rounds to a magnitude has fewer digits than `shortest`'s
(`shortest_minimal`). Which of the shortest `shortest` gives, which texts `parse` refuses, and
an exponent past `exponentBound` are compared with Go, not proved (`Tests/Oracle/Float.lean`).
-/

@[expose] public section

namespace Lanes.Binary64

/-! ### Magnitudes in order -/

theorem shift_mul_le (b : Nat) : shift b * 2 ^ 52 ≤ b := by
  unfold shift; omega

theorem scaled_succ (b : Nat) : scaled (b + 1) = scaled b + 2 ^ shift b := by
  unfold scaled significand
  have hle := shift_mul_le b
  by_cases hc : (b + 1) / 2 ^ 52 = b / 2 ^ 52
  · have hs : shift (b + 1) = shift b := by unfold shift; rw [hc]
    rw [hs, show b + 1 - shift b * 2 ^ 52 = (b - shift b * 2 ^ 52) + 1 by omega, Nat.succ_mul]
  · by_cases hq : b / 2 ^ 52 = 0
    · have h1 : shift (b + 1) = 0 := by unfold shift; omega
      have h0 : shift b = 0 := by unfold shift; omega
      simp [h1, h0]
    · have h1 : shift (b + 1) = shift b + 1 := by unfold shift; omega
      have hb : b - shift b * 2 ^ 52 = 2 ^ 53 - 1 := by unfold shift at *; omega
      have hb1 : b + 1 - (shift b + 1) * 2 ^ 52 = 2 ^ 52 := by unfold shift at *; omega
      rw [h1, hb, hb1, show 2 ^ (shift b + 1) = 2 ^ shift b * 2 from Nat.pow_succ ..]
      generalize 2 ^ shift b = t
      omega

theorem scaled_lt {a b : Nat} (h : a < b) : scaled a < scaled b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have := Nat.two_pow_pos (shift b)
    rw [scaled_succ]
    rcases Nat.lt_or_ge a b with hlt | hge
    · have := ih hlt; omega
    · have : a = b := by omega
      subst this; omega

theorem scaled_le {a b : Nat} (h : a ≤ b) : scaled a ≤ scaled b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact Nat.le_of_lt (scaled_lt hlt)
  · have : a = b := by omega
    subst this; exact Nat.le_refl _

theorem scaled_of_lt {b : Nat} (h : b < 2 ^ 53) : scaled b = b := by
  have : shift b = 0 := by unfold shift; omega
  simp [scaled, significand, this]

/-! ### `floor` -/

theorem floor_of_lt {n : Nat} (h : n < 2 ^ 53) : floor n = n := by
  have : n.log2 - 52 = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hpos)).mpr h
      omega
  simp [floor, this]

theorem floor_spec (n : Nat) : scaled (floor n) ≤ n ∧ n < scaled (floor n + 1) := by
  rcases Nat.lt_or_ge n (2 ^ 53) with hlt | hge
  · rw [scaled_succ, floor_of_lt hlt, scaled_of_lt hlt]
    have := Nat.two_pow_pos (shift n)
    omega
  · have hn : n ≠ 0 := by omega
    have hlog : 53 ≤ n.log2 := (Nat.le_log2 hn).mpr hge
    obtain ⟨s, hs⟩ : ∃ s, n.log2 = s + 52 := ⟨n.log2 - 52, by omega⟩
    have hpos := Nat.two_pow_pos s
    have hlow : 2 ^ 52 * 2 ^ s ≤ n := by
      rw [← Nat.pow_add, Nat.add_comm, ← hs]; exact Nat.log2_self_le hn
    have hhigh : n < 2 ^ 53 * 2 ^ s := by
      rw [← Nat.pow_add, show 53 + s = n.log2 + 1 by omega]; exact Nat.lt_log2_self
    have hm1 : 2 ^ 52 ≤ n / 2 ^ s := (Nat.le_div_iff_mul_le hpos).mpr hlow
    have hm2 : n / 2 ^ s < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hpos).mpr hhigh
    have hfloor : floor n = s * 2 ^ 52 + n / 2 ^ s := by simp [floor, hs]
    have hshift : shift (floor n) = s := by rw [hfloor]; unfold shift; omega
    have hsig : significand (floor n) = n / 2 ^ s := by
      unfold significand; rw [hshift, hfloor]; omega
    rw [scaled_succ, hshift]
    unfold scaled
    rw [hshift, hsig]
    have := Nat.div_add_mod n (2 ^ s)
    have := Nat.mod_lt n hpos
    rw [Nat.mul_comm]
    omega

/-! ### `nearest` is `Nearest` -/

theorem lowMid_succ (b : Nat) : lowMid (b + 1) = highMid b := by
  rw [lowMid, Nat.add_sub_cancel, highMid]

/-- What `floor (p / q)` says of `p` and `q`. -/
theorem floor_div {p q : Nat} (hq : 0 < q) :
    scaled (floor (p / q)) * q ≤ p ∧ p < scaled (floor (p / q) + 1) * q :=
  ⟨(Nat.le_div_iff_mul_le hq).mp (floor_spec _).1, (Nat.div_lt_iff_lt_mul hq).mp (floor_spec _).2⟩

theorem nearest_spec {p q : Nat} (hq : 0 < q) : Nearest p q (nearest p q) := by
  obtain ⟨hlow, hhigh⟩ := floor_div (p := p) hq
  unfold nearest
  dsimp only
  generalize floor (p / q) = b at *
  have hstep := Nat.mul_le_mul_right q (scaled_le (show b + 1 ≤ b + 1 + 1 by omega))
  have hbelow := Nat.mul_le_mul_right q (scaled_le (Nat.sub_le b 1))
  split
  · rename_i hup
    refine ⟨?_, ?_, ?_⟩ <;> simp only [lowMid_succ, highMid, Nat.add_mul] at * <;> omega
  · rename_i hup
    refine ⟨?_, ?_, fun hodd => ?_⟩
    · simp only [lowMid, highMid, Nat.add_mul] at *; omega
    · simp only [highMid, Nat.add_mul] at *; omega
    · have hlt := Nat.mul_lt_mul_of_pos_right (scaled_lt (show b - 1 < b by omega)) hq
      simp only [lowMid, highMid, Nat.add_mul] at *; omega

theorem nearest_unique {p q b : Nat} (hq : 0 < q) (h : Nearest p q b) : nearest p q = b := by
  obtain ⟨hlow, hhigh⟩ := floor_div (p := p) hq
  obtain ⟨low, high, tie⟩ := h
  unfold nearest
  dsimp only
  generalize floor (p / q) = f at *
  have hle : b ≤ f + 1 := by
    apply Nat.le_of_not_lt
    intro hgt
    have h1 := Nat.mul_le_mul_right q (scaled_le (show f + 1 ≤ b - 1 by omega))
    have h2 := Nat.mul_le_mul_right q (scaled_le (show f + 1 ≤ b by omega))
    simp only [lowMid, Nat.add_mul] at low; omega
  have hge : f ≤ b := by
    apply Nat.le_of_not_lt
    intro hgt
    have h1 := Nat.mul_lt_mul_of_pos_right (scaled_lt (show b < f by omega)) hq
    have h2 := Nat.mul_le_mul_right q (scaled_le (show b + 1 ≤ f by omega))
    simp only [highMid, Nat.add_mul] at high; omega
  rcases Nat.lt_or_ge f b with hlt | hge'
  · obtain rfl : b = f + 1 := by omega
    rw [lowMid_succ] at low tie
    split
    · rfl
    · rename_i hno
      exfalso
      apply hno
      rcases Nat.lt_or_ge (highMid f * q) (2 * p) with hlt' | hge''
      · exact .inl hlt'
      · refine .inr ⟨by omega, ?_⟩
        apply Classical.byContradiction
        intro hodd
        exact (tie (by omega)).1 (by omega)
  · obtain rfl : b = f := by omega
    split
    · rename_i hup
      exfalso
      rcases hup with hup | ⟨heq, hodd⟩
      · omega
      · exact (tie hodd).2 heq.symm
    · rfl

theorem nearest_iff {p q b : Nat} (hq : 0 < q) : nearest p q = b ↔ Nearest p q b :=
  ⟨fun h => h ▸ nearest_spec hq, nearest_unique hq⟩

/-! ### The midpoints, in quarters of the gap -/

theorem significand_pos {b : Nat} (h : 0 < b) : 0 < significand b := by
  unfold significand shift; omega

theorem significand_lt (b : Nat) : significand b < 2 ^ 53 := by
  unfold significand shift; omega

theorem highMid_eq (b : Nat) : 2 * highMid b = (4 * significand b + 2) * 2 ^ shift b := by
  rw [highMid, scaled_succ, scaled, Nat.add_mul, Nat.mul_assoc]
  generalize significand b * 2 ^ shift b = x
  omega

theorem lowMid_eq {b : Nat} (h : 0 < b) : 2 * lowMid b = lowQuarters b * 2 ^ shift b := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hsig := significand_pos h
  rw [lowMid, Nat.add_sub_cancel, scaled_succ, lowQuarters]
  split
  · rename_i hedge
    have hs : shift (a + 1) = shift a + 1 := by
      unfold significand shift at *; omega
    have hx : scaled a + 2 ^ shift a = significand (a + 1) * 2 ^ shift (a + 1) := by
      rw [← scaled_succ, scaled]
    rw [hs, Nat.pow_succ] at hx ⊢
    rw [Nat.sub_mul, Nat.mul_assoc]
    generalize significand (a + 1) * (2 ^ shift a * 2) = x at *
    generalize 2 ^ shift a = t at *
    omega
  · rename_i hedge
    have hs : shift (a + 1) = shift a := by
      unfold significand shift at *; omega
    have hx : scaled a + 2 ^ shift a = significand (a + 1) * 2 ^ shift (a + 1) := by
      rw [← scaled_succ, scaled]
    rw [hs] at hx ⊢
    rw [Nat.sub_mul, Nat.mul_assoc]
    have := Nat.mul_le_mul_right (2 ^ shift a) hsig
    generalize significand (a + 1) * 2 ^ shift a = x at *
    generalize 2 ^ shift a = t at *
    omega

theorem quarter_pos (b : Nat) : 0 < quarter b :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- The interval is three quarters of a gap wide at least, and starts above zero. -/
theorem lowQuarters_bounds {b : Nat} (hb : 0 < b) :
    2 ≤ lowQuarters b ∧ lowQuarters b + 3 ≤ 4 * significand b + 2 := by
  have := significand_pos hb
  unfold lowQuarters
  split <;> omega

/-! ### A decimal against the midpoints, in `quarter`'s units -/

private theorem le_iff_of_scaled {a b a' b' c k : Nat} (hc : 0 < c) (hk : 0 < k)
    (ha : c * a = a' * k) (hb : c * b = b' * k) : a ≤ b ↔ a' ≤ b' := by
  rw [← Nat.mul_le_mul_left_iff hc, ha, hb, Nat.mul_le_mul_right_iff hk]

set_option exponentiation.threshold 1076 in
theorem one_pos : 0 < one := Nat.two_pow_pos 1074

set_option exponentiation.threshold 1076 in
/-- What `quarter` is: `2 ^ (shift b - 1076)`, in units of `10 ^ -(1076 - shift b)`. -/
theorem quarter_eq (b : Nat) :
    2 ^ shift b * 10 ^ (1076 - shift b) = quarter b * (2 * (2 * one)) := by
  unfold quarter
  generalize shift b = s
  rw [show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add,
    show s + (1076 - s) = s - 1076 + (1074 + 1 + 1) by omega, Nat.pow_add, Nat.pow_succ,
    Nat.pow_succ, one, Nat.mul_comm (2 ^ 1074 * 2) 2, Nat.mul_comm (2 ^ 1074) 2]
  exact Nat.mul_right_comm ..

/-- A midpoint `X`, which is `x` quarters of a gap `T`, and a decimal `D * J`, each times the
same number: `A`, `J`, `Q`, `R` and `G` are powers of ten, `W` and `V` of two. -/
private theorem cross {X x T U W V A J Q R G D : Nat} (hX : 2 * X = x * T) (hU : T * A = U * W)
    (hW : W = 2 * (2 * V)) (hJ : J * Q = A * R * G) :
    2 * A * G * (X * Q) = x * U * G * (W * Q)
      ∧ 2 * A * G * (2 * (D * R * V)) = D * J * (W * Q) := by
  constructor
  · calc 2 * A * G * (X * Q) = 2 * X * A * G * Q := by ac_rfl
      _ = x * (T * A) * G * Q := by rw [hX]; ac_rfl
      _ = x * U * G * (W * Q) := by rw [hU]; ac_rfl
  · calc 2 * A * G * (2 * (D * R * V)) = D * (A * R * G) * (2 * (2 * V)) := by ac_rfl
      _ = D * (J * Q) * W := by rw [hJ, hW]
      _ = D * J * (W * Q) := by ac_rfl

/-- The decimal `d * 10 ^ k` against a midpoint `X` of `b` that is `x` quarters of the gap, as
`ofDecimal` compares them and as whole numbers of `quarter b`'s units cut in `10 ^ g`. -/
theorem decimal_mid {b X x d g e : Nat} {k : Int} (hX : 2 * X = x * 2 ^ shift b)
    (he : (e : Int) = k + (1076 - shift b : Nat) + g) :
    (X * 10 ^ (-k).toNat ≤ 2 * (d * 10 ^ k.toNat * one) ↔ x * quarter b * 10 ^ g ≤ d * 10 ^ e)
      ∧ (2 * (d * 10 ^ k.toNat * one) ≤ X * 10 ^ (-k).toNat
        ↔ d * 10 ^ e ≤ x * quarter b * 10 ^ g) := by
  have hJ : 10 ^ e * 10 ^ (-k).toNat = 10 ^ (1076 - shift b) * 10 ^ k.toNat * 10 ^ g := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hc : 0 < 2 * 10 ^ (1076 - shift b) * 10 ^ g :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hone := one_pos
  have hk : 0 < 2 * (2 * one) * 10 ^ (-k).toNat := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  obtain ⟨h1, h2⟩ := cross (D := d) hX (quarter_eq b) rfl hJ
  exact ⟨le_iff_of_scaled hc hk h1 h2, le_iff_of_scaled hc hk h2 h1⟩

/-- A decimal that rounds to `b`, between the midpoints in `quarter b`'s units cut in `10 ^ g`. -/
theorem interval_of_nearest {b d g e : Nat} {k : Int} (hb : 0 < b)
    (he : (e : Int) = k + (1076 - shift b : Nat) + g)
    (h : Nearest (d * 10 ^ k.toNat * one) (10 ^ (-k).toNat) b) :
    lowQuarters b * quarter b * 10 ^ g + b % 2 ≤ d * 10 ^ e
      ∧ d * 10 ^ e + b % 2 ≤ (4 * significand b + 2) * quarter b * 10 ^ g := by
  obtain ⟨lowLe, lowGe⟩ := decimal_mid (d := d) (lowMid_eq hb) he
  obtain ⟨highGe, highLe⟩ := decimal_mid (d := d) (highMid_eq b) he
  have hlow := lowLe.mp h.low
  have hhigh := highLe.mp h.high
  rcases Nat.mod_two_eq_zero_or_one b with hodd | hodd
  · omega
  · have h1 : ¬ d * 10 ^ e ≤ lowQuarters b * quarter b * 10 ^ g := fun hle =>
      (h.tie hodd).1 (Nat.le_antisymm h.low (lowGe.mpr hle))
    have h2 : ¬ (4 * significand b + 2) * quarter b * 10 ^ g ≤ d * 10 ^ e := fun hle =>
      (h.tie hodd).2 (Nat.le_antisymm h.high (highGe.mpr hle))
    omega

/-- The exponent `shortest` gives a decimal of `10 ^ j` in `quarter b`'s units. -/
def exponentOf (b j : Nat) : Int := (j : Int) - (1076 - shift b : Nat)

/-- A decimal in `interval b` rounds to `b`. -/
theorem nearest_of_interval {b d j : Nat} (hb : 0 < b) (hlow : (interval b).1 ≤ d * 10 ^ j)
    (hhigh : d * 10 ^ j ≤ (interval b).2.2) :
    Nearest (d * 10 ^ (exponentOf b j).toNat * one) (10 ^ (-exponentOf b j).toNat) b := by
  have he : (j : Int) = exponentOf b j + (1076 - shift b : Nat) + (0 : Nat) := by
    unfold exponentOf; omega
  obtain ⟨lowLe, lowGe⟩ := decimal_mid (d := d) (lowMid_eq hb) he
  obtain ⟨highGe, highLe⟩ := decimal_mid (d := d) (highMid_eq b) he
  have hq := Nat.mul_pos (show 0 < 4 * significand b + 2 by omega) (quarter_pos b)
  simp only [interval] at hlow hhigh
  simp only [Nat.pow_zero, Nat.mul_one] at lowLe lowGe highLe highGe
  refine ⟨lowLe.mpr (by omega), highLe.mpr (by omega), fun hodd => ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · have := lowGe.mp (by omega); omega
  · have := highGe.mp (by omega); omega

/-! ### `shortest` is in the interval -/

theorem trim_reaches {low high j : Nat} (h : (low + 10 ^ j - 1) / 10 ^ j ≤ high / 10 ^ j) :
    (low + 10 ^ trim low high j - 1) / 10 ^ trim low high j ≤ high / 10 ^ trim low high j := by
  fun_induction trim low high j with
  | case1 j hstep ih => exact ih hstep.2
  | case2 j hstop => exact h

theorem pick_bounds {low centre high j : Nat} (h : (low + 10 ^ j - 1) / 10 ^ j ≤ high / 10 ^ j) :
    low ≤ pick low centre high j * 10 ^ j ∧ pick low centre high j * 10 ^ j ≤ high := by
  have hp : 0 < 10 ^ j := Nat.pow_pos (by decide)
  unfold pick
  dsimp only
  generalize (if 10 ^ j < 2 * (centre % 10 ^ j) ∨ 10 ^ j = 2 * (centre % 10 ^ j) ∧ centre / 10 ^ j % 2 = 1
    then centre / 10 ^ j + 1 else centre / 10 ^ j) = d
  generalize hD : max ((low + 10 ^ j - 1) / 10 ^ j) (min (high / 10 ^ j) d) = D
  have hge : (low + 10 ^ j - 1) / 10 ^ j ≤ D := hD ▸ Nat.le_max_left _ _
  have hle : D ≤ high / 10 ^ j := hD ▸ Nat.max_le.mpr ⟨h, Nat.min_le_left _ _⟩
  constructor
  · have := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le hge)
    rw [Nat.succ_mul] at this
    omega
  · exact (Nat.le_div_iff_mul_le hp).mp hle

theorem start_le (b : Nat) : 10 ^ start b ≤ quarter b := by
  unfold start quarter
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  apply Nat.mul_le_mul
  · calc (10 ^ 3) ^ ((shift b - 1076) / 10) ≤ (2 ^ 10) ^ ((shift b - 1076) / 10) :=
        Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (10 * ((shift b - 1076) / 10)) := (Nat.pow_mul ..).symm
      _ ≤ 2 ^ (shift b - 1076) := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le ..)
  · calc (10 ^ 9) ^ ((1076 - shift b) / 13) ≤ (5 ^ 13) ^ ((1076 - shift b) / 13) :=
        Nat.pow_le_pow_left (by decide) _
      _ = 5 ^ (13 * ((1076 - shift b) / 13)) := (Nat.pow_mul ..).symm
      _ ≤ 5 ^ (1076 - shift b) := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le ..)

/-- `trim` starts at a power of ten with a multiple in the interval: the interval is wider. -/
theorem start_reaches {b : Nat} (hb : 0 < b) :
    ((interval b).1 + 10 ^ start b - 1) / 10 ^ start b ≤ (interval b).2.2 / 10 ^ start b := by
  have hp : 0 < 10 ^ start b := Nat.pow_pos (by decide)
  have hstart := start_le b
  have hwide := Nat.mul_le_mul_right (quarter b) (lowQuarters_bounds hb).2
  rw [Nat.le_div_iff_mul_le hp]
  refine Nat.le_trans (Nat.div_mul_le_self ..) ?_
  simp only [interval]
  rw [Nat.add_mul] at hwide
  omega

/-- The decimal `shortest` gives for a finite magnitude other than zero rounds to it. -/
theorem ofDecimal_shortest {b : Nat} (hb : 0 < b) (hfinite : b < infinity) :
    ofDecimal (shortest b).1 (shortest b).2 = b := by
  have hreach := trim_reaches (start_reaches hb)
  obtain ⟨hlow, hhigh⟩ := pick_bounds (centre := (interval b).2.1) hreach
  have hq : 0 < 10 ^ (-exponentOf b (trim (interval b).1 (interval b).2.2 (start b))).toNat :=
    Nat.pow_pos (by decide)
  have := nearest_unique hq (nearest_of_interval hb hlow hhigh)
  unfold ofDecimal shortest
  dsimp only
  rw [show ((trim (interval b).1 (interval b).2.2 (start b) : Nat) : Int)
    - ((1076 - shift b : Nat) : Int) = exponentOf b (trim (interval b).1 (interval b).2.2
      (start b)) from rfl, this]
  exact Nat.min_eq_right (Nat.le_of_lt hfinite)

/-! ### No decimal with fewer digits is in the interval -/

theorem trim_stops (low high j : Nat) :
    ¬(10 ^ (trim low high j + 1) ≤ high ∧ (low + 10 ^ (trim low high j + 1) - 1)
      / 10 ^ (trim low high j + 1) ≤ high / 10 ^ (trim low high j + 1)) := by
  fun_induction trim low high j with
  | case1 j hstep ih => exact ih
  | case2 j hstop => exact hstop

/-- No multiple of the next power of ten after `trim`'s lies in the interval, but zero. -/
theorem trim_maximal {low high j m : Nat} (hm : 0 < m)
    (hlow : low ≤ m * 10 ^ (trim low high j + 1)) : high < m * 10 ^ (trim low high j + 1) := by
  have hstop := trim_stops low high j
  generalize trim low high j = t at *
  have hp : 0 < 10 ^ (t + 1) := Nat.pow_pos (by decide)
  apply Nat.lt_of_not_le
  intro hhigh
  refine hstop ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ hm) hhigh, Nat.le_trans
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr ?_)) ((Nat.le_div_iff_mul_le hp).mpr hhigh)⟩
  rw [Nat.succ_mul]
  omega

/-- A decimal on a coarser grid than the one `trim` ends at is not in the interval. -/
private theorem coarser_absurd {low high j d e : Nat}
    (hmax : ∀ m, 0 < m → low ≤ m * 10 ^ (j + 1) → high < m * 10 ^ (j + 1)) (hd : 0 < d)
    (hje : j < e) (hlow : low ≤ d * 10 ^ e) (hhigh : d * 10 ^ e ≤ high) : False := by
  have hsplit : d * 10 ^ e = d * 10 ^ (e - (j + 1)) * 10 ^ (j + 1) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  have := hmax (d * 10 ^ (e - (j + 1))) (Nat.mul_pos hd (Nat.pow_pos (by decide)))
    (by rw [← hsplit]; exact hlow)
  rw [← hsplit] at this
  omega

/-- A decimal `d * 10 ^ e`, on the grid `trim` ends at or a finer one cut in `10 ^ g`, that is
above `x`, the last whole number under the interval, has digits no fewer than `D`'s, the
multiple of `10 ^ j` in the interval: a power of ten between them would be in it too. -/
private theorem finer_digits {low high x j D d e g n : Nat}
    (hmax : ∀ m, 0 < m → low ≤ m * 10 ^ (j + 1) → high < m * 10 ^ (j + 1))
    (hhigh : D * 10 ^ j ≤ high) (hx : low ≤ x + 1) (hd : d < 10 ^ n) (hn : 0 < n) (hje : e ≤ j)
    (hlow : x * 10 ^ g ≤ d * 10 ^ e) : D < 10 ^ n := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  apply Nat.lt_of_not_le
  intro hD
  have hgpos : 0 < 10 ^ g := Nat.pow_pos (by decide)
  have hN : 10 ^ n * 10 ^ (j + 1) = 10 ^ (n + 1) * 10 ^ j := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hNhigh := Nat.le_trans (Nat.mul_le_mul_right (10 ^ j) hD) hhigh
  have h1 : d * 10 ^ e < 10 ^ (n + 1) * 10 ^ e :=
    Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos (by decide))
  have h2 : 10 ^ (n + 1) * 10 ^ e ≤ 10 ^ (n + 1) * 10 ^ j * 10 ^ g := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) hje)
      (Nat.le_mul_of_pos_right _ hgpos))
  have h3 : x < 10 ^ (n + 1) * 10 ^ j := Nat.lt_of_mul_lt_mul_right (a := 10 ^ g) (by omega)
  have := hmax (10 ^ n) (Nat.pow_pos (by decide)) (by rw [hN]; omega)
  rw [hN] at this
  omega

theorem nearest_of_ofDecimal {b d : Nat} {k : Int} (hfinite : b < infinity)
    (h : ofDecimal d k = b) : Nearest (d * 10 ^ k.toNat * one) (10 ^ (-k).toNat) b := by
  have := nearest_spec (p := d * 10 ^ k.toNat * one) (q := 10 ^ (-k).toNat) (Nat.pow_pos (by decide))
  unfold ofDecimal at h
  generalize nearest (d * 10 ^ k.toNat * one) (10 ^ (-k).toNat) = r at h this
  obtain rfl : r = b := by omega
  exact this

/-- No decimal that reads as `b` has fewer digits than the one `shortest` gives: `shortest b`'s
digits are under every power of ten that the digits of such a decimal are under. -/
theorem shortest_minimal {b d n : Nat} {k : Int} (hb : 0 < b) (hfinite : b < infinity)
    (h : ofDecimal d k = b) (hd : d < 10 ^ n) : (shortest b).1 < 10 ^ n := by
  obtain ⟨hlow, hhigh⟩ := pick_bounds (centre := (interval b).2.1)
    (trim_reaches (start_reaches hb))
  have hmax := fun m hm => trim_maximal (low := (interval b).1) (high := (interval b).2.2)
    (j := start b) (m := m) hm
  obtain ⟨hlo, hhi⟩ := interval_of_nearest (g := (-(k + (1076 - shift b : Nat))).toNat)
    (e := (k + (1076 - shift b : Nat)).toNat) hb (by omega) (nearest_of_ofDecimal hfinite h)
  have hquarters := lowQuarters_bounds hb
  have hlq : 0 < lowQuarters b * quarter b := Nat.mul_pos (by omega) (quarter_pos b)
  clear h
  unfold shortest
  dsimp only
  simp only [interval] at hlow hhigh hmax ⊢
  generalize trim (lowQuarters b * quarter b + b % 2) ((4 * significand b + 2) * quarter b - b % 2)
    (start b) = j at *
  generalize pick (lowQuarters b * quarter b + b % 2) (4 * significand b * quarter b)
    ((4 * significand b + 2) * quarter b - b % 2) j = D at *
  generalize hg : (-(k + (1076 - shift b : Nat))).toNat = g at *
  generalize he : (k + (1076 - shift b : Nat)).toNat = e at *
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have := Nat.mul_pos hlq (Nat.pow_pos (n := g) (show 0 < 10 by decide))
    simp only [Nat.zero_mul] at hlo
    omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hd; omega
  rcases Nat.lt_or_ge j e with hje | hje
  · obtain rfl : g = 0 := by omega
    simp only [Nat.pow_zero, Nat.mul_one] at hlo hhi
    exact (coarser_absurd hmax hdpos hje hlo (by omega)).elim
  · exact finer_digits hmax hhigh (by omega) hd hn hje
      (Nat.le_trans (Nat.le_add_right ..) hlo)

/-! ### Digits as text -/

theorem digit_of_mem_toChars {n : Nat} {c : Char} (h : c ∈ Digits.toChars 10 n) : digit c = true := by
  simp only [Digits.toChars, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  have : ∀ d, d < 10 → digit (Digits.char d) = true := by decide
  exact this d (Digits.lt_of_mem_digits (by decide) hd)

theorem digit_of_mem_zeros {k : Nat} {c : Char} (h : c ∈ zeros k) : digit c = true := by
  rw [List.eq_of_mem_replicate h]; decide

theorem ofChars?_zeros_append (k : Nat) (cs : List Char) :
    Digits.ofChars? 10 (zeros k ++ cs) = Digits.ofChars? 10 cs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [zeros, List.replicate_succ, List.cons_append, Digits.ofChars?_cons_zero (by decide)]
    exact ih

theorem ofChars?_append_zeros (cs : List Char) (k : Nat) :
    Digits.ofChars? 10 (cs ++ zeros k) = (Digits.ofChars? 10 cs).map (· * 10 ^ k) := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [zeros, List.replicate_succ', ← List.append_assoc,
      Digits.ofChars?_append_zero (by decide)]
    rw [zeros] at ih
    rw [ih]
    cases Digits.ofChars? 10 cs <;> simp [Nat.pow_succ, Nat.mul_assoc]

/-! ### `parseDecimal` reads what `render` writes -/

theorem parseExponent_renderExponent {e : Int} (h : e.natAbs ≤ exponentBound) :
    parseExponent (renderExponent e) = some e := by
  have hds : Digits.ofChars? 10 (zeros (2 - (Digits.toChars 10 e.natAbs).length)
      ++ Digits.toChars 10 e.natAbs) = some e.natAbs := by
    rw [ofChars?_zeros_append, Digits.ofChars?_toChars (b := 10) (by decide) (by decide)]
  by_cases hneg : e < 0
  · simp [parseExponent, renderExponent, hneg, hds, Digits.toChars_ne_nil]; omega
  · simp [parseExponent, renderExponent, hneg, hds, Digits.toChars_ne_nil]; omega

private theorem while_exponent {tail : List Char} (h : tail = [] ∨ tail.head? = some 'e') :
    tail.takeWhile digit = [] ∧ tail.dropWhile digit = tail ∧ tail.head? ≠ some '.' := by
  rcases h with rfl | h
  · simp
  · match tail, h with
    | c :: rest, h =>
      obtain rfl : c = 'e' := by simpa using h
      refine ⟨by simp [show digit (Char.ofNat 101) = false by decide],
        by simp [show digit (Char.ofNat 101) = false by decide], by simp⟩

theorem parseDecimal_layout {whole fraction tail : List Char} (hw : ∀ c ∈ whole, digit c = true)
    (hf : ∀ c ∈ fraction, digit c = true) (hne : whole ≠ [])
    (ht : tail = [] ∨ tail.head? = some 'e') :
    parseDecimal (layout whole fraction tail) = (parseExponent tail).bind fun e =>
      (Digits.ofChars? 10 (whole ++ fraction)).map fun d => (d, e - fraction.length) := by
  obtain ⟨htake, hdrop, hpoint⟩ := while_exponent ht
  unfold parseDecimal layout
  by_cases hfrac : fraction = []
  · subst hfrac
    simp only [ite_true, List.append_nil, List.takeWhile_append_of_pos hw,
      List.dropWhile_append_of_pos hw, htake, hdrop, hpoint, ite_false, hne, List.length_nil]
  · have hnotDigit : digit '.' = false := by decide
    simp only [hfrac, ite_false, List.append_assoc, List.takeWhile_append_of_pos hw,
      List.dropWhile_append_of_pos hw, List.cons_append, List.takeWhile_cons, List.dropWhile_cons,
      hnotDigit, Bool.false_eq_true, List.append_nil, List.head?_cons, ite_true,
      List.tail_cons, List.takeWhile_append_of_pos hf, List.dropWhile_append_of_pos hf, htake,
      hdrop, List.append_eq_nil_iff, hne, false_and]

theorem ofDecimal_mul_pow (d n : Nat) : ofDecimal (d * 10 ^ n) 0 = ofDecimal d n := by
  simp [ofDecimal]

/-- What `parseDecimal` reads in `render`'s text is the number written. -/
theorem parseDecimal_render {d : Nat} {k : Int}
    (hbound : (((Digits.toChars 10 d).length : Int) + k - 1).natAbs ≤ exponentBound) :
    ∃ d' k', parseDecimal (render d k) = some (d', k') ∧ ofDecimal d' k' = ofDecimal d k := by
  have hds := Digits.ofChars?_toChars (b := 10) (by decide) (by decide) d
  have hdigit : ∀ c ∈ Digits.toChars 10 d, digit c = true := fun c => digit_of_mem_toChars
  have hne := Digits.toChars_ne_nil 10 d
  unfold render
  dsimp only
  generalize Digits.toChars 10 d = ds at *
  have hlen : 0 < ds.length := List.length_pos_iff.mpr hne
  split
  · refine ⟨d, k, ?_, rfl⟩
    rw [parseDecimal_layout (fun c hc => hdigit c (List.mem_of_mem_take hc))
      (fun c hc => hdigit c (List.mem_of_mem_drop hc)) (by simp [hne]) (.inr rfl),
      parseExponent_renderExponent hbound, List.take_append_drop, hds]
    simp only [Option.bind_some, Option.map_some, List.length_drop, Option.some.injEq,
      Prod.mk.injEq, true_and]
    omega
  · split
    · rename_i hpoint
      refine ⟨d, k, ?_, rfl⟩
      rw [parseDecimal_layout (by simp [digit]) (fun c hc => (List.mem_append.mp hc).elim
        digit_of_mem_zeros (hdigit c)) (by simp) (.inl rfl)]
      rw [List.singleton_append, Digits.ofChars?_cons_zero (by decide), ofChars?_zeros_append, hds]
      simp only [parseExponent, Option.bind_some, Option.map_some, List.length_append, zeros,
        List.length_replicate, Option.some.injEq, Prod.mk.injEq, true_and]
      omega
    · rename_i hpoint
      have hw : ∀ c ∈ ds.take ((ds.length : Int) + k).toNat
          ++ zeros (((ds.length : Int) + k).toNat - ds.length), digit c = true :=
        fun c hc => (List.mem_append.mp hc).elim (fun h => hdigit c (List.mem_of_mem_take h))
          digit_of_mem_zeros
      have hwne : ds.take ((ds.length : Int) + k).toNat
          ++ zeros (((ds.length : Int) + k).toNat - ds.length) ≠ [] := by
        simp [hne]; omega
      rw [parseDecimal_layout hw (fun c hc => hdigit c (List.mem_of_mem_drop hc)) hwne (.inl rfl)]
      rcases Nat.lt_or_ge ((ds.length : Int) + k).toNat ds.length with hp | hp
      · refine ⟨d, k, ?_, rfl⟩
        rw [show ((ds.length : Int) + k).toNat - ds.length = 0 by omega]
        simp only [zeros, List.replicate_zero, List.append_nil, List.take_append_drop, hds,
          parseExponent, Option.bind_some, Option.map_some, List.length_drop, Option.some.injEq,
          Prod.mk.injEq, true_and]
        omega
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, k = n := ⟨k.toNat, by omega⟩
        refine ⟨d * 10 ^ n, 0, ?_, ofDecimal_mul_pow d n⟩
        rw [List.take_of_length_le hp, List.drop_of_length_le hp, List.append_nil,
          ofChars?_append_zeros, hds]
        simp only [parseExponent, Option.bind_some, Option.map_some, List.length_nil,
          Option.some.injEq, Prod.mk.injEq]
        constructor
        · congr 2; omega
        · rfl

/-! ### What `shortest` gives is short -/

set_option exponentiation.threshold 1076 in
theorem quarter_le {b : Nat} (h : b < infinity) : quarter b ≤ 5 ^ 1076 := by
  have hs : shift b ≤ 2045 := by unfold shift infinity at *; omega
  calc 2 ^ (shift b - 1076) * 5 ^ (1076 - shift b)
      ≤ 5 ^ (shift b - 1076) * 5 ^ (1076 - shift b) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 5 ^ (shift b - 1076 + (1076 - shift b)) := (Nat.pow_add ..).symm
    _ ≤ 5 ^ 1076 := Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 1076 in
theorem interval_high_lt {b : Nat} (h : b < infinity) : (interval b).2.2 < 10 ^ 770 := by
  have hm := significand_lt b
  have hbig : (2 : Nat) ^ 56 * 5 ^ 1076 < 10 ^ 770 := by decide
  have := Nat.mul_le_mul (show 4 * significand b + 2 ≤ 2 ^ 56 by omega) (quarter_le h)
  simp only [interval]
  omega

theorem interval_low_pos {b : Nat} (hb : 0 < b) : 0 < (interval b).1 := by
  have := Nat.mul_pos (show 0 < lowQuarters b by have := lowQuarters_bounds hb; omega)
    (quarter_pos b)
  simp only [interval]
  omega

/-- The digits and the exponent of `shortest` are within what `parse` reads: crude bounds, the
digits being 17 at most. -/
theorem shortest_bounds {b : Nat} (hb : 0 < b) (hfinite : b < infinity) :
    (Digits.toChars 10 (shortest b).1).length ≤ 770 ∧ -1076 ≤ (shortest b).2
      ∧ (shortest b).2 < 770 := by
  obtain ⟨hlow, hhigh⟩ := pick_bounds (centre := (interval b).2.1)
    (trim_reaches (start_reaches hb))
  have hpos := interval_low_pos hb
  have hlt := interval_high_lt hfinite
  unfold shortest
  dsimp only
  generalize trim (interval b).1 (interval b).2.2 (start b) = j at *
  generalize pick (interval b).1 (interval b).2.1 (interval b).2.2 j = d at *
  have hten : 0 < 10 ^ j := Nat.pow_pos (by decide)
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hlow; omega
  have hd' : d < 10 ^ 770 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right d hten) (Nat.lt_of_le_of_lt hhigh hlt)
  have hj : j < 770 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hd) (Nat.lt_of_le_of_lt hhigh hlt))
  exact ⟨Digits.length_toChars_le (by decide) (by decide) hd', by omega, by omega⟩

theorem length_renderExponent_le {e : Int} (h : e.natAbs < 10 ^ 4) :
    (renderExponent e).length ≤ 6 := by
  have := Digits.length_toChars_le (b := 10) (k := 4) (by decide) (by decide) h
  simp only [renderExponent, List.length_cons, List.length_append, zeros, List.length_replicate]
  omega

theorem length_layout (whole fraction tail : List Char) :
    (layout whole fraction tail).length ≤ whole.length + 1 + fraction.length + tail.length := by
  unfold layout
  split <;> simp <;> omega

theorem length_render_le {d : Nat} {k : Int}
    (h : (((Digits.toChars 10 d).length : Int) + k - 1).natAbs < 10 ^ 4) :
    (render d k).length ≤ (Digits.toChars 10 d).length + 8 := by
  have hne := Digits.toChars_ne_nil 10 d
  unfold render
  dsimp only
  generalize Digits.toChars 10 d = ds at *
  have hlen : 0 < ds.length := List.length_pos_iff.mpr hne
  split
  · have := length_renderExponent_le h
    refine Nat.le_trans (length_layout ..) ?_
    simp only [List.length_take, List.length_drop]
    omega
  · rename_i hform
    simp only [exponentFrom] at hform
    split
    · refine Nat.le_trans (length_layout ..) ?_
      simp only [List.length_append, zeros, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
    · refine Nat.le_trans (length_layout ..) ?_
      simp only [List.length_append, zeros, List.length_replicate, List.length_take,
        List.length_drop, List.length_nil]
      omega

/-! ### `parse` reads what `format` writes -/

theorem ofDecimal_zero : ofDecimal 0 0 = 0 := by
  have hn : Nearest 0 1 0 := by
    refine ⟨?_, Nat.zero_le _, fun h => by omega⟩
    simp [lowMid, scaled_of_lt (show 0 < 2 ^ 53 by decide)]
  simp [ofDecimal, nearest_unique (by decide) hn]

/-- A text `parseDecimal` reads starts with a digit or a point. -/
theorem head_of_parseDecimal {cs : List Char} {r : Nat × Int} (h : parseDecimal cs = some r) :
    ∃ c rest, cs = c :: rest ∧ (digit c = true ∨ c = '.') := by
  match cs with
  | [] => simp [parseDecimal] at h
  | c :: rest =>
    refine ⟨c, rest, rfl, ?_⟩
    by_cases hc : digit c = true
    · exact .inl hc
    · by_cases hp : c = '.'
      · exact .inr hp
      · simp [parseDecimal, hc, hp] at h

theorem parseDecimal_formatMagnitude {b : Nat} (hfinite : b < infinity) :
    ∃ d k, parseDecimal (formatMagnitude b) = some (d, k) ∧ ofDecimal d k = b := by
  unfold formatMagnitude
  split
  · rename_i hb
    subst hb
    refine ⟨0, 0, ?_, ofDecimal_zero⟩
    have := parseDecimal_layout (whole := ['0']) (fraction := []) (tail := []) (by simp [digit])
      (by simp) (by simp) (.inl rfl)
    simpa [layout, parseExponent, Digits.ofChars?, Digits.values?, Digits.value?, Digits.valueOf,
      Digits.join] using this
  · rename_i hb
    split
    · omega
    obtain ⟨hlen, hlow, hhigh⟩ := shortest_bounds (Nat.pos_of_ne_zero hb) hfinite
    obtain ⟨d, k, hparse, hvalue⟩ := parseDecimal_render (d := (shortest b).1)
      (k := (shortest b).2) (by unfold exponentBound maxBytes; omega)
    exact ⟨d, k, hparse, hvalue.trans (ofDecimal_shortest (Nat.pos_of_ne_zero hb) hfinite)⟩

theorem length_formatMagnitude_le {b : Nat} (h : b ≤ infinity) :
    (formatMagnitude b).length ≤ 778 := by
  unfold formatMagnitude
  split
  · simp
  · rename_i hb
    split
    · decide
    · rename_i hinf
      obtain ⟨hlen, hlow, hhigh⟩ := shortest_bounds (Nat.pos_of_ne_zero hb) (by omega)
      have := length_render_le (d := (shortest b).1) (k := (shortest b).2) (by omega)
      omega

theorem parseMagnitude_formatMagnitude {b : Nat} (h : b ≤ infinity) :
    parseMagnitude (formatMagnitude b) = some b := by
  rcases Nat.lt_or_ge b infinity with hfinite | hinf
  · obtain ⟨d, k, hparse, hvalue⟩ := parseDecimal_formatMagnitude hfinite
    obtain ⟨c, rest, hcs, hc⟩ := head_of_parseDecimal hparse
    have hnot : formatMagnitude b ≠ ['I', 'n', 'f'] := by
      rw [hcs]
      intro heq
      obtain rfl : c = 'I' := (List.cons.inj heq).1
      rcases hc with hc | hc <;> revert hc <;> decide
    simp [parseMagnitude, hnot, hparse, hvalue]
  · obtain rfl : b = infinity := by omega
    simp [parseMagnitude, formatMagnitude, infinity]

private theorem toUInt64_eq {n : Nat} {x : UInt64} (h : n = x.toNat) : n.toUInt64 = x := by
  subst h; simp [Nat.toUInt64]

private theorem parse_ofList {cs : List Char} (h : cs.length ≤ 1024) :
    parse (String.ofList cs) = parseChars cs := by
  have := utf8ByteSize_ofList_le cs
  unfold parse
  split
  · unfold maxBytes at *; omega
  · rw [String.toList_ofList]

private theorem parseChars_minus (cs : List Char) :
    parseChars ('-' :: cs) = (parseMagnitude cs).map fun b => (2 ^ 63 + b).toUInt64 := by
  simp [parseChars]

private theorem parseChars_plus (cs : List Char) :
    parseChars ('+' :: cs) = (parseMagnitude cs).map Nat.toUInt64 := by
  simp [parseChars]

/-- `parse` reads the bits `format` wrote, for every number, either zero and both infinities. -/
theorem parse_format {x : UInt64} (h : x.toNat % 2 ^ 63 ≤ infinity) : parse (format x) = some x := by
  have hlen := length_formatMagnitude_le h
  have hmag := parseMagnitude_formatMagnitude h
  have hx := x.toNat_lt
  unfold format
  dsimp only
  generalize hb : x.toNat % 2 ^ 63 = b at *
  split
  · omega
  · split
    · rw [parse_ofList (by rw [List.length_cons]; omega), parseChars_minus, hmag, Option.map_some,
        toUInt64_eq (x := x) (by omega)]
    · split
      · rw [parse_ofList (by rw [List.length_cons]; omega), parseChars_plus, hmag, Option.map_some,
          toUInt64_eq (x := x) (by omega)]
      · obtain ⟨d, k, hparse, -⟩ := parseDecimal_formatMagnitude (b := b) (by omega)
        obtain ⟨c, rest, hcs, hc⟩ := head_of_parseDecimal hparse
        have hnan : c ≠ 'N' := by rintro rfl; revert hc; decide
        have hminus : c ≠ '-' := by rintro rfl; revert hc; decide
        have hplus : c ≠ '+' := by rintro rfl; revert hc; decide
        rw [parse_ofList (by omega)]
        unfold parseChars
        rw [hmag, hcs]
        simp [hnan, hminus, hplus]
        exact toUInt64_eq (by omega)

/-- Every NaN is written `NaN`, which reads as one NaN. -/
theorem parse_format_nan {x : UInt64} (h : infinity < x.toNat % 2 ^ 63) :
    parse (format x) = some nan := by
  unfold format
  dsimp only
  split
  · decide
  · contradiction

end Lanes.Binary64
