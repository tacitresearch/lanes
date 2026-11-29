/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Float
public import Lanes.Proof.Utf8

/-!
What `Lanes.Binary64` is proved to do: `nearest` gives the one magnitude that is `Nearest`
(`nearest_iff`); `parse` reads exactly the texts of the grammar `Text`, each as the bits nearest
the number it writes (`parse_iff`), and so the bits `format` wrote for every binary64 but a NaN
(`parse_format`); no decimal that rounds to a magnitude has fewer digits than `shortest`'s
(`shortest_minimal`), and none with as few is nearer (`shortest_nearest`).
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
  have hge : (low + 10 ^ j - 1) / 10 ^ j ≤ pick low centre high j := Nat.le_max_left _ _
  have hle : pick low centre high j ≤ high / 10 ^ j := Nat.max_le.mpr ⟨h, Nat.min_le_left _ _⟩
  generalize pick low centre high j = D at *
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

/-! ### No decimal as short is nearer -/

def gap (x y : Nat) : Nat := (x - y) + (y - x)

theorem gap_mul (x y m : Nat) : gap (x * m) (y * m) = gap x y * m := by
  simp [gap, Nat.sub_mul, Nat.add_mul]

/-- How far `digits * 10 ^ exponent` is from the magnitude `b`, in units of `2 ^ -1074` cut in
`10 ^ -exponent`. -/
def distance (b digits : Nat) (exponent : Int) : Nat :=
  gap (digits * 10 ^ exponent.toNat * one) (scaled b * 10 ^ (-exponent).toNat)

theorem pick_nearest {low centre high j m : Nat} (hlow : low ≤ m * 10 ^ j)
    (hhigh : m * 10 ^ j ≤ high) :
    gap (pick low centre high j * 10 ^ j) centre ≤ gap (m * 10 ^ j) centre := by
  have hp : 0 < 10 ^ j := Nat.pow_pos (by decide)
  unfold pick gap
  dsimp only
  generalize 10 ^ j = p at *
  have hdm := Nat.div_add_mod centre p
  have hr := Nat.mod_lt centre hp
  have hlo : (low + p - 1) / p ≤ m :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.succ_mul]; omega))
  have hhi : m ≤ high / p := (Nat.le_div_iff_mul_le hp).mpr hhigh
  generalize centre / p = d at *
  generalize centre % p = r at *
  generalize (low + p - 1) / p = lo at *
  generalize high / p = hi at *
  rw [Nat.mul_comm] at hdm
  have order : ∀ a : Nat, a ≤ d ∧ a * p ≤ d * p ∨ d + 1 ≤ a ∧ d * p + p ≤ a * p := fun a => by
    rcases Nat.lt_or_ge d a with h | h
    · exact .inr ⟨h, by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p h⟩
    · exact .inl ⟨h, Nat.mul_le_mul_right p h⟩
  have hm := order m
  have hl := order lo
  have hh := order hi
  have hlom := Nat.mul_le_mul_right p hlo
  have hhim := Nat.mul_le_mul_right p hhi
  rw [Nat.min_comm]
  simp only [Nat.max_def, Nat.min_def]
  repeat' split
  all_goals (try simp only [Nat.add_mul, Nat.one_mul]); omega

private theorem coarser_farther {low c high j D d e : Nat}
    (hpick : ∀ m, low ≤ m * 10 ^ j → m * 10 ^ j ≤ high → gap (D * 10 ^ j) c ≤ gap (m * 10 ^ j) c)
    (hje : j ≤ e) (hlo : low ≤ d * 10 ^ e) (hhi : d * 10 ^ e ≤ high) :
    gap (D * 10 ^ j) c ≤ gap (d * 10 ^ e) c := by
  have hsplit : d * 10 ^ e = d * 10 ^ (e - j) * 10 ^ j := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  rw [hsplit] at hlo hhi ⊢
  exact hpick _ hlo hhi

/-- A decimal `d * 10 ^ e` on a finer grid, cut in `10 ^ g`, with no more digits than `D`, is
under a power of ten that is one of `pick`'s candidates, `10 ^ j` itself when the centre is
under it. -/
private theorem finer_farther {L H par c j D d e g n : Nat}
    (hmax : ∀ m, 0 < m → L + par ≤ m * 10 ^ (j + 1) → H - par < m * 10 ^ (j + 1))
    (hpick : ∀ m, L + par ≤ m * 10 ^ j → m * 10 ^ j ≤ H - par →
      gap (D * 10 ^ j) c ≤ gap (m * 10 ^ j) c)
    (hhigh : D * 10 ^ j ≤ H - par) (hL : 0 < L) (hpar : par ≤ 1)
    (hlo : L * 10 ^ g + par ≤ d * 10 ^ e) (hd : d < 10 ^ n) (hn : 10 ^ n ≤ 10 * D)
    (hej : e < j + g)
    (hsmall : c < 10 ^ j → 10 ^ j ≤ H → 10 * L ≤ 9 * 10 ^ j → 19 * 10 ^ j ≤ 20 * c) :
    gap (D * 10 ^ j) c * 10 ^ g ≤ gap (d * 10 ^ e) (c * 10 ^ g) := by
  have hg : 0 < 10 ^ g := Nat.pow_pos (by decide)
  have he : 0 < 10 ^ e := Nat.pow_pos (by decide)
  have hLg := Nat.mul_pos hL hg
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hd; subst hd; omega
    · omega⟩
  have hD : 10 ^ n ≤ D := by rw [Nat.pow_succ] at hn; omega
  have hT : 10 ^ n * 10 ^ j ≤ D * 10 ^ j := Nat.mul_le_mul_right _ hD
  have hV : d * 10 ^ e < 10 ^ n * 10 ^ j * 10 ^ g := by
    calc d * 10 ^ e < 10 ^ (n + 1) * 10 ^ e := Nat.mul_lt_mul_of_pos_right hd he
      _ = 10 ^ (n + 1 + e) := (Nat.pow_add ..).symm
      _ ≤ 10 ^ (n + j + g) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 10 ^ n * 10 ^ j * 10 ^ g := by rw [Nat.pow_add, Nat.pow_add]
  have hlow : L < 10 ^ n * 10 ^ j := Nat.lt_of_mul_lt_mul_right (a := 10 ^ g) (by omega)
  have hnear := hpick (10 ^ n) (by omega) (by omega)
  have hscale : gap (D * 10 ^ j * 10 ^ g) (c * 10 ^ g)
      ≤ gap (10 ^ n * 10 ^ j * 10 ^ g) (c * 10 ^ g) := by
    rw [gap_mul, gap_mul]; exact Nat.mul_le_mul_right _ hnear
  rw [← gap_mul]
  rcases Nat.lt_or_ge c (10 ^ n * 10 ^ j) with hc | hc
  · obtain rfl : n = 0 := by
      apply Classical.byContradiction
      intro hne
      have := hmax (10 ^ (n - 1)) (Nat.pow_pos (by decide)) (by
        rw [← Nat.pow_add, show n - 1 + (j + 1) = n + j by omega, Nat.pow_add]; omega)
      rw [← Nat.pow_add, show n - 1 + (j + 1) = n + j by omega, Nat.pow_add] at this
      omega
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one] at *
    have hten : 10 * (d * 10 ^ e) ≤ 9 * (10 ^ j * 10 ^ g) := by
      calc 10 * (d * 10 ^ e) ≤ 10 * (9 * 10 ^ e) :=
          Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (by omega))
        _ = 9 * 10 ^ (e + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 9 * 10 ^ (j + g) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 9 * (10 ^ j * 10 ^ g) := by rw [Nat.pow_add]
    have hL9 : 10 * L ≤ 9 * 10 ^ j := by
      refine Nat.le_of_mul_le_mul_right (c := 10 ^ g) ?_ hg
      rw [Nat.mul_assoc, Nat.mul_assoc]
      omega
    have := Nat.mul_le_mul_right (10 ^ g) (hsmall hc (by omega) hL9)
    have hcg := Nat.mul_lt_mul_of_pos_right hc hg
    rw [Nat.mul_assoc, Nat.mul_assoc] at this
    unfold gap at *
    omega
  · have hcg := Nat.mul_le_mul_right (10 ^ g) hc
    unfold gap at *
    omega

set_option exponentiation.threshold 1076 in
/-- `4 * 5 ^ 1076` is the smallest magnitude, `4.94e-324`, in units of `10 ^ -1076`. -/
private theorem smallest_bounds : 10 ^ 752 < 4 * 5 ^ 1076 ∧ 38 * 5 ^ 1076 < 10 ^ 754
    ∧ 8 * 5 ^ 1076 < 10 ^ 753 ∧ 10 ^ 753 ≤ 9 * 5 ^ 1076 ∧ 19 * 10 ^ 753 ≤ 160 * 5 ^ 1076 := by
  decide

set_option exponentiation.threshold 1076 in
private theorem quarter_subnormal {b : Nat} (h : shift b = 0) : quarter b = 5 ^ 1076 := by
  simp [quarter, h]

set_option exponentiation.threshold 1076 in
/-- A power of ten above the centre, with a decimal of one digit under it in the interval: the
magnitude is 2, `1e-323`, and the power of ten is the nearer. -/
private theorem small_centre {b j : Nat} (hb : 0 < b)
    (hc : 4 * significand b * quarter b < 10 ^ j)
    (hhigh : 10 ^ j ≤ (4 * significand b + 2) * quarter b)
    (hlow : 10 * (lowQuarters b * quarter b) ≤ 9 * 10 ^ j) :
    19 * 10 ^ j ≤ 20 * (4 * significand b * quarter b) := by
  have hq := quarter_pos b
  have hlq : 4 * significand b ≤ lowQuarters b + 2 := by unfold lowQuarters; split <;> omega
  have hsig : significand b ≤ 9 := by
    have : 10 * lowQuarters b * quarter b ≤ 9 * (4 * significand b + 2) * quarter b := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; omega
    have := Nat.le_of_mul_le_mul_right this hq
    omega
  have hshift : shift b = 0 := by unfold significand shift at *; omega
  have hpos := significand_pos hb
  have a1 : 4 ≤ 4 * significand b := by omega
  have a2 : 4 * significand b + 2 ≤ 38 := by omega
  have hquarter := quarter_subnormal hshift
  rw [hquarter] at hc hhigh hlow ⊢
  obtain ⟨f0, f1, f2, f3, f4⟩ := smallest_bounds
  generalize 5 ^ 1076 = q at *
  have h1 := Nat.mul_le_mul_right q a1
  have h2 := Nat.mul_le_mul_right q a2
  have hj : j = 753 := Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (a := 10) (by decide)).mp
      (Nat.lt_of_le_of_lt (Nat.le_trans hhigh h2) f1)))
    ((Nat.pow_lt_pow_iff_right (a := 10) (by decide)).mp
      (Nat.lt_trans (Nat.lt_of_lt_of_le f0 h1) hc))
  subst hj
  clear f0 f1 h1 h2
  generalize 10 ^ 753 = t at *
  have h3 : 4 * significand b < 9 := Nat.lt_of_mul_lt_mul_right (a := q) (by omega)
  have h4 : 8 < 4 * significand b + 2 := Nat.lt_of_mul_lt_mul_right (a := q) (by omega)
  obtain h5 : significand b = 2 := by omega
  rw [h5]
  omega

private theorem distance_eq {b d e g : Nat} {k : Int} (he : (e : Int) = k + (1076 - shift b : Nat) + g) :
    distance b d k * (10 ^ g * 10 ^ (1076 - shift b))
      = gap (d * 10 ^ e) (4 * significand b * quarter b * 10 ^ g) * (one * 10 ^ (-k).toNat) := by
  have hpow : 10 ^ k.toNat * (10 ^ g * 10 ^ (1076 - shift b)) = 10 ^ e * 10 ^ (-k).toNat := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hq := quarter_eq b
  rw [distance, scaled]
  generalize one = o at *
  have hd : d * 10 ^ k.toNat * o * (10 ^ g * 10 ^ (1076 - shift b))
      = d * 10 ^ e * (o * 10 ^ (-k).toNat) := by
    calc d * 10 ^ k.toNat * o * (10 ^ g * 10 ^ (1076 - shift b))
        = d * (10 ^ k.toNat * (10 ^ g * 10 ^ (1076 - shift b))) * o := by ac_rfl
      _ = d * 10 ^ e * (o * 10 ^ (-k).toNat) := by rw [hpow]; ac_rfl
  have hb : significand b * 2 ^ shift b * 10 ^ (-k).toNat * (10 ^ g * 10 ^ (1076 - shift b))
      = 4 * significand b * quarter b * 10 ^ g * (o * 10 ^ (-k).toNat) := by
    calc significand b * 2 ^ shift b * 10 ^ (-k).toNat * (10 ^ g * 10 ^ (1076 - shift b))
        = significand b * (2 ^ shift b * 10 ^ (1076 - shift b)) * 10 ^ (-k).toNat * 10 ^ g := by
          ac_rfl
      _ = 4 * significand b * quarter b * 10 ^ g * (o * 10 ^ (-k).toNat) := by
          rw [hq, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  rw [← gap_mul, ← gap_mul, hd, hb]

/-- No decimal that reads as `b` with no more digits than `shortest b`'s is nearer `b`. -/
theorem shortest_nearest {b d n : Nat} {k : Int} (hb : 0 < b) (hfinite : b < infinity)
    (h : ofDecimal d k = b) (hd : d < 10 ^ n) (hn : 10 ^ n ≤ 10 * (shortest b).1) :
    distance b (shortest b).1 (shortest b).2 * 10 ^ (-k).toNat
      ≤ distance b d k * 10 ^ (-(shortest b).2).toNat := by
  obtain ⟨-, hhigh⟩ := pick_bounds (centre := (interval b).2.1) (trim_reaches (start_reaches hb))
  have hmax := fun m hm => trim_maximal (low := (interval b).1) (high := (interval b).2.2)
    (j := start b) (m := m) hm
  have hpick := fun m => pick_nearest (low := (interval b).1) (centre := (interval b).2.1)
    (high := (interval b).2.2) (j := trim (interval b).1 (interval b).2.2 (start b)) (m := m)
  obtain ⟨hlo, hhi⟩ := interval_of_nearest (g := (-(k + (1076 - shift b : Nat))).toNat)
    (e := (k + (1076 - shift b : Nat)).toNat) hb (by omega) (nearest_of_ofDecimal hfinite h)
  have htheirs := distance_eq (b := b) (d := d) (k := k)
    (g := (-(k + (1076 - shift b : Nat))).toNat) (e := (k + (1076 - shift b : Nat)).toNat) (by omega)
  have hours := distance_eq (b := b) (d := (shortest b).1) (k := (shortest b).2) (g := 0)
    (e := trim (interval b).1 (interval b).2.2 (start b)) (by unfold shortest; simp)
  have hL : 0 < lowQuarters b * quarter b :=
    Nat.mul_pos (by have := lowQuarters_bounds hb; omega) (quarter_pos b)
  have hsmall := fun j => small_centre (b := b) (j := j) hb
  generalize one = o at *
  generalize distance b d k = theirs at *
  generalize distance b (shortest b).1 (shortest b).2 = ours at *
  generalize (shortest b).2 = K at *
  revert hn hours
  unfold shortest
  dsimp only
  simp only [interval] at hhigh hmax hpick ⊢
  generalize trim (lowQuarters b * quarter b + b % 2) ((4 * significand b + 2) * quarter b - b % 2)
    (start b) = j at *
  generalize pick (lowQuarters b * quarter b + b % 2) (4 * significand b * quarter b)
    ((4 * significand b + 2) * quarter b - b % 2) j = D at *
  intro hn hours
  generalize hg : (-(k + (1076 - shift b : Nat))).toNat = g at *
  generalize he : (k + (1076 - shift b : Nat)).toNat = e at *
  have hcore : gap (D * 10 ^ j) (4 * significand b * quarter b) * 10 ^ g
      ≤ gap (d * 10 ^ e) (4 * significand b * quarter b * 10 ^ g) := by
    rcases Nat.lt_or_ge e (j + g) with hej | hej
    · exact finer_farther (L := lowQuarters b * quarter b) (H := (4 * significand b + 2) * quarter b)
        (par := b % 2) (c := 4 * significand b * quarter b) hmax hpick hhigh hL
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hlo hd hn hej (hsmall j)
    · obtain rfl : g = 0 := by omega
      simp only [Nat.pow_zero, Nat.mul_one] at hlo hhi ⊢
      exact coarser_farther (low := lowQuarters b * quarter b + b % 2)
        (high := (4 * significand b + 2) * quarter b - b % 2) hpick (Nat.le_of_add_right_le hej) hlo
        (Nat.le_sub_of_add_le hhi)
  simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at hours
  refine Nat.le_of_mul_le_mul_right (c := 10 ^ g * 10 ^ (1076 - shift b)) ?_
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  calc ours * 10 ^ (-k).toNat * (10 ^ g * 10 ^ (1076 - shift b))
      = ours * 10 ^ (1076 - shift b) * (10 ^ (-k).toNat * 10 ^ g) := by ac_rfl
    _ = gap (D * 10 ^ j) (4 * significand b * quarter b) * 10 ^ g
        * (o * 10 ^ (-k).toNat * 10 ^ (-K).toNat) := by rw [hours]; ac_rfl
    _ ≤ gap (d * 10 ^ e) (4 * significand b * quarter b * 10 ^ g)
        * (o * 10 ^ (-k).toNat * 10 ^ (-K).toNat) := Nat.mul_le_mul_right _ hcore
    _ = theirs * (10 ^ g * 10 ^ (1076 - shift b)) * 10 ^ (-K).toNat := by rw [htheirs]; ac_rfl
    _ = theirs * 10 ^ (-K).toNat * (10 ^ g * 10 ^ (1076 - shift b)) := by ac_rfl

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

theorem digit_of_ofChars? {cs : List Char} {n : Nat} (h : Digits.ofChars? 10 cs = some n) :
    ∀ c ∈ cs, digit c = true := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    simp only [Digits.ofChars?, Digits.values?, Option.bind_eq_bind, pure, Option.map_eq_some_iff,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ⟨v, hv, vs, hvs, rfl⟩, -⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold Digits.value? at hv
      split at hv
      · rename_i hlt
        have : x.toNat = x.val.toNat := rfl
        simp only [digit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le]
        unfold Digits.valueOf at hlt
        constructor <;> (repeat' split at hlt) <;> simp <;> omega
      · cases hv
    · exact ih (n := Digits.join 10 vs) (by simp [Digits.ofChars?, hvs]) x hx

theorem span_digits {ds tail : List Char} (hds : ∀ c ∈ ds, digit c = true)
    (ht : ∀ c, tail.head? = some c → digit c = false) :
    (ds ++ tail).takeWhile digit = ds ∧ (ds ++ tail).dropWhile digit = tail := by
  rw [List.takeWhile_append_of_pos hds, List.dropWhile_append_of_pos hds]
  match tail, ht with
  | [], _ => simp
  | c :: rest, ht => simp [ht c rfl]

theorem parseDecimal_whole {whole tail : List Char} (hw : ∀ c ∈ whole, digit c = true)
    (ht : ∀ c, tail.head? = some c → digit c = false ∧ c ≠ '.') :
    parseDecimal (whole ++ tail) = if whole = [] then none
      else (parseExponent tail).bind fun e => (Digits.ofChars? 10 whole).map fun d => (d, e) := by
  obtain ⟨htake, hdrop⟩ := span_digits hw fun c hc => (ht c hc).1
  have hpoint : tail.head? ≠ some '.' := fun h => (ht _ h).2 rfl
  simp [parseDecimal, htake, hdrop, hpoint]

theorem parseDecimal_pointed {whole fraction tail : List Char} (hw : ∀ c ∈ whole, digit c = true)
    (hf : ∀ c ∈ fraction, digit c = true) (ht : ∀ c, tail.head? = some c → digit c = false) :
    parseDecimal (whole ++ '.' :: (fraction ++ tail)) = if whole ++ fraction = [] then none
      else (parseExponent tail).bind fun e =>
        (Digits.ofChars? 10 (whole ++ fraction)).map fun d => (d, e - fraction.length) := by
  obtain ⟨htake, hdrop⟩ := span_digits (tail := '.' :: (fraction ++ tail)) hw
    (by simp; decide)
  obtain ⟨htake', hdrop'⟩ := span_digits hf ht
  simp [parseDecimal, htake, hdrop, htake', hdrop']

theorem parseDecimal_layout {whole fraction tail : List Char} (hw : ∀ c ∈ whole, digit c = true)
    (hf : ∀ c ∈ fraction, digit c = true) (hne : whole ≠ [])
    (ht : tail = [] ∨ tail.head? = some 'e') :
    parseDecimal (layout whole fraction tail) = (parseExponent tail).bind fun e =>
      (Digits.ofChars? 10 (whole ++ fraction)).map fun d => (d, e - fraction.length) := by
  have hstop : ∀ c, tail.head? = some c → digit c = false ∧ c ≠ '.' := by
    rcases ht with rfl | ht
    · simp
    · intro c hc
      obtain rfl : 'e' = c := by simpa [ht] using hc
      decide
  unfold layout
  by_cases hfrac : fraction = []
  · subst hfrac
    simp [parseDecimal_whole hw hstop, hne]
  · simp only [hfrac, ite_false, List.append_assoc, List.cons_append]
    rw [parseDecimal_pointed hw hf fun c hc => (hstop c hc).1]
    simp [hne]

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

theorem ofDecimal_zero (k : Int) : ofDecimal 0 k = 0 := by
  have hq : 0 < 10 ^ (-k).toNat := Nat.pow_pos (by decide)
  have hn : Nearest 0 (10 ^ (-k).toNat) 0 := by
    refine ⟨?_, Nat.zero_le _, fun h => by omega⟩
    simp [lowMid, scaled_of_lt (show 0 < 2 ^ 53 by decide)]
  rw [ofDecimal, Nat.zero_mul, Nat.zero_mul, nearest_unique hq hn]
  exact Nat.min_eq_right (Nat.zero_le _)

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
    refine ⟨0, 0, ?_, ofDecimal_zero 0⟩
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

/-! ### The texts `parse` reads -/

/-- A sign or none, and whether it is a minus. -/
inductive Sign : List Char → Bool → Prop
  | none : Sign [] false
  | plus : Sign ['+'] false
  | minus : Sign ['-'] true

/-- An exponent's text and the power of ten it names: none, or `e` or `E`, a sign or none, and
digits. -/
inductive Exponent : List Char → Int → Prop
  | none : Exponent [] 0
  | written {mark : Char} {sign ds : List Char} {negative : Bool} {n : Nat} :
    mark = 'e' ∨ mark = 'E' → Sign sign negative → ds ≠ [] → Digits.ofChars? 10 ds = some n →
    Exponent (mark :: (sign ++ ds)) (if negative then -n else n)

/-- A decimal's text, its digits as one number, and the power of ten that number is multiplied
by: digits, with a point before, among or after them or none, and an exponent. -/
inductive Decimal : List Char → Nat → Int → Prop
  | whole {ds tail : List Char} {n : Nat} {e : Int} :
    ds ≠ [] → Digits.ofChars? 10 ds = some n → Exponent tail e → Decimal (ds ++ tail) n e
  | pointed {whole fraction tail : List Char} {n : Nat} {e : Int} :
    whole ++ fraction ≠ [] → Digits.ofChars? 10 (whole ++ fraction) = some n → Exponent tail e →
    Decimal (whole ++ '.' :: (fraction ++ tail)) n (e - fraction.length)

/-- A text without its sign, and the magnitude nearest the number it writes. -/
inductive Magnitude : List Char → Nat → Prop
  | infinity : Magnitude "Inf".toList infinity
  | decimal {cs : List Char} {d : Nat} {k : Int} : Decimal cs d k → Magnitude cs (ofDecimal d k)

/-- A text and the bits it is read as. -/
inductive Text : List Char → UInt64 → Prop
  | nan : Text "NaN".toList nan
  | signed {sign cs : List Char} {negative : Bool} {b : Nat} : Sign sign negative → Magnitude cs b →
    Text (sign ++ cs) (if negative then 2 ^ 63 + b else b).toUInt64

theorem head_of_exponent {tail : List Char} {e : Int} (h : Exponent tail e) :
    ∀ c, tail.head? = some c → digit c = false ∧ c ≠ '.' := by
  cases h with
  | none => simp
  | written hmark =>
    intro c hc
    obtain rfl : _ = c := by simpa using hc
    rcases hmark with rfl | rfl <;> decide

/-- An exponent as `parseExponent` reads it, no farther from zero than `exponentBound`. -/
private def clip (e : Int) : Int := max (-(exponentBound : Int)) (min e exponentBound)

private theorem parseExponent_of_exponent {tail : List Char} {e : Int} (h : Exponent tail e) :
    parseExponent tail = some (clip e) := by
  cases h with
  | none => simp [parseExponent, clip, exponentBound, maxBytes]; omega
  | written hmark hsign hne hds =>
    rename_i mark sign ds negative n
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc := digit_of_ofChars? hds c (by simp)
    have hminus : c ≠ '-' := by rintro rfl; revert hc; decide
    have hplus : c ≠ '+' := by rintro rfl; revert hc; decide
    cases hsign <;> simp [parseExponent, hmark, hds, hminus, hplus, clip] <;> omega

private theorem exponent_of_parseExponent {tail : List Char} {c : Int} (h : parseExponent tail = some c) :
    ∃ e, Exponent tail e ∧ c = clip e := by
  match tail, h with
  | [], h =>
    obtain rfl : 0 = c := by simpa [parseExponent] using h
    exact ⟨0, .none, by simp [clip, exponentBound, maxBytes]; omega⟩
  | [mark], h => simp [parseExponent] at h
  | mark :: s :: ds, h =>
    by_cases hminus : s = '-'
    · subst hminus
      simp [parseExponent] at h
      obtain ⟨hmark, hne, n, hn, rfl⟩ := h
      exact ⟨-n, by simpa using Exponent.written hmark .minus hne hn, by unfold clip; omega⟩
    · by_cases hplus : s = '+'
      · subst hplus
        simp [parseExponent] at h
        obtain ⟨hmark, hne, n, hn, rfl⟩ := h
        exact ⟨n, by simpa using Exponent.written hmark .plus hne hn, by unfold clip; omega⟩
      · simp [parseExponent, hminus, hplus] at h
        obtain ⟨hmark, n, hn, rfl⟩ := h
        exact ⟨n, by simpa using Exponent.written hmark .none (by simp) hn, by unfold clip; omega⟩

theorem split_decimal (cs : List Char) :
    (∃ whole tail, cs = whole ++ tail ∧ (∀ c ∈ whole, digit c = true)
        ∧ ∀ c, tail.head? = some c → digit c = false ∧ c ≠ '.')
      ∨ ∃ whole fraction tail, cs = whole ++ '.' :: (fraction ++ tail)
        ∧ (∀ c ∈ whole, digit c = true) ∧ (∀ c ∈ fraction, digit c = true)
        ∧ ∀ c, tail.head? = some c → digit c = false := by
  have hstop : ∀ (l : List Char) c, (l.dropWhile digit).head? = some c → digit c = false :=
    fun l c hc => by simpa [hc] using List.head?_dropWhile_not digit l
  have htake : ∀ (l : List Char), ∀ c ∈ l.takeWhile digit, digit c = true :=
    fun l => List.all_eq_true.mp List.all_takeWhile
  by_cases hpoint : (cs.dropWhile digit).head? = some '.'
  · obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hpoint
    exact .inr ⟨cs.takeWhile digit, rest.takeWhile digit, rest.dropWhile digit,
      by rw [List.takeWhile_append_dropWhile, ← hrest, List.takeWhile_append_dropWhile],
      htake cs, htake rest, hstop rest⟩
  · exact .inl ⟨cs.takeWhile digit, cs.dropWhile digit, List.takeWhile_append_dropWhile.symm,
      htake cs, fun c hc => ⟨hstop cs c hc, fun h => hpoint (h ▸ hc)⟩⟩

private theorem parseDecimal_of_decimal {cs : List Char} {d : Nat} {k : Int} (h : Decimal cs d k) :
    ∃ (e : Int) (f n : Nat), k = e - f ∧ parseDecimal cs = some (d, clip e - f) ∧ d < 10 ^ n
      ∧ f ≤ n ∧ n ≤ cs.length := by
  cases h with
  | whole hne hds hexp =>
    rename_i ds tail
    refine ⟨k, 0, ds.length, by simp, ?_, Digits.ofChars?_lt hds, by omega, by simp⟩
    rw [parseDecimal_whole (digit_of_ofChars? hds) (head_of_exponent hexp)]
    simp [hne, parseExponent_of_exponent hexp, hds]
  | pointed hne hds hexp =>
    rename_i whole fraction tail e
    have hdigit := digit_of_ofChars? hds
    refine ⟨e, fraction.length, (whole ++ fraction).length, rfl, ?_, Digits.ofChars?_lt hds,
      by simp, by simp; omega⟩
    rw [parseDecimal_pointed (fun c hc => hdigit c (by simp [hc])) (fun c hc => hdigit c (by simp [hc]))
      fun c hc => (head_of_exponent hexp c hc).1]
    simp only [hne, ite_false, parseExponent_of_exponent hexp, hds, Option.bind_some, Option.map_some]

private theorem decimal_of_parseDecimal {cs : List Char} {d : Nat} {k : Int}
    (h : parseDecimal cs = some (d, k)) :
    ∃ (e : Int) (f n : Nat), Decimal cs d (e - f) ∧ k = clip e - f ∧ d < 10 ^ n ∧ f ≤ n
      ∧ n ≤ cs.length := by
  rcases split_decimal cs with ⟨whole, tail, rfl, hw, ht⟩ | ⟨whole, fraction, tail, rfl, hw, hf, ht⟩
  · rw [parseDecimal_whole hw ht] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c, hc, d', hd, rfl, rfl⟩ := h
      obtain ⟨e, hexp, rfl⟩ := exponent_of_parseExponent hc
      exact ⟨e, 0, whole.length, by simpa using Decimal.whole hne hd hexp, by simp,
        Digits.ofChars?_lt hd, by omega, by simp⟩
  · rw [parseDecimal_pointed hw hf ht] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c, hc, d', hd, rfl, rfl⟩ := h
      obtain ⟨e, hexp, rfl⟩ := exponent_of_parseExponent hc
      exact ⟨e, fraction.length, (whole ++ fraction).length, Decimal.pointed hne hd hexp, rfl,
        Digits.ofChars?_lt hd, by simp, by simp; omega⟩

/-! ### An exponent past `exponentBound` -/

set_option exponentiation.threshold 2100 in
private theorem scaled_infinity : scaled infinity ≤ 10 ^ 1024 * one := by decide

set_option exponentiation.threshold 1076 in
theorem ofDecimal_large {d : Nat} {k : Int} (hd : 0 < d) (hk : 1024 ≤ k) :
    ofDecimal d k = infinity := by
  have hq : (-k).toNat = 0 := by omega
  have hbig : scaled infinity ≤ d * 10 ^ k.toNat * one :=
    calc scaled infinity ≤ 10 ^ 1024 * one := scaled_infinity
      _ ≤ 10 ^ k.toNat * one := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ d * 10 ^ k.toNat * one := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hd)
  unfold ofDecimal nearest
  rw [hq, Nat.pow_zero, Nat.div_one]
  dsimp only
  generalize d * 10 ^ k.toNat * one = p at *
  have hhigh := (floor_spec p).2
  have hfloor : infinity ≤ floor p := by
    apply Nat.le_of_not_lt
    intro hlt
    have := scaled_le (show floor p + 1 ≤ infinity from hlt)
    omega
  split <;> omega

set_option exponentiation.threshold 1076 in
private theorem two_one_le : 2 * one ≤ 10 ^ 324 := by decide

set_option exponentiation.threshold 1076 in
theorem ofDecimal_small {d n : Nat} {k : Int} (hd : d < 10 ^ n) (hk : k + n + 324 ≤ 0) :
    ofDecimal d k = 0 := by
  have hk0 : k.toNat = 0 := by omega
  have hq : 0 < 10 ^ (-k).toNat := Nat.pow_pos (by decide)
  have htwo := two_one_le
  unfold ofDecimal
  generalize one = o at *
  have hhalf : 2 * (d * 10 ^ k.toNat * o) ≤ 10 ^ (-k).toNat :=
    calc 2 * (d * 10 ^ k.toNat * o) = d * (2 * o) := by rw [hk0, Nat.pow_zero]; ac_rfl
      _ ≤ 10 ^ n * 10 ^ 324 := Nat.mul_le_mul (Nat.le_of_lt hd) htwo
      _ = 10 ^ (n + 324) := (Nat.pow_add ..).symm
      _ ≤ 10 ^ (-k).toNat := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : Nearest (d * 10 ^ k.toNat * o) (10 ^ (-k).toNat) 0 := by
    refine ⟨?_, ?_, fun h => by omega⟩
    · simp [lowMid, scaled_of_lt (show 0 < 2 ^ 53 by decide)]
    · simpa [highMid, scaled_of_lt (show 0 < 2 ^ 53 by decide),
        scaled_of_lt (show 1 < 2 ^ 53 by decide)] using hhalf
  rw [nearest_unique hq hn]
  exact Nat.min_eq_right (Nat.zero_le _)

/-- `parseExponent`'s clip changes nothing: with the digits of a text of `maxBytes` bytes, a
decimal is zero or an infinity from the bound on. -/
private theorem ofDecimal_clip {d n f : Nat} {e : Int} (hd : d < 10 ^ n) (hf : f ≤ n)
    (hn : n ≤ maxBytes) : ofDecimal d (clip e - f) = ofDecimal d (e - f) := by
  unfold clip exponentBound maxBytes at *
  by_cases hlow : e < -8192
  · rw [ofDecimal_small hd (by omega), ofDecimal_small hd (by omega)]
  · by_cases hhigh : e ≤ 8192
    · congr 1
      omega
    · rcases Nat.eq_zero_or_pos d with rfl | hpos
      · rw [ofDecimal_zero, ofDecimal_zero]
      · rw [ofDecimal_large hpos (by omega), ofDecimal_large hpos (by omega)]

/-- `ofDecimal` gives the nearest magnitude, and infinity from the midpoint above the largest
finite one on. -/
theorem ofDecimal_iff {d b : Nat} {k : Int} :
    ofDecimal d k = b ↔
      (b < infinity ∧ Nearest (d * 10 ^ k.toNat * one) (10 ^ (-k).toNat) b)
        ∨ (b = infinity ∧ lowMid infinity * 10 ^ (-k).toNat ≤ 2 * (d * 10 ^ k.toNat * one)) := by
  have hq : 0 < 10 ^ (-k).toNat := Nat.pow_pos (by decide)
  have hspec := nearest_spec (p := d * 10 ^ k.toNat * one) hq
  have hunique := fun b => nearest_unique (p := d * 10 ^ k.toNat * one) (b := b) hq
  unfold ofDecimal
  generalize d * 10 ^ k.toNat * one = p at *
  generalize 10 ^ (-k).toNat = q at *
  generalize nearest p q = r at *
  have hpos : 0 < infinity := by decide
  have hodd : (infinity - 1) % 2 = 1 := by decide
  have hmid : lowMid infinity = highMid (infinity - 1) := lowMid_succ (infinity - 1)
  constructor
  · intro h
    rcases Nat.lt_or_ge r infinity with hlt | hge
    · obtain rfl : r = b := by omega
      exact .inl ⟨hlt, hspec⟩
    · exact .inr ⟨by omega, Nat.le_trans (Nat.mul_le_mul_right q
        (Nat.add_le_add (scaled_le (by omega)) (scaled_le hge))) hspec.low⟩
  · rintro (⟨hlt, hn⟩ | ⟨rfl, hpast⟩)
    · have := hunique b hn
      omega
    · refine Nat.min_eq_left (Nat.le_of_not_lt fun hlt => ?_)
      have hhigh := hspec.high
      rcases Nat.lt_or_ge r (infinity - 1) with hless | hge
      · have := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add (scaled_lt hless)
          (scaled_lt (show r + 1 < infinity - 1 + 1 by omega))) hq
        rw [hmid] at hpast
        unfold highMid at *
        omega
      · obtain rfl : r = infinity - 1 := by omega
        exact (hspec.tie hodd).2 (Nat.le_antisymm hhigh (hmid ▸ hpast))

/-! ### `parse` reads the grammar and nothing else -/

theorem head_of_magnitude {cs : List Char} {b : Nat} (h : Magnitude cs b) :
    ∃ c rest, cs = c :: rest ∧ (digit c = true ∨ c = '.' ∨ c = 'I') := by
  cases h with
  | infinity => exact ⟨'I', _, rfl, .inr (.inr rfl)⟩
  | decimal hdec =>
    obtain ⟨e, f, n, -, hparse, -⟩ := parseDecimal_of_decimal hdec
    obtain ⟨c, rest, hcs, hc⟩ := head_of_parseDecimal hparse
    exact ⟨c, rest, hcs, hc.elim .inl fun h => .inr (.inl h)⟩

theorem parseMagnitude_iff {cs : List Char} {b : Nat} (hlen : cs.length ≤ maxBytes) :
    parseMagnitude cs = some b ↔ Magnitude cs b := by
  constructor
  · intro h
    unfold parseMagnitude at h
    split at h
    · rename_i hinf
      cases h
      exact hinf ▸ .infinity
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨d, k⟩, hparse, rfl⟩ := h
      obtain ⟨e, f, n, hdec, rfl, hd, hf, hn⟩ := decimal_of_parseDecimal hparse
      rw [ofDecimal_clip hd hf (by omega)]
      exact .decimal hdec
  · intro h
    cases h with
    | infinity => rfl
    | decimal hdec =>
      obtain ⟨e, f, n, rfl, hparse, hd, hf, hn⟩ := parseDecimal_of_decimal hdec
      obtain ⟨c, rest, hcs, hc⟩ := head_of_parseDecimal hparse
      have hnot : cs ≠ ['I', 'n', 'f'] := by
        rintro rfl
        obtain rfl : 'I' = c := (List.cons.inj hcs).1
        revert hc
        decide
      simp [parseMagnitude, hnot, hparse, ofDecimal_clip hd hf (Nat.le_trans hn hlen)]

theorem parseChars_iff {cs : List Char} {x : UInt64} (hlen : cs.length ≤ maxBytes) :
    parseChars cs = some x ↔ Text cs x := by
  constructor
  · intro h
    unfold parseChars at h
    split at h
    · rename_i hnan
      cases h
      exact hnan ▸ .nan
    · split at h
      · rename_i hminus
        obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp hminus
        simp only [List.tail_cons, Option.map_eq_some_iff] at h
        obtain ⟨b, hb, rfl⟩ := h
        exact Text.signed .minus ((parseMagnitude_iff (by simp at hlen; omega)).mp hb)
      · split at h
        · rename_i hplus
          obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp hplus
          simp only [List.tail_cons, Option.map_eq_some_iff] at h
          obtain ⟨b, hb, rfl⟩ := h
          exact Text.signed .plus ((parseMagnitude_iff (by simp at hlen; omega)).mp hb)
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨b, hb, rfl⟩ := h
          exact Text.signed .none ((parseMagnitude_iff hlen).mp hb)
  · intro h
    cases h with
    | nan => rfl
    | signed hsign hmag =>
      cases hsign with
      | minus =>
        simp only [List.cons_append, List.nil_append, List.length_cons] at hlen ⊢
        rw [parseChars_minus, (parseMagnitude_iff (by omega)).mpr hmag]
        rfl
      | plus =>
        simp only [List.cons_append, List.nil_append, List.length_cons] at hlen ⊢
        rw [parseChars_plus, (parseMagnitude_iff (by omega)).mpr hmag]
        rfl
      | none =>
        obtain ⟨c, rest, rfl, hc⟩ := head_of_magnitude hmag
        have hnan : c ≠ 'N' := by rintro rfl; revert hc; decide
        have hminus : c ≠ '-' := by rintro rfl; revert hc; decide
        have hplus : c ≠ '+' := by rintro rfl; revert hc; decide
        rw [List.nil_append] at hlen ⊢
        simp [parseChars, hnan, hminus, hplus, (parseMagnitude_iff hlen).mpr hmag]

/-- `parse` reads a text of `maxBytes` bytes or fewer that is `NaN`, or a sign or none and then
`Inf` or a decimal, as the bits nearest the number written, and no other text. -/
theorem parse_iff {s : String} {x : UInt64} :
    parse s = some x ↔ s.utf8ByteSize ≤ maxBytes ∧ Text s.toList x := by
  have hlen : s.toList.length ≤ s.utf8ByteSize := by
    simpa using length_le_utf8ByteSize_ofList s.toList
  unfold parse
  split
  · rename_i hover
    simp only [reduceCtorEq, false_iff, not_and]
    omega
  · rename_i hfits
    rw [parseChars_iff (by omega)]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

end Lanes.Binary64
