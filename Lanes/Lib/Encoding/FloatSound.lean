/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Float

/-!
What `Lanes.Binary64` is proved to do.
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

theorem shift_mono {a b : Nat} (h : a ≤ b) : shift a ≤ shift b := by
  unfold shift
  have := Nat.div_le_div_right (c := 2 ^ 52) h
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

theorem lt_of_scaled_lt {a b : Nat} (h : scaled a < scaled b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have := scaled_le hge; omega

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

theorem highMid_eq (b : Nat) : 2 * highMid b = (4 * significand b + 2) * 2 ^ shift b := by
  rw [highMid, scaled_succ, scaled, Nat.add_mul, Nat.mul_assoc]
  generalize significand b * 2 ^ shift b = x
  omega

theorem lowMid_eq {b : Nat} (h : 0 < b) :
    2 * lowMid b = (if significand b = 2 ^ 52 ∧ 0 < shift b then 4 * significand b - 1
      else 4 * significand b - 2) * 2 ^ shift b := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hsig := significand_pos h
  rw [lowMid, Nat.add_sub_cancel, scaled_succ]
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

/-! ### A decimal in `interval`'s units against the midpoints -/

private theorem le_iff_of_scaled {a b a' b' c k : Nat} (hc : 0 < c) (hk : 0 < k)
    (ha : c * a = a' * k) (hb : c * b = b' * k) : a ≤ b ↔ a' ≤ b' := by
  rw [← Nat.mul_le_mul_left_iff hc, ha, hb, Nat.mul_le_mul_right_iff hk]

set_option exponentiation.threshold 1076 in
theorem one_pos : 0 < one := Nat.two_pow_pos 1074

set_option exponentiation.threshold 1076 in
/-- `interval`'s unit: a quarter of the gap, `2 ^ (s - 1076)`, is `unit` of `10 ^ -(1076 - s)`. -/
theorem unit_eq (s : Nat) :
    2 ^ s * 10 ^ (1076 - s) = 2 ^ (s - 1076) * 5 ^ (1076 - s) * (2 * (2 * one)) := by
  rw [show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add,
    show s + (1076 - s) = s - 1076 + (1074 + 1 + 1) by omega, Nat.pow_add, Nat.pow_succ,
    Nat.pow_succ, one, Nat.mul_comm (2 ^ 1074 * 2) 2, Nat.mul_comm (2 ^ 1074) 2]
  exact Nat.mul_right_comm ..

private theorem ten_pow_split (j t : Nat) : 10 ^ j * 10 ^ (t - j) = 10 ^ t * 10 ^ (j - t) := by
  rw [← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

/-- A midpoint `X`, which is `x` quarters of a gap `T`, and a decimal `D * J` in units `U`, each
times the same number: `A`, `J`, `Q` and `R` are powers of ten, `W` and `V` of two. -/
private theorem cross {X x T U W V A J Q R D : Nat} (hX : 2 * X = x * T) (hU : T * A = U * W)
    (hW : W = 2 * (2 * V)) (hJ : J * Q = A * R) :
    2 * A * (X * Q) = x * U * (W * Q) ∧ 2 * A * (2 * (D * R * V)) = D * J * (W * Q) := by
  constructor
  · calc 2 * A * (X * Q) = 2 * X * A * Q := by ac_rfl
      _ = x * (T * A) * Q := by rw [hX]; ac_rfl
      _ = x * U * (W * Q) := by rw [hU]; ac_rfl
  · calc 2 * A * (2 * (D * R * V)) = D * (A * R) * (2 * (2 * V)) := by ac_rfl
      _ = D * (J * Q) * W := by rw [hJ, hW]
      _ = D * J * (W * Q) := by ac_rfl

/-- The exponent `shortest` gives a decimal of `10 ^ j` in `interval b`'s units. -/
def exponentOf (b j : Nat) : Int := (j : Int) - (1076 - shift b : Nat)

/-- A decimal in `interval b` rounds to `b`. -/
theorem nearest_of_interval {b d j : Nat} (hb : 0 < b) (hlow : (interval b).1 ≤ d * 10 ^ j)
    (hhigh : d * 10 ^ j ≤ (interval b).2.2) :
    Nearest (d * 10 ^ (exponentOf b j).toNat * one) (10 ^ (-exponentOf b j).toNat) b := by
  have hm := significand_pos hb
  have he : (exponentOf b j).toNat = j - (1076 - shift b) := by unfold exponentOf; omega
  have he' : (-exponentOf b j).toNat = 1076 - shift b - j := by unfold exponentOf; omega
  rw [he, he']
  have hc : 0 < 2 * 10 ^ (1076 - shift b) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hone := one_pos
  have hk : 0 < 2 * (2 * one) * 10 ^ (1076 - shift b - j) :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  obtain ⟨l1, l2⟩ := cross (D := d) (lowMid_eq hb) (unit_eq (shift b)) rfl
    (ten_pow_split j (1076 - shift b))
  obtain ⟨h1, h2⟩ := cross (D := d) (highMid_eq b) (unit_eq (shift b)) rfl
    (ten_pow_split j (1076 - shift b))
  have lowLe := le_iff_of_scaled hc hk l1 l2
  have lowGe := le_iff_of_scaled hc hk l2 l1
  have highLe := le_iff_of_scaled hc hk h2 h1
  have highGe := le_iff_of_scaled hc hk h1 h2
  have hpos : 0 < 2 ^ (shift b - 1076) * 5 ^ (1076 - shift b) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hunit := Nat.mul_le_mul_right (2 ^ (shift b - 1076) * 5 ^ (1076 - shift b))
    (show 1 ≤ 4 * significand b + 2 by omega)
  simp only [interval] at hlow hhigh
  generalize 2 ^ (shift b - 1076) * 5 ^ (1076 - shift b) = u at *
  generalize (if significand b = 2 ^ 52 ∧ 0 < shift b then 4 * significand b - 1
    else 4 * significand b - 2) = x at *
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

theorem start_le (s : Nat) : 10 ^ start s ≤ 2 ^ (s - 1076) * 5 ^ (1076 - s) := by
  unfold start
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  apply Nat.mul_le_mul
  · calc (10 ^ 3) ^ ((s - 1076) / 10) ≤ (2 ^ 10) ^ ((s - 1076) / 10) :=
        Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (10 * ((s - 1076) / 10)) := (Nat.pow_mul ..).symm
      _ ≤ 2 ^ (s - 1076) := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le ..)
  · calc (10 ^ 9) ^ ((1076 - s) / 13) ≤ (5 ^ 13) ^ ((1076 - s) / 13) :=
        Nat.pow_le_pow_left (by decide) _
      _ = 5 ^ (13 * ((1076 - s) / 13)) := (Nat.pow_mul ..).symm
      _ ≤ 5 ^ (1076 - s) := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le ..)

/-- `trim` starts at a power of ten with a multiple in the interval: the interval is wider. -/
theorem start_reaches {b : Nat} (hb : 0 < b) :
    ((interval b).1 + 10 ^ start (shift b) - 1) / 10 ^ start (shift b)
      ≤ (interval b).2.2 / 10 ^ start (shift b) := by
  have hm := significand_pos hb
  have hp : 0 < 10 ^ start (shift b) := Nat.pow_pos (by decide)
  have hstart := start_le (shift b)
  rw [Nat.le_div_iff_mul_le hp]
  refine Nat.le_trans (Nat.div_mul_le_self ..) ?_
  simp only [interval]
  have hwide : (if significand b = 2 ^ 52 ∧ 0 < shift b then 4 * significand b - 1
      else 4 * significand b - 2) + 3 ≤ 4 * significand b + 2 := by split <;> omega
  have := Nat.mul_le_mul_right (2 ^ (shift b - 1076) * 5 ^ (1076 - shift b)) hwide
  rw [Nat.add_mul] at this
  generalize 2 ^ (shift b - 1076) * 5 ^ (1076 - shift b) = u at *
  generalize (if significand b = 2 ^ 52 ∧ 0 < shift b then 4 * significand b - 1
    else 4 * significand b - 2) * u = x at *
  omega

/-- The decimal `shortest` gives for a finite magnitude other than zero rounds to it. -/
theorem ofDecimal_shortest {b : Nat} (hb : 0 < b) (hfinite : b < infinity) :
    ofDecimal (shortest b).1 (shortest b).2 = b := by
  have hreach := trim_reaches (start_reaches hb)
  obtain ⟨hlow, hhigh⟩ := pick_bounds (centre := (interval b).2.1) hreach
  have hq : 0 < 10 ^ (-exponentOf b (trim (interval b).1 (interval b).2.2 (start (shift b)))).toNat :=
    Nat.pow_pos (by decide)
  have := nearest_unique hq (nearest_of_interval hb hlow hhigh)
  unfold ofDecimal shortest
  dsimp only
  rw [show ((trim (interval b).1 (interval b).2.2 (start (shift b)) : Nat) : Int)
    - ((1076 - shift b : Nat) : Int) = exponentOf b (trim (interval b).1 (interval b).2.2
      (start (shift b))) from rfl, this]
  exact Nat.min_eq_right (Nat.le_of_lt hfinite)

end Lanes.Binary64
