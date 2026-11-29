/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
Varints as Go's `encoding/binary` writes and reads them (and Protocol Buffers): seven bits a
byte, least significant first, the high bit set on every byte but the last; a signed number
zigzag-encoded first, so that small magnitudes are short. At most ten bytes hold a 64-bit number.

`readU` reads as Go's `binary.Uvarint` does: it takes a longer spelling than needed, and refuses
a number past 64 bits or bytes that end before it does. What `encodeU` writes reads back
(`readU_encodeU`, `readS_encodeS`).
-/

@[expose] public section

namespace Lanes.Varint

/-- `n`, seven bits a byte. -/
def encodeNat (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: encodeNat (n / 128)
termination_by n
decreasing_by omega

/-- The number the bytes from the `i`-th of a varint spell, and how many bytes it takes. -/
def readNat (i : Nat) : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b :: rest =>
    if i = 10 then none
    else if b < 128 then (if i = 9 ∧ 1 < b then none else some (b.toNat, i + 1))
    else (readNat (i + 1) rest).map fun (v, n) => (b.toNat % 128 + 128 * v, n)

def encodeU (n : UInt64) : ByteArray := ⟨(encodeNat n.toNat).toArray⟩

/-- The number at `start` and the bytes it takes. -/
def readU (bytes : ByteArray) (start : Nat := 0) : Option (UInt64 × Nat) :=
  (readNat 0 (bytes.extract start (start + 10)).data.toList).map fun (v, n) => (v.toUInt64, n)

/-- Zigzag: `0, -1, 1, -2, …` as `0, 1, 2, 3, …`. -/
def zigzag (x : Int64) : UInt64 :=
  if 0 ≤ x.toInt then (2 * x.toInt.toNat).toUInt64 else (2 * (-x.toInt).toNat - 1).toUInt64

def unzigzag (u : UInt64) : Int64 :=
  if u.toNat % 2 = 0 then Int64.ofInt (u.toNat / 2 : Nat) else Int64.ofInt (-((u.toNat / 2 : Nat) : Int) - 1)

def encodeS (x : Int64) : ByteArray := encodeU (zigzag x)

def readS (bytes : ByteArray) (start : Nat := 0) : Option (Int64 × Nat) :=
  (readU bytes start).map fun (u, n) => (unzigzag u, n)

private theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- Read from the `i`-th byte, a number below `2 ^ (64 - 7 i)` reads back. -/
theorem readNat_encodeNat (n i : Nat) (hi : i ≤ 9) (hn : n < 2 ^ (64 - 7 * i))
    (rest : List UInt8) :
    readNat i (encodeNat n ++ rest) = some (n, i + (encodeNat n).length) := by
  rw [encodeNat]
  split
  · rename_i h
    have hb := toNat_toUInt8 (show n < 256 by omega)
    have h9 : ¬ (i = 9 ∧ 1 < n.toUInt8) := by
      rintro ⟨rfl, h1⟩
      have : 1 < n.toUInt8.toNat := h1
      simp at hn; omega
    simp only [List.cons_append, readNat, show i ≠ 10 by omega, ↓reduceIte,
      show n.toUInt8 < 128 from show n.toUInt8.toNat < 128 by omega, h9, hb]
    simp
  · rename_i h
    have hi8 : i ≤ 8 := by
      rcases Nat.lt_or_ge i 9 with h' | h'
      · omega
      · have : i = 9 := by omega
        subst this; simp at hn; omega
    have hpow : 2 ^ (64 - 7 * i) = 2 ^ (64 - 7 * (i + 1)) * 128 := by
      rw [show 64 - 7 * i = (64 - 7 * (i + 1)) + 7 by omega, Nat.pow_add]
    have hdiv : n / 128 < 2 ^ (64 - 7 * (i + 1)) :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (hpow ▸ hn)
    have hb := toNat_toUInt8 (show n % 128 + 128 < 256 by omega)
    simp only [List.cons_append, readNat, show i ≠ 10 by omega, ↓reduceIte,
      show ¬ (n % 128 + 128).toUInt8 < 128 from show ¬ (n % 128 + 128).toUInt8.toNat < 128 by omega,
      readNat_encodeNat (n / 128) (i + 1) (by omega) hdiv rest, Option.map_some, hb,
      List.length_cons]
    congr 2
    · omega
    · omega
termination_by n
decreasing_by omega

private theorem le_of_readNat {i : Nat} {bytes : List UInt8} {v k : Nat} (hi : i ≤ 10)
    (h : readNat i bytes = some (v, k)) : k ≤ 10 := by
  induction bytes generalizing i v with
  | nil => cases h
  | cons b rest ih =>
    simp only [readNat] at h
    split at h
    · cases h
    · rename_i h10
      split at h
      · split at h
        · cases h
        · cases h; omega
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨v', k'⟩, h', hk⟩ := h
        simp only [Prod.mk.injEq] at hk
        obtain ⟨-, rfl⟩ := hk
        exact ih (by omega) h'

theorem length_encodeNat_le {n : Nat} (hn : n < 2 ^ 64) : (encodeNat n).length ≤ 10 := by
  have := le_of_readNat (by omega) (readNat_encodeNat n 0 (by omega) hn [])
  omega

theorem size_encodeU_le (n : UInt64) : (encodeU n).size ≤ 10 := length_encodeNat_le n.toNat_lt

theorem readU_encodeU (n : UInt64) (rest : ByteArray) :
    readU (encodeU n ++ rest) = some (n, (encodeU n).size) := by
  have hl := length_encodeNat_le n.toNat_lt
  have hlist : ((encodeU n ++ rest).extract 0 10).data.toList
      = encodeNat n.toNat ++ (rest.data.toList.take (10 - (encodeNat n.toNat).length)) := by
    simp [encodeU, ByteArray.data_extract, ByteArray.data_append, List.take_of_length_le hl]
  simp only [readU, Nat.zero_add, hlist,
    readNat_encodeNat n.toNat 0 (by omega) (by simpa using n.toNat_lt), Option.map_some,
    UInt64.ofNat_toNat, Nat.zero_add]
  rfl

theorem unzigzag_zigzag (x : Int64) : unzigzag (zigzag x) = x := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  unfold zigzag unzigzag
  split
  · rename_i h
    have hlt : 2 * x.toInt.toNat < 2 ^ 64 := by omega
    have hu : (2 * x.toInt.toNat).toUInt64.toNat = 2 * x.toInt.toNat := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    rw [hu, ite_eq_left (by omega), show ((2 * x.toInt.toNat / 2 : Nat) : Int) = x.toInt by omega,
      Int64.ofInt_toInt]
  · rename_i h
    have hlt : 2 * (-x.toInt).toNat - 1 < 2 ^ 64 := by omega
    have hu : (2 * (-x.toInt).toNat - 1).toUInt64.toNat = 2 * (-x.toInt).toNat - 1 := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    rw [hu, ite_eq_right (by omega),
      show -(((2 * (-x.toInt).toNat - 1) / 2 : Nat) : Int) - 1 = x.toInt by omega, Int64.ofInt_toInt]

theorem readS_encodeS (x : Int64) (rest : ByteArray) :
    readS (encodeS x ++ rest) = some (x, (encodeS x).size) := by
  simp [readS, encodeS, readU_encodeU, unzigzag_zigzag]

end Lanes.Varint
