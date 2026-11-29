/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
UTF-16 (RFC 2781, The Unicode Standard §3.9): a character below U+10000 is one code unit, one
above it a surrogate pair. `length` counts code units, as JavaScript's `String.length` and a
browser's `maxlength` do.

`decode units = some s ↔ encode s = units` (`decode_eq_some_iff`): `decode` reads back what
`encode` writes, and refuses a surrogate not in a pair, which Go's `unicode/utf16` reads as
U+FFFD (`oracles/README.md`).
-/

@[expose] public section

namespace Lanes.Utf16

def width (c : Char) : Nat := if c.toNat < 0x10000 then 1 else 2

def unitsOf (c : Char) : List UInt16 :=
  if c.toNat < 0x10000 then [c.toNat.toUInt16]
  else
    let m := c.toNat - 0x10000
    [(0xD800 + m / 0x400).toUInt16, (0xDC00 + m % 0x400).toUInt16]

def encodeList (chars : List Char) : List UInt16 := chars.flatMap unitsOf

def encode (s : String) : Array UInt16 := (encodeList s.toList).toArray

def length (s : String) : Nat := s.foldl (fun n c => n + width c) 0

def isHigh (u : UInt16) : Bool := 0xD800 ≤ u.toNat && u.toNat ≤ 0xDBFF
def isLow (u : UInt16) : Bool := 0xDC00 ≤ u.toNat && u.toNat ≤ 0xDFFF
def isSurrogate (u : UInt16) : Bool := 0xD800 ≤ u.toNat && u.toNat ≤ 0xDFFF

def pair (high low : UInt16) : Char :=
  Char.ofNat (0x10000 + (high.toNat - 0xD800) * 0x400 + (low.toNat - 0xDC00))

/-- `acc` holds what is read so far, last first. -/
def decodeLoop (acc : List Char) : List UInt16 → Option (List Char)
  | [] => some acc.reverse
  | [u] => if isSurrogate u then none else some (Char.ofNat u.toNat :: acc).reverse
  | u :: l :: rest =>
    if isHigh u && isLow l then decodeLoop (pair u l :: acc) rest
    else if isSurrogate u then none
    else decodeLoop (Char.ofNat u.toNat :: acc) (l :: rest)

def decodeList (units : List UInt16) : Option (List Char) := decodeLoop [] units

def decode (units : Array UInt16) : Option String := (decodeList units.toList).map String.ofList

private theorem toNat_ofNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat, UInt32.toNat_ofNatLT]

private theorem valid (c : Char) : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  exact this

private theorem toNat_toUInt16 {n : Nat} (h : n < 0x10000) : n.toUInt16.toNat = n := by
  simp [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 16 by omega)]

/-- A character as one unit: one below U+10000, which is not a surrogate. -/
private theorem decodeLoop_single {c : Char} (h : c.toNat < 0x10000) (acc : List Char)
    (rest : List UInt16) :
    decodeLoop acc (c.toNat.toUInt16 :: rest) = decodeLoop (c :: acc) rest := by
  have hu := toNat_toUInt16 h
  have hv := valid c
  have hs : isSurrogate c.toNat.toUInt16 = false := by simp [isSurrogate, hu]; omega
  have hh : isHigh c.toNat.toUInt16 = false := by simp [isHigh, hu]; omega
  have hc : Char.ofNat c.toNat.toUInt16.toNat = c := by rw [hu, Char.ofNat_toNat]
  cases rest with
  | nil => simp only [decodeLoop, hs, hc, Bool.false_eq_true, ↓reduceIte]
  | cons l rest => simp only [decodeLoop, hs, hh, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem decodeLoop_pair {c : Char} (h : ¬ c.toNat < 0x10000) (acc : List Char)
    (rest : List UInt16) :
    decodeLoop acc ((0xD800 + (c.toNat - 0x10000) / 0x400).toUInt16
      :: (0xDC00 + (c.toNat - 0x10000) % 0x400).toUInt16 :: rest) = decodeLoop (c :: acc) rest := by
  have hv := valid c
  have hm : (c.toNat - 0x10000) / 0x400 < 0x400 := by omega
  have hd : (c.toNat - 0x10000) % 0x400 < 0x400 := Nat.mod_lt _ (by decide)
  have h1 := toNat_toUInt16 (show 0xD800 + (c.toNat - 0x10000) / 0x400 < 0x10000 by omega)
  have h2 := toNat_toUInt16 (show 0xDC00 + (c.toNat - 0x10000) % 0x400 < 0x10000 by omega)
  have hp : pair (0xD800 + (c.toNat - 0x10000) / 0x400).toUInt16
      (0xDC00 + (c.toNat - 0x10000) % 0x400).toUInt16 = c := by
    rw [pair, h1, h2, show 0x10000 + (0xD800 + (c.toNat - 0x10000) / 0x400 - 0xD800) * 0x400
      + (0xDC00 + (c.toNat - 0x10000) % 0x400 - 0xDC00) = c.toNat by omega, Char.ofNat_toNat]
  have hl : (isHigh (0xD800 + (c.toNat - 0x10000) / 0x400).toUInt16
      && isLow (0xDC00 + (c.toNat - 0x10000) % 0x400).toUInt16) = true := by
    simp only [isHigh, isLow, h1, h2, Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [decodeLoop, ite_eq_left hl, hp]

theorem decodeLoop_encodeList (acc : List Char) (chars : List Char) (rest : List UInt16) :
    decodeLoop acc (encodeList chars ++ rest) = decodeLoop (chars.reverse ++ acc) rest := by
  induction chars generalizing acc with
  | nil => rfl
  | cons c chars ih =>
    simp only [encodeList, List.flatMap_cons, List.append_assoc, List.reverse_cons] at ih ⊢
    by_cases h : c.toNat < 0x10000
    · rw [show unitsOf c = [c.toNat.toUInt16] by simp only [unitsOf, h, ↓reduceIte],
        List.singleton_append, decodeLoop_single h, ih]; simp
    · rw [show unitsOf c = [(0xD800 + (c.toNat - 0x10000) / 0x400).toUInt16,
          (0xDC00 + (c.toNat - 0x10000) % 0x400).toUInt16] by simp only [unitsOf, h, ↓reduceIte],
        List.cons_append, List.cons_append, List.nil_append, decodeLoop_pair h, ih]; simp

theorem decodeList_encodeList (chars : List Char) : decodeList (encodeList chars) = some chars := by
  have := decodeLoop_encodeList [] chars []
  simp only [List.append_nil] at this
  rw [decodeList, this, decodeLoop]; simp

private theorem unitsOf_single {u : UInt16} (h : isSurrogate u = false) :
    unitsOf (Char.ofNat u.toNat) = [u] := by
  have hu := u.toNat_lt
  simp only [isSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at h
  have hc := toNat_ofNat (n := u.toNat) (by simp only [Nat.isValidChar]; omega)
  rw [unitsOf, hc, ite_eq_left (by omega)]
  simp [Nat.toUInt16, UInt16.ofNat_toNat]

private theorem unitsOf_pair {u l : UInt16} (h : (isHigh u && isLow l) = true) :
    unitsOf (pair u l) = [u, l] := by
  simp only [isHigh, isLow, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := toNat_ofNat (n := 0x10000 + (u.toNat - 0xD800) * 0x400 + (l.toNat - 0xDC00))
    (by simp only [Nat.isValidChar]; omega)
  rw [unitsOf, pair, hc, ite_eq_right (by omega)]
  have e1 : 0xD800 + (0x10000 + (u.toNat - 0xD800) * 0x400 + (l.toNat - 0xDC00) - 0x10000) / 0x400
      = u.toNat := by omega
  have e2 : 0xDC00 + (0x10000 + (u.toNat - 0xD800) * 0x400 + (l.toNat - 0xDC00) - 0x10000) % 0x400
      = l.toNat := by omega
  simp only [e1, e2, Nat.toUInt16, UInt16.ofNat_toNat]

theorem encodeList_of_decodeLoop {acc chars : List Char} {units : List UInt16}
    (h : decodeLoop acc units = some chars) :
    ∃ read, chars = acc.reverse ++ read ∧ encodeList read = units := by
  match units, h with
  | [], h => cases h; exact ⟨[], by simp, rfl⟩
  | [u], h =>
    simp only [decodeLoop] at h
    split at h
    · cases h
    · rename_i hs
      cases h
      exact ⟨[Char.ofNat u.toNat], by simp, by
        simp [encodeList, unitsOf_single (Bool.eq_false_iff.mpr hs)]⟩
  | u :: l :: rest, h =>
    simp only [decodeLoop] at h
    split at h
    · rename_i hp
      obtain ⟨read, rfl, hr⟩ := encodeList_of_decodeLoop h
      refine ⟨pair u l :: read, by simp, ?_⟩
      simp only [encodeList, List.flatMap_cons, unitsOf_pair hp] at hr ⊢
      rw [hr]; rfl
    · split at h
      · cases h
      · rename_i hs
        obtain ⟨read, rfl, hr⟩ := encodeList_of_decodeLoop h
        refine ⟨Char.ofNat u.toNat :: read, by simp, ?_⟩
        simp only [encodeList, List.flatMap_cons, unitsOf_single (Bool.eq_false_iff.mpr hs)] at hr ⊢
        rw [hr]; rfl

theorem decode_eq_some_iff (units : Array UInt16) (s : String) :
    decode units = some s ↔ encode s = units := by
  constructor
  · intro h
    simp only [decode, decodeList, Option.map_eq_some_iff] at h
    obtain ⟨chars, hd, rfl⟩ := h
    obtain ⟨read, rfl, hr⟩ := encodeList_of_decodeLoop hd
    simp [encode, hr]
  · rintro rfl
    simp [decode, encode, decodeList_encodeList]

theorem decode_encode (s : String) : decode (encode s) = some s := (decode_eq_some_iff _ s).mpr rfl

theorem length_unitsOf (c : Char) : (unitsOf c).length = width c := by
  unfold unitsOf width; split <;> rfl

theorem length_eq_size (s : String) : length s = (encode s).size := by
  rw [length, String.foldl_eq_foldl_toList, encode, List.size_toArray, encodeList]
  suffices ∀ (n : Nat) (chars : List Char),
      chars.foldl (fun n c => n + width c) n = n + (chars.flatMap unitsOf).length by
    simpa using this 0 s.toList
  intro n chars
  induction chars generalizing n with
  | nil => simp
  | cons c chars ih => simp only [List.foldl_cons, ih, List.flatMap_cons, List.length_append,
      length_unitsOf]; omega

end Lanes.Utf16
