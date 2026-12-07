/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Digits

/-!
Base32 (RFC 4648 §6), with and without padding, as Go's `base32.StdEncoding` and
`StdEncoding.WithPadding(NoPadding)`. Five bytes are eight characters, their 40 bits five at a
time; a last group of `k` bytes is `(8k + 4) / 5` characters, its unused bits zero, then `=` up
to eight when padded.

`decode e s = some b ↔ encode e b = s` (`decode_eq_some_iff`): every byte string has exactly one
spelling, and `decode` accepts nothing else. Go's decoder also skips `\r` and `\n`, does not
check the unused bits, and reads a last group of one, three or six characters as no bytes
(`oracles/README.md`).
-/

@[expose] public section

namespace Lanes.Base32

private def char (v : Nat) : Char := if v < 26 then Char.ofNat (65 + v) else Char.ofNat (24 + v)

def value? (c : Char) : Option Nat :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (c.toNat - 65)
  else if 50 ≤ c.toNat ∧ c.toNat ≤ 55 then some (c.toNat - 24)
  else none

private theorem value?_char {v : Nat} (h : v < 32) : value? (char v) = some v := by
  have : ∀ v, v < 32 → value? (char v) = some v := by decide
  exact this v h

private theorem char_of_value? {c : Char} {v : Nat} (h : value? c = some v) : char v = c ∧ v < 32 := by
  unfold value? at h
  split at h
  · cases h
    refine ⟨?_, by omega⟩
    rw [char]
    simp only [show c.toNat - 65 < 26 by omega, ↓reduceIte]
    rw [show 65 + (c.toNat - 65) = c.toNat by omega, Char.ofNat_toNat]
  · split at h
    · cases h
      refine ⟨?_, by omega⟩
      rw [char]
      simp only [show ¬ c.toNat - 24 < 26 by omega, ↓reduceIte]
      rw [show 24 + (c.toNat - 24) = c.toNat by omega, Char.ofNat_toNat]
    · cases h

private theorem char_ne_pad {v : Nat} (h : v < 32) : char v ≠ '=' := by
  have : ∀ v, v < 32 → char v ≠ '=' := by decide
  exact this v h

private def values? : List Char → Option (List Nat)
  | [] => some []
  | c :: cs => do return (← value? c) :: (← values? cs)

private theorem values?_map_char {vs : List Nat} (h : ∀ v ∈ vs, v < 32) : values? (vs.map char) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, values?, value?_char (h v (by simp)),
      ih fun x hx => h x (by simp [hx]), Option.bind_eq_bind, Option.bind_some, pure]

private theorem of_values? {cs : List Char} {vs : List Nat} (h : values? cs = some vs) :
    vs.map char = cs ∧ ∀ v ∈ vs, v < 32 := by
  induction cs generalizing vs with
  | nil => cases h; simp
  | cons c cs ih =>
    simp only [values?, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨v, hv, ws, hws, rfl⟩ := h
    obtain ⟨hc, hlt⟩ := char_of_value? hv
    obtain ⟨hm, hall⟩ := ih hws
    refine ⟨by rw [List.map_cons, hc, hm], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hlt, hall⟩

structure Encoding where
  padded : Bool
  deriving DecidableEq, Repr, Inhabited

def Encoding.std : Encoding := ⟨true⟩
def Encoding.rawStd : Encoding := ⟨false⟩

/-- The characters of a last group of `k` bytes. -/
private def charCount (k : Nat) : Nat := (8 * k + 4) / 5

/-- The bits of a last group of `k` bytes that its characters hold beyond its bytes. -/
private def spare (k : Nat) : Nat := 5 * charCount k - 8 * k

private def byteCount : Nat → Option Nat
  | 2 => some 1
  | 4 => some 2
  | 5 => some 3
  | 7 => some 4
  | 8 => some 5
  | _ => none

/-- A group of one to five bytes, without its padding. -/
private def quantum (bytes : List UInt8) : List Char :=
  (Digits.split 32 (charCount bytes.length)
    (Digits.join 256 (bytes.map UInt8.toNat) * 2 ^ spare bytes.length)).map char

private def quantum? (chars : List Char) : Option (List UInt8) := do
  let k ← byteCount chars.length
  let n := Digits.join 32 (← values? chars)
  if n % 2 ^ spare k = 0 then some ((Digits.split 256 k (n / 2 ^ spare k)).map Nat.toUInt8)
  else none

section

variable (e : Encoding)

private def pad (n : Nat) : List Char := if e.padded then List.replicate n '=' else []

@[no_expose] def encodeList (bytes : List UInt8) : List Char :=
  if bytes = [] then []
  else if bytes.length ≤ 5 then quantum bytes ++ pad e (8 - charCount bytes.length)
  else quantum (bytes.take 5) ++ encodeList (bytes.drop 5)
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

private def final (chars : List Char) : Option (List UInt8) :=
  let data := if e.padded then chars.takeWhile (· ≠ '=') else chars
  if data ++ pad e (8 - data.length) = chars then quantum? data else none

@[no_expose] def decodeList (chars : List Char) : Option (List UInt8) :=
  if chars = [] then some []
  else if chars.length ≤ 8 then final e chars
  else do
    let bytes ← quantum? (chars.take 8)
    return bytes ++ (← decodeList (chars.drop 8))
termination_by chars.length
decreasing_by simp only [List.length_drop]; omega

end

/-! `encodeList` and `decodeList` recurse once per group; these loops, which the compiler runs in
their place (`@[csimp]`), take constant stack. -/

private theorem append_append {α : Type} (acc : Array α) (l₁ l₂ : List α) :
    acc ++ l₁ ++ l₂ = acc ++ (l₁ ++ l₂) := Array.ext' (by simp)

private def encodeLoop (e : Encoding) (acc : Array Char) (bytes : List UInt8) : Array Char :=
  match _h : bytes.drop 5 with
  | [] => if bytes = [] then acc else acc ++ (quantum bytes ++ pad e (8 - charCount bytes.length))
  | _ :: _ => encodeLoop e (acc ++ quantum (bytes.take 5)) (bytes.drop 5)
termination_by bytes.length
decreasing_by
  have := congrArg List.length _h
  simp only [List.length_drop, List.length_cons] at this ⊢; omega

@[no_expose] def encodeListTR (e : Encoding) (bytes : List UInt8) : List Char := (encodeLoop e #[] bytes).toList

private theorem encodeLoop_eq (e : Encoding) (acc : Array Char) (bytes : List UInt8) :
    encodeLoop e acc bytes = acc ++ encodeList e bytes := by
  rw [encodeLoop]
  split
  · rename_i h
    have h5 : bytes.length ≤ 5 := by simpa using h
    split
    · rename_i hb; subst hb; simp [encodeList]
    · rename_i hb; rw [encodeList, ite_eq_right hb, ite_eq_left h5]
  · rename_i h
    have h5 : ¬ bytes.length ≤ 5 := by
      have := congrArg List.length h; simp only [List.length_drop, List.length_cons] at this; omega
    conv => rhs; rw [encodeList, ite_eq_right (by intro hb; simp [hb] at h5), ite_eq_right h5]
    rw [encodeLoop_eq, append_append]
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

@[csimp] theorem encodeList_eq_encodeListTR : @encodeList = @encodeListTR := by
  funext e bytes; simp [encodeListTR, encodeLoop_eq]

private def decodeLoop (e : Encoding) (acc : Array UInt8) (chars : List Char) : Option (Array UInt8) :=
  match _h : chars.drop 8 with
  | [] => if chars = [] then some acc else (final e chars).map fun (bytes : List UInt8) => acc ++ bytes
  | _ :: _ =>
    match quantum? (chars.take 8) with
    | none => none
    | some bytes => decodeLoop e (acc ++ bytes) (chars.drop 8)
termination_by chars.length
decreasing_by
  have := congrArg List.length _h
  simp only [List.length_drop, List.length_cons] at this ⊢; omega

@[no_expose] def decodeListTR (e : Encoding) (chars : List Char) : Option (List UInt8) :=
  (decodeLoop e #[] chars).map Array.toList

private theorem decodeLoop_eq (e : Encoding) (acc : Array UInt8) (chars : List Char) :
    decodeLoop e acc chars = (decodeList e chars).map fun (bytes : List UInt8) => acc ++ bytes := by
  rw [decodeLoop]
  split
  · rename_i h
    have h8 : chars.length ≤ 8 := by simpa using h
    split
    · rename_i hc; subst hc; simp [decodeList]
    · rename_i hc; rw [decodeList, ite_eq_right hc, ite_eq_left h8]
  · rename_i h
    have h8 : ¬ chars.length ≤ 8 := by
      have := congrArg List.length h; simp only [List.length_drop, List.length_cons] at this; omega
    conv => rhs; rw [decodeList, ite_eq_right (by intro hc; simp [hc] at h8), ite_eq_right h8]
    split
    · rename_i hq; simp [hq]
    · rename_i bytes hq
      rw [decodeLoop_eq]
      cases decodeList e (chars.drop 8) <;> simp [hq, append_append]
termination_by chars.length
decreasing_by simp only [List.length_drop]; omega

@[csimp] theorem decodeList_eq_decodeListTR : @decodeList = @decodeListTR := by
  funext e chars
  simp only [decodeListTR, decodeLoop_eq]
  cases decodeList e chars <;> simp

def encode (e : Encoding) (bytes : ByteArray) : String :=
  String.ofList (encodeList e bytes.data.toList)

def decode (e : Encoding) (s : String) : Option ByteArray :=
  (decodeList e s.toList).map fun bytes => ⟨bytes.toArray⟩

private theorem pow_spare {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) :
    256 ^ k * 2 ^ spare k = 32 ^ charCount k := by
  match k, h1, h5 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => rfl

private theorem byteCount_charCount {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) :
    byteCount (charCount k) = some k := by
  match k, h1, h5 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => rfl

private theorem of_byteCount {m k : Nat} (h : byteCount m = some k) :
    charCount k = m ∧ 1 ≤ k ∧ k ≤ 5 := by
  unfold byteCount at h
  split at h <;> cases h <;> decide

private theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem map_toNat_split (k n : Nat) :
    ((Digits.split 256 k n).map Nat.toUInt8).map UInt8.toNat = Digits.split 256 k n := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (Digits.split 256 k n)]
  exact List.map_congr_left fun d hd => toNat_toUInt8 (Digits.lt_of_mem_split (by decide) hd)

private theorem length_quantum (bytes : List UInt8) : (quantum bytes).length = charCount bytes.length := by
  simp [quantum, Digits.length_split]

private theorem char_ne_pad_of_mem_quantum {bytes : List UInt8} {c : Char} (h : c ∈ quantum bytes) :
    c ≠ '=' := by
  simp only [quantum, List.mem_map] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact char_ne_pad (Digits.lt_of_mem_split (by decide) hv)

private theorem quantum?_quantum {bytes : List UInt8} (h1 : 1 ≤ bytes.length) (h5 : bytes.length ≤ 5) :
    quantum? (quantum bytes) = some bytes := by
  have hlt : Digits.join 256 (bytes.map UInt8.toNat) < 256 ^ bytes.length := by
    have := Digits.join_lt (b := 256) (ds := bytes.map UInt8.toNat)
      (by simp only [List.mem_map]; rintro _ ⟨b, _, rfl⟩; exact b.toNat_lt)
    simpa using this
  have hpos : 0 < 2 ^ spare bytes.length := Nat.two_pow_pos _
  have hn : Digits.join 256 (bytes.map UInt8.toNat) * 2 ^ spare bytes.length
      < 32 ^ charCount bytes.length := by
    rw [← pow_spare h1 h5]; exact Nat.mul_lt_mul_of_pos_right hlt hpos
  unfold quantum?
  rw [length_quantum, byteCount_charCount h1 h5]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [quantum, values?_map_char fun v hv => Digits.lt_of_mem_split (by decide) hv]
  simp only [Option.bind_some, Digits.join_split, Nat.mod_eq_of_lt hn, Nat.mul_mod_left,
    Nat.mul_div_cancel _ hpos, ↓reduceIte]
  have := Digits.split_join (b := 256) (ds := bytes.map UInt8.toNat)
    (by simp only [List.mem_map]; rintro _ ⟨b, _, rfl⟩; exact b.toNat_lt)
  rw [List.length_map] at this
  rw [this, List.map_map]
  conv => rhs; rw [← List.map_id bytes]
  exact congrArg some (List.map_congr_left fun _ _ => UInt8.ofNat_toNat)

private theorem of_quantum? {chars : List Char} {bytes : List UInt8} (h : quantum? chars = some bytes) :
    quantum bytes = chars ∧ charCount bytes.length = chars.length ∧ 1 ≤ bytes.length ∧
      bytes.length ≤ 5 := by
  simp only [quantum?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, vs, hvs, h⟩ := h
  split at h
  · rename_i hmod
    cases h
    obtain ⟨hm, hk1, hk5⟩ := of_byteCount hk
    obtain ⟨hcs, hlt⟩ := of_values? hvs
    have hvl : vs.length = charCount k := by rw [hm, ← hcs, List.length_map]
    have hn : Digits.join 32 vs < 256 ^ k * 2 ^ spare k := by
      rw [pow_spare hk1 hk5, ← hvl]; exact Digits.join_lt hlt
    have hdiv : Digits.join 32 vs / 2 ^ spare k < 256 ^ k :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hn
    have hl : ((Digits.split 256 k (Digits.join 32 vs / 2 ^ spare k)).map Nat.toUInt8).length = k := by
      simp [Digits.length_split]
    refine ⟨?_, by rw [hl, hm], by omega, by omega⟩
    rw [quantum, hl, map_toNat_split, Digits.join_split, Nat.mod_eq_of_lt hdiv,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), ← hvl, Digits.split_join hlt, hcs]
  · cases h

private theorem quantum_ne_nil {bytes : List UInt8} (h : bytes ≠ []) : quantum bytes ≠ [] := by
  have : 1 ≤ bytes.length := List.length_pos_iff.mpr h
  intro hq
  have := length_quantum bytes
  rw [hq, charCount] at this
  simp at this
  omega

private theorem length_pad (e : Encoding) (n : Nat) : (pad e n).length = if e.padded then n else 0 := by
  unfold pad; split <;> simp

private theorem data_quantum (e : Encoding) (bytes : List UInt8) (n : Nat) :
    (if e.padded then (quantum bytes ++ pad e n).takeWhile (· ≠ '=') else quantum bytes ++ pad e n)
      = quantum bytes := by
  cases hp : e.padded
  · simp [pad, hp]
  · have hall : ∀ c ∈ quantum bytes, decide (c ≠ '=') = true := fun c hc => by
      simpa using char_ne_pad_of_mem_quantum hc
    simp only [hp, ↓reduceIte, pad]
    rw [List.takeWhile_append_of_pos hall, List.takeWhile_replicate]
    simp

private theorem final_quantum (e : Encoding) {bytes : List UInt8} (h1 : 1 ≤ bytes.length)
    (h5 : bytes.length ≤ 5) :
    final e (quantum bytes ++ pad e (8 - charCount bytes.length)) = some bytes := by
  simp only [final, data_quantum, length_quantum, ↓reduceIte]
  exact quantum?_quantum h1 h5

private theorem of_final {e : Encoding} {chars : List Char} {bytes : List UInt8}
    (h : final e chars = some bytes) :
    ∃ data, data ++ pad e (8 - data.length) = chars ∧ quantum? data = some bytes := by
  dsimp only [final] at h
  generalize (if e.padded then chars.takeWhile (· ≠ '=') else chars) = data at h
  split at h
  · exact ⟨data, by assumption, h⟩
  · cases h

theorem decodeList_encodeList (e : Encoding) (bytes : List UInt8) :
    decodeList e (encodeList e bytes) = some bytes := by
  rw [encodeList]
  split
  · rename_i h; subst h; simp [decodeList]
  · rename_i hne
    have h1 : 1 ≤ bytes.length := List.length_pos_iff.mpr hne
    split
    · rename_i h5
      have hle : (quantum bytes ++ pad e (8 - charCount bytes.length)).length ≤ 8 := by
        rw [List.length_append, length_quantum, length_pad, charCount]; split <;> omega
      rw [decodeList, ite_eq_right (by simp [quantum_ne_nil hne]), ite_eq_left hle, final_quantum e h1 h5]
    · rename_i h5
      have hq : (quantum (bytes.take 5)).length = 8 := by
        rw [length_quantum, List.length_take, Nat.min_eq_left (by omega)]; rfl
      have hr : encodeList e (bytes.drop 5) ≠ [] := by
        rw [encodeList, ite_eq_right (by simp; omega)]
        split <;> simp [quantum_ne_nil (show bytes.drop 5 ≠ [] by simp; omega),
          quantum_ne_nil (show (bytes.drop 5).take 5 ≠ [] by simp; omega)]
      have hlen : ¬ (quantum (bytes.take 5) ++ encodeList e (bytes.drop 5)).length ≤ 8 := by
        rw [List.length_append, hq]; have := List.length_pos_iff.mpr hr; omega
      rw [decodeList, ite_eq_right (by simp [quantum_ne_nil (show bytes.take 5 ≠ [] by simp; omega)]),
        ite_eq_right hlen, List.take_left' hq, List.drop_left' hq,
        quantum?_quantum (by simp; omega) (by rw [List.length_take]; omega), decodeList_encodeList e (bytes.drop 5)]
      simp
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

theorem encodeList_of_decodeList {e : Encoding} {chars : List Char} {bytes : List UInt8}
    (h : decodeList e chars = some bytes) : encodeList e bytes = chars := by
  rw [decodeList] at h
  split at h
  · rename_i hc; cases h; subst hc; simp [encodeList]
  · rename_i hne
    split at h
    · obtain ⟨data, hdata, h⟩ := of_final h
      obtain ⟨hq, hc, h1, h5⟩ := of_quantum? h
      rw [encodeList, ite_eq_right (by intro hb; simp [hb] at h1), ite_eq_left h5, hq, hc]
      exact hdata
    · rename_i h8
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨first, hf, rest, hr, rfl⟩ := h
      obtain ⟨hq, hc, h1, h5⟩ := of_quantum? hf
      have hc8 : charCount first.length = 8 := by rw [hc, List.length_take]; omega
      have hl5 : first.length = 5 := by rw [charCount] at hc8; omega
      have ih := encodeList_of_decodeList hr
      have hrest : rest ≠ [] := by
        rintro rfl
        rw [encodeList, ite_eq_left rfl] at ih
        have := congrArg List.length ih
        simp at this; omega
      rw [encodeList, ite_eq_right (by simp [List.append_eq_nil_iff, hrest]),
        ite_eq_right (by simp [List.length_append, hl5]; exact List.length_pos_iff.mpr hrest),
        List.take_left' hl5, List.drop_left' hl5, hq, ih, List.take_append_drop]
termination_by chars.length
decreasing_by simp only [List.length_drop]; omega

theorem decode_eq_some_iff (e : Encoding) (s : String) (bytes : ByteArray) :
    decode e s = some bytes ↔ encode e bytes = s := by
  constructor
  · intro h
    simp only [decode, Option.map_eq_some_iff] at h
    obtain ⟨list, hd, rfl⟩ := h
    simp [encode, encodeList_of_decodeList hd]
  · rintro rfl
    simp [decode, encode, decodeList_encodeList]

theorem decode_encode (e : Encoding) (bytes : ByteArray) : decode e (encode e bytes) = some bytes :=
  (decode_eq_some_iff e _ bytes).mpr rfl

def encodedLength (e : Encoding) (n : Nat) : Nat :=
  if e.padded then 8 * ((n + 4) / 5) else (8 * n + 4) / 5

theorem length_encodeList (e : Encoding) (bytes : List UInt8) :
    (encodeList e bytes).length = encodedLength e bytes.length := by
  rw [encodeList]
  split
  · rename_i h; subst h; cases hp : e.padded <;> simp [encodedLength, hp]
  · rename_i hne
    have h1 : 1 ≤ bytes.length := List.length_pos_iff.mpr hne
    split
    · rw [List.length_append, length_quantum, length_pad, encodedLength, charCount]
      split <;> omega
    · rw [List.length_append, length_quantum, length_encodeList e (bytes.drop 5), List.length_take,
        List.length_drop, encodedLength, encodedLength, Nat.min_eq_left (by omega), charCount]
      split <;> omega
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

theorem length_encode (e : Encoding) (bytes : ByteArray) :
    (encode e bytes).length = encodedLength e bytes.size := by
  rw [encode, String.length_ofList, length_encodeList, Array.length_toList]; rfl

end Lanes.Base32
