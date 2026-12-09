/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

/-!
Percent-encoding (RFC 3986, section 2.1): a byte as `%HH`, and the bytes RFC 3986 lets a URL
carry unescaped (`unreserved`) as themselves. Decoding reads back what was encoded
(`percentDecode_percentEncode`). URLs (`Lanes/Lib/Net/Url.lean`) and HTTP's forms and cookies
(`Lanes/Web/Http/Basic.lean`) both use it.
-/

@[expose] public section

namespace Lanes.Http

def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def percentDecodeBytesGo (plusIsSpace : Bool) (acc : List UInt8) : List Char → Option (List UInt8)
  | [] => some acc.reverse
  | '%' :: hi :: lo :: rest =>
    match hexValue? hi, hexValue? lo with
    | some h, some l => percentDecodeBytesGo plusIsSpace (UInt8.ofNat (h * 16 + l) :: acc) rest
    | _, _ => none
  | '%' :: _ => none
  | c :: rest =>
    let bytes := (if c == '+' && plusIsSpace then " " else c.toString).toUTF8.data.toList
    percentDecodeBytesGo plusIsSpace (bytes.reverse ++ acc) rest

@[no_expose] def percentDecodeBytes (plusIsSpace : Bool) (cs : List Char) : Option (List UInt8) :=
  percentDecodeBytesGo plusIsSpace [] cs

/-- `none` if an escape is malformed or the result is not UTF-8. -/
def percentDecode (s : String) (plusIsSpace : Bool := false) : Option String := do
  let bytes ← percentDecodeBytes plusIsSpace s.toList
  String.fromUTF8? (ByteArray.mk bytes.toArray)

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Letters, digits and `-._~`: the bytes RFC 3986 lets a URL carry unescaped everywhere. -/
def unreserved (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
    || b == 45 || b == 46 || b == 95 || b == 126

def percentEncodeByte (b : UInt8) : List Char :=
  if unreserved b then [Char.ofNat b.toNat]
  else ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

def percentEncode (s : String) : String :=
  String.ofList (s.toUTF8.data.toList.flatMap percentEncodeByte)

private theorem hexValue?_hexDigit : ∀ n, n < 16 → hexValue? (hexDigit n) = some n := by decide

private theorem unreserved_plain : ∀ b : UInt8, unreserved b →
    Char.ofNat b.toNat ≠ '%' ∧ Char.ofNat b.toNat ≠ '+' ∧ (Char.ofNat b.toNat).utf8Size = 1
      ∧ (Char.ofNat b.toNat).val.toUInt8 = b := by decide

private theorem ofNat_nibbles :
    ∀ b : UInt8, UInt8.ofNat (b.toNat / 16) * 16 + UInt8.ofNat (b.toNat % 16) = b := by decide

private theorem percentDecodeBytesGo_encodeByte (plusIsSpace : Bool) (acc : List UInt8)
    (b : UInt8) (cs : List Char) :
    percentDecodeBytesGo plusIsSpace acc (percentEncodeByte b ++ cs)
      = percentDecodeBytesGo plusIsSpace (b :: acc) cs := by
  unfold percentEncodeByte
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4⟩ := unreserved_plain b h
    rw [List.singleton_append, percentDecodeBytesGo]
    · simp [h2, Char.toString, String.toByteArray_singleton, List.utf8Encode_singleton,
        String.utf8EncodeChar_eq_singleton h3, h4]
    · intro hi lo rest h _; exact h1 h
    · intro h; exact h1 h
  · have h16 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    simp [percentDecodeBytesGo, hexValue?_hexDigit _ h16,
      hexValue?_hexDigit _ (Nat.mod_lt _ (by decide : 16 > 0)), ofNat_nibbles]

private theorem percentDecodeBytesGo_encode (plusIsSpace : Bool) (bs : List UInt8)
    (acc : List UInt8) :
    percentDecodeBytesGo plusIsSpace acc (bs.flatMap percentEncodeByte) = some (acc.reverse ++ bs) := by
  induction bs generalizing acc with
  | nil => simp [percentDecodeBytesGo]
  | cons b bs ih =>
    simp [List.flatMap_cons, percentDecodeBytesGo_encodeByte, ih]

private theorem percentDecodeBytes_encode (plusIsSpace : Bool) (bs : List UInt8) :
    percentDecodeBytes plusIsSpace (bs.flatMap percentEncodeByte) = some bs := by
  simpa [percentDecodeBytes] using percentDecodeBytesGo_encode plusIsSpace bs []

/-- Decoding reads back what was encoded, with `+` read as a space or not: an encoding has no `+`. -/
theorem percentDecode_percentEncode (s : String) (plusIsSpace : Bool := false) :
    percentDecode (percentEncode s) plusIsSpace = some s := by
  simp [percentDecode, percentEncode, percentDecodeBytes_encode, String.fromUTF8?, s.isValidUTF8,
    String.fromUTF8]

private theorem percentEncodeByte_plain :
    ∀ b : UInt8, ∀ c ∈ percentEncodeByte b, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ ';' := by decide

/-- An encoding has no `&`, `=` or `;`, so it cannot end a field of a form or a cookie. -/
theorem percentEncode_plain (s : String) :
    ∀ c ∈ (percentEncode s).toList, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ ';' := by
  intro c hc
  simp only [percentEncode, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨b, -, hb⟩ := hc
  exact percentEncodeByte_plain b c hb

private theorem percentEncodeByte_nonempty_no_slash :
    ∀ b : UInt8, percentEncodeByte b ≠ [] ∧ ∀ c ∈ percentEncodeByte b, c ≠ '/' ∧ c ≠ '\\' := by
  decide

/-- Percent-encoding contains neither `/` nor `\`. -/
theorem percentEncode_no_slash (s : String) :
    ∀ c ∈ (percentEncode s).toList, c ≠ '/' ∧ c ≠ '\\' := by
  intro c hc
  simp only [percentEncode, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨b, -, hb⟩ := hc
  exact (percentEncodeByte_nonempty_no_slash b).2 c hb

/-- A non-empty string percent-encodes to a non-empty character list. -/
theorem percentEncode_toList_ne_nil {s : String} (h : s ≠ "") :
    (percentEncode s).toList ≠ [] := by
  intro heq
  have hempty : percentEncode s = "" := String.ext heq
  have hdec := percentDecode_percentEncode s false
  rw [hempty] at hdec
  exact h (Option.some.inj hdec).symm

end Lanes.Http
