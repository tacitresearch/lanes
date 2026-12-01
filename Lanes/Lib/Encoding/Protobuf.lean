/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Varint

/-!
The wire format of Protocol Buffers: a message is a list of fields, each a number and a value of
one of four wire types (varint, 64-bit, length-delimited, 32-bit). `encode` writes the fields in
the order given, and `read` reads back what it writes (`Protobuf.read_encode`). A message nested
in another is the bytes of a length-delimited field. What a field means, and the order and
defaults a schema asks for, are the writer's: `Lanes/Lib/Otlp/Basic.lean` writes OTLP's.
-/

@[expose] public section

namespace Lanes.Protobuf

inductive Wire where
  | varint (n : UInt64)
  | fixed64 (n : UInt64)
  | bytes (b : ByteArray)
  | fixed32 (n : UInt32)
  deriving DecidableEq

structure Field where
  /-- From 1 to `2 ^ 29 - 1`. -/
  num : Nat
  wire : Wire
  deriving DecidableEq

def maxNum : Nat := 2 ^ 29

def Wire.type : Wire → Nat
  | .varint _ => 0
  | .fixed64 _ => 1
  | .bytes _ => 2
  | .fixed32 _ => 5

/-- `n` in `k` bytes, least significant first. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n % 256).toUInt8 :: le k (n / 256)

def ofLe : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofLe bs

theorem ofLe_le (k n : Nat) : ofLe (le k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [le, ofLe, Nat.mod_one]
  | succ k ih =>
    simp only [le, ofLe, ih, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    simp

theorem length_le (k n : Nat) : (le k n).length = k := by
  induction k generalizing n <;> simp [le, *]

def Wire.payload : Wire → List UInt8
  | .varint n => Varint.encodeNat n.toNat
  | .fixed64 n => le 8 n.toNat
  | .bytes b => Varint.encodeNat b.size ++ b.data.toList
  | .fixed32 n => le 4 n.toNat

def Field.bytes (f : Field) : List UInt8 :=
  Varint.encodeNat (f.num * 8 + f.wire.type) ++ f.wire.payload

def encode (fs : List Field) : ByteArray := ⟨(fs.flatMap Field.bytes).toArray⟩

/-- The field at the start, and the bytes after it. -/
def readField (bs : List UInt8) : Option (Field × List UInt8) := do
  let (key, k) ← Varint.readNat 0 bs
  let rest := bs.drop k
  let num := key / 8
  if num = 0 ∨ maxNum ≤ num then none else
  match key % 8 with
  | 0 => do
    let (v, j) ← Varint.readNat 0 rest
    return (⟨num, .varint v.toUInt64⟩, rest.drop j)
  | 1 => if rest.length < 8 then none else
    return (⟨num, .fixed64 (ofLe (rest.take 8)).toUInt64⟩, rest.drop 8)
  | 2 => do
    let (len, j) ← Varint.readNat 0 rest
    let body := rest.drop j
    if body.length < len then none else
    return (⟨num, .bytes ⟨(body.take len).toArray⟩⟩, body.drop len)
  | 5 => if rest.length < 4 then none else
    return (⟨num, .fixed32 (ofLe (rest.take 4)).toUInt32⟩, rest.drop 4)
  | _ => none

/-- Each field takes a byte at least, so `fuel` of the length reads every field. -/
def readList : (fuel : Nat) → List UInt8 → Option (List Field)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs@(_ :: _) => do
    let (f, rest) ← readField bs
    return f :: (← readList fuel rest)

def read (b : ByteArray) : Option (List Field) := readList b.size b.data.toList

/-- A field of a number the format allows, and of fewer than `2 ^ 64` bytes. -/
def Field.valid (f : Field) : Prop :=
  0 < f.num ∧ f.num < maxNum ∧ match f.wire with
    | .bytes b => b.size < 2 ^ 64
    | _ => True

private theorem readNat_encode {n : Nat} (h : n < 2 ^ 64) (rest : List UInt8) :
    Varint.readNat 0 (Varint.encodeNat n ++ rest) = some (n, (Varint.encodeNat n).length) := by
  simpa using Varint.readNat_encodeNat n 0 (by omega) (by simpa using h) rest

private theorem key_div {num t : Nat} (ht : t < 8) : (num * 8 + t) / 8 = num := by omega

private theorem key_mod {num t : Nat} (ht : t < 8) : (num * 8 + t) % 8 = t := by omega

theorem readField_bytes {f : Field} (hf : f.valid) (rest : List UInt8) :
    readField (f.bytes ++ rest) = some (f, rest) := by
  obtain ⟨num, wire⟩ := f
  obtain ⟨hpos, hlt, hsize⟩ := hf
  replace hlt : num < 2 ^ 29 := hlt
  replace hpos : 0 < num := hpos
  have ht : wire.type < 8 := by cases wire <;> simp [Wire.type]
  have hkey : num * 8 + wire.type < 2 ^ 64 := by
    omega
  unfold readField
  simp only [Field.bytes, List.append_assoc, readNat_encode hkey]
  simp only [Option.bind_eq_bind, Option.bind_some, List.drop_left, key_div ht, key_mod ht]
  have hn : ¬(num = 0 ∨ maxNum ≤ num) := by simp only [maxNum]; omega
  simp only [hn, ↓reduceIte]
  cases wire with
  | varint n =>
    simp [Wire.type, Wire.payload, readNat_encode n.toNat_lt]
  | fixed64 n =>
    have hl := length_le 8 n.toNat
    simp [Wire.type, Wire.payload, hl, List.take_left', List.drop_left', ofLe_le,
      Nat.mod_eq_of_lt n.toNat_lt]
  | fixed32 n =>
    have hl := length_le 4 n.toNat
    simp [Wire.type, Wire.payload, hl, List.take_left', List.drop_left', ofLe_le,
      Nat.mod_eq_of_lt n.toNat_lt]
  | bytes b =>
    simp only [Wire.type, Wire.payload, List.append_assoc, readNat_encode hsize]
    simp only [Option.bind_some, List.drop_left]
    have hl : b.data.toList.length = b.size := Array.length_toList
    have hnot : ¬(b.data.toList ++ rest).length < b.size := by
      rw [List.length_append, hl]; omega
    simp only [hnot, ↓reduceIte, List.take_left' hl, List.drop_left' hl, Array.toArray_toList]
    rfl

private theorem length_bytes_pos (f : Field) : 0 < f.bytes.length := by
  simp only [Field.bytes, List.length_append]
  have : 0 < (Varint.encodeNat (f.num * 8 + f.wire.type)).length := by
    rw [Varint.encodeNat]; split <;> simp
  omega

theorem readList_flatMap {fs : List Field} (hfs : ∀ f ∈ fs, f.valid) (fuel : Nat)
    (hfuel : (fs.flatMap Field.bytes).length ≤ fuel) :
    readList fuel (fs.flatMap Field.bytes) = some fs := by
  induction fs generalizing fuel with
  | nil => simp [readList]
  | cons f fs ih =>
    have hpos := length_bytes_pos f
    obtain ⟨b, bs, hb⟩ : ∃ b bs, f.bytes = b :: bs := by
      cases h : f.bytes with
      | nil => simp [h] at hpos
      | cons b bs => exact ⟨b, bs, rfl⟩
    cases fuel with
    | zero => simp only [List.flatMap_cons, List.length_append] at hfuel; omega
    | succ fuel =>
      simp only [List.flatMap_cons, hb, List.cons_append, readList]
      rw [← List.cons_append, ← hb, readField_bytes (hfs f (by simp))]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih (fun g hg => hfs g (by simp [hg])) fuel (by
        simp only [List.flatMap_cons, List.length_append] at hfuel; omega)]
      rfl

/-- What `encode` writes reads back. -/
theorem read_encode {fs : List Field} (hfs : ∀ f ∈ fs, f.valid) : read (encode fs) = some fs := by
  simp only [read, encode, ByteArray.size]
  exact readList_flatMap hfs _ (by simp)

end Lanes.Protobuf
