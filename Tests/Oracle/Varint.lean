/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Encoding.Varint

/-! `Lanes.Varint` against Go's `encoding/binary`. -/

namespace Tests.Oracle.Varint

open Lanes Lanes.Varint

def bigEndian (n : UInt64) : ByteArray :=
  ⟨((List.range 8).reverse.map fun i => (n >>> (8 * i).toUInt64).toUInt8).toArray⟩

def ofBigEndian (b : ByteArray) : UInt64 :=
  b.data.foldl (fun acc x => acc <<< 8 ||| x.toUInt64) 0

def read (value : String) (n : Nat) : Json := Json.mkObj [("value", (value : Json)), ("n", Json.num n)]

def tests : List (String × Bool) :=
  [ ("varint: 1, 300 and the largest", encodeU 1 == ⟨#[1]⟩ && encodeU 300 == ⟨#[0xac, 0x02]⟩
      && encodeU 0xFFFFFFFFFFFFFFFF == ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]⟩),
    ("varint: zigzag", [(0, 0), (-1, 1), (1, 2), (-2, 3), (-9223372036854775808, 0xFFFFFFFFFFFFFFFF)].all
      fun ((x : Int64), (u : UInt64)) => zigzag x == u),
    ("varint: a longer spelling reads, past 64 bits or cut short is refused",
      readU ⟨#[0x80, 0x00]⟩ == some (0, 2) && readU ⟨#[0xac, 0x02, 0x05]⟩ == some (300, 2)
        && readU ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]⟩ == none
        && readU ⟨#[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]⟩ == none
        && readU ⟨#[0x80]⟩ == none && readU .empty == none),
    ("varint: read at an offset", readS ⟨#[0x07, 0x03, 0x01]⟩ 1 == some (-2, 1)) ]

def answer (c : Case) : Answer :=
  match c.op with
  | "uvarint" => (readU c.input).map fun (v, n) => read (toString v.toNat) n
  | "varint" => (readS c.input).map fun (v, n) => read (toString v.toInt) n
  | "putuvarint" => some (.str (Bytes.hex (encodeU (ofBigEndian c.input))))
  | "putvarint" => some (.str (Bytes.hex (encodeS (ofBigEndian c.input).toInt64)))
  | _ => none

def number : Gen UInt64 := do
  let bits ← Gen.below 65
  return ((← Gen.below (2 ^ 64)) % (2 ^ bits)).toUInt64

def case : Gen Case := do
  match ← Gen.below 4 with
  | 0 => return ⟨← Gen.pick ["putuvarint", "putvarint"], bigEndian (← number)⟩
  | 1 => return ⟨← Gen.pick ["uvarint", "varint"], encodeU (← number) ++ (← Gen.bytes 3)⟩
  | 2 =>
    let n ← Gen.below 12
    let high ← Gen.list n (return ((← Gen.below 128) + 128).toUInt8)
    let last ← Gen.pick [0, 1, 2, 0x7f, 0x80]
    return ⟨← Gen.pick ["uvarint", "varint"], ⟨(high ++ [last.toUInt8]).toArray⟩⟩
  | _ => return ⟨← Gen.pick ["uvarint", "varint"], ← Gen.bytes 12⟩

def package : Package where
  name := "varint"
  edges := [⟨"uvarint", ⟨#[0x80, 0x00]⟩⟩, ⟨"uvarint", ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]⟩⟩,
    ⟨"uvarint", ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]⟩⟩,
    ⟨"uvarint", ⟨#[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]⟩⟩,
    ⟨"varint", ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]⟩⟩,
    ⟨"putvarint", bigEndian 0x8000000000000000⟩, ⟨"putuvarint", bigEndian 0xFFFFFFFFFFFFFFFF⟩]
  case := case
  answer := answer

end Tests.Oracle.Varint
