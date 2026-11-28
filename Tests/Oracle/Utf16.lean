/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Encoding.Utf16

/-! `Lanes.Utf16` against The Unicode Standard's examples and against Go's `unicode/utf16`. -/

namespace Tests.Oracle.Utf16

open Lanes Lanes.Utf16

/-- Code units as big-endian bytes, as the oracle's cases carry them. -/
def bytesOf (units : List UInt16) : ByteArray :=
  ⟨(units.flatMap fun (u : UInt16) => [(u >>> 8).toUInt8, u.toUInt8]).toArray⟩

def unitsOf? (b : ByteArray) : Option (List UInt16) :=
  if b.size % 2 = 0 then
    some ((List.range (b.size / 2)).map fun i =>
      (b.get! (2 * i)).toUInt16 <<< 8 ||| (b.get! (2 * i + 1)).toUInt16)
  else none

/-- Longer than any stack, so the encoder and the decoder must run in constant stack. -/
def large : String := String.ofList (List.replicate 1000000 '😀')

def tests : List (String × Bool) :=
  [ ("utf16: a character below U+10000 is one unit, one above it a surrogate pair",
      encode "a€😀" == #[0x61, 0x20AC, 0xD83D, 0xDE00] && length "a€😀" == 4),
    ("utf16: the Unicode Standard's example (§3.9, D91)",
      encode (String.ofList ([0x4D, 0x430, 0x4E8C, 0x10302].map Char.ofNat)) == #[0x004D, 0x0430, 0x4E8C, 0xD800, 0xDF02]),
    ("utf16: decodes a pair and refuses a lone surrogate",
      decode #[0xD83D, 0xDE00] == some "😀" && decode #[0xD83D] == none && decode #[0xDE00] == none
        && decode #[0xD83D, 0x61] == none && decode #[0x61, 0xDBFF] == none),
    ("utf16: a million characters encode, count and decode back",
      length large == 2000000 && decode (encode large) == some large) ]

def answer (c : Case) : Answer :=
  match c.op with
  | "encode" => (String.fromUTF8? c.input).map fun s => .str (Bytes.hex (bytesOf (encode s).toList))
  | "length" => (String.fromUTF8? c.input).map fun s => Json.num (length s : Nat)
  | "decode" => (unitsOf? c.input).bind fun units => (decode units.toArray).map .str
  | _ => none

def chars : List Char :=
  ['a', 'Z', ' ', '\x00', 'é', '€', '😀', '𝄞']
    ++ [0xD7FF, 0xE000, 0xFFFD, 0xFFFF, 0x10000, 0x10FFFF].map Char.ofNat

def unit : Gen UInt16 := do
  match ← Gen.below 4 with
  | 0 => return (0xD800 + (← Gen.below 0x800)).toUInt16
  | 1 => Gen.pick [0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xD7FF, 0xE000, 0xFFFD, 0x0000]
  | _ => return (← Gen.below 0x10000).toUInt16

def case : Gen Case := do
  let s ← Gen.text chars 12
  match ← Gen.below 4 with
  | 0 => return text s "encode"
  | 1 => return text s "length"
  | 2 =>
    let units := (encode s).toList
    let at_ ← Gen.below (units.length + 1)
    let edited ← match ← Gen.below 3 with
      | 0 => pure (units.eraseIdx at_)
      | 1 => pure (units.insertIdx at_ (← unit))
      | _ => pure (units.set at_ (← unit))
    return ⟨"decode", bytesOf edited⟩
  | _ => return ⟨"decode", bytesOf (← Gen.list (← Gen.below 8) unit)⟩

/-- Each surrogate that is not in a pair, as U+FFFD. -/
def replaceLone : List UInt16 → List UInt16
  | [] => []
  | u :: l :: rest =>
    if isHigh u && isLow l then u :: l :: replaceLone rest
    else (if isSurrogate u then 0xFFFD else u) :: replaceLone (l :: rest)
  | [u] => [if isSurrogate u then 0xFFFD else u]

/-- Go reads a surrogate not in a pair as U+FFFD. -/
def readsLoneAsReplacement (c : Case) (go : Answer) : Bool :=
  c.op == "decode" && answer c == none && match unitsOf? c.input with
    | some units => (decode (replaceLone units).toArray).map Json.str == go
    | none => false

def package : Package where
  name := "utf16"
  edges := [text "" "encode", text "a€😀" "encode", text (Char.ofNat 0x10FFFF).toString "length",
    ⟨"decode", bytesOf [0xD83D, 0xDE00]⟩, ⟨"decode", bytesOf [0xD83D]⟩, ⟨"decode", bytesOf [0xDE00]⟩,
    ⟨"decode", bytesOf [0xDE00, 0xD83D]⟩, ⟨"decode", ⟨#[0x00]⟩⟩]
  case := case
  answer := answer
  known c go :=
    if readsLoneAsReplacement c go then some "Go reads a surrogate not in a pair as U+FFFD" else none

end Tests.Oracle.Utf16
