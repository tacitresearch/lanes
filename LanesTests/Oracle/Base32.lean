/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Basic
import Lanes.Lib.Encoding.Base32

/-! `Lanes.Base32` against RFC 4648 §10 and against Go's `encoding/base32`. -/

namespace LanesTests.Oracle.Base32

open Lanes Lanes.Base32

def encodings : List (String × Encoding) := [("std", .std), ("rawstd", .rawStd)]

def rfc : List (String × String) :=
  [("", ""), ("f", "MY======"), ("fo", "MZXQ===="), ("foo", "MZXW6==="), ("foob", "MZXW6YQ="),
    ("fooba", "MZXW6YTB"), ("foobar", "MZXW6YTBOI======")]

/-- Longer than any stack, so the encoder and the decoder must run in constant stack. -/
def large : ByteArray := ⟨(Array.range 3000000).map (·.toUInt8)⟩

def tests : List (String × Bool) :=
  [ ("base32: RFC 4648 §10 encodes",
      rfc.all fun (plain, coded) => encode .std plain.toUTF8 == coded),
    ("base32: RFC 4648 §10 decodes",
      rfc.all fun (plain, coded) => (decode .std coded).map (·.data) == some plain.toUTF8.data),
    ("base32: without padding",
      encode .rawStd "foob".toUTF8 == "MZXW6YQ" && (decode .rawStd "MZXW6YQ").map (·.data) == some "foob".toUTF8.data),
    ("base32: refused: bad padding, unused bits, outside the alphabet, lower case, a newline",
      ["MY", "MY=====", "MY=======", "MZ======", "MZXW6YR=", "mzxw6===", "MZXW6===\n", "MZXW1===",
        "M=======", "MZX=====", "MZXW6Y==", "MY======MY======", "MZXW6===AB"].all
        fun s => (decode .std s).isNone),
    ("base32: refused without padding: a pad, a last group of one, three or six characters",
      ["MY======", "M", "MZX", "MZXW6Y", "MZXW6YTBO"].all fun s => (decode .rawStd s).isNone),
    ("base32: three megabytes encode and decode back",
      (decode .std (encode .std large)).map (·.data) == some large.data) ]

def alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567=".toList ++ ['a', 'z', '0', '1', '8', '\n', '\r', ' ', 'é', '=']

def answer (c : Case) : Answer :=
  match c.op.splitOn "-", encodings.lookup ((c.op.splitOn "-").getD 1 "") with
  | ["encode", _], some e => some (.str (encode e c.input))
  | ["decode", _], some e =>
    (String.fromUTF8? c.input).bind (decode e) |>.map fun b => .str (Bytes.hex b)
  | _, _ => none

def case : Gen Case := do
  let (name, _) ← Gen.pick encodings
  if ← Gen.chance 20 then return ⟨s!"encode-{name}", ← Gen.bytes 40⟩
  let (_, other) ← Gen.pick encodings
  let valid := encode other (← Gen.bytes 30)
  let s ← match ← Gen.below 4 with
    | 0 => pure valid
    | 1 | 2 => Gen.mutate alphabet valid
    | _ => Gen.text alphabet 20
  return text s s!"decode-{name}"

def encodingOf (c : Case) : Option Encoding := encodings.lookup ((c.op.splitOn "-").getD 1 "")

/-- The input without `\r` and `\n`, which Go skips anywhere in it. -/
def stripped (c : Case) : Case := ⟨c.op, ⟨c.input.data.filter fun b => b != 10 && b != 13⟩⟩

/-- Go reads a last group of one, three or six characters without padding as no bytes. -/
def dropsShortGroup (c : Case) (go : Answer) : Bool :=
  let short := c.input.size % 8
  c.op == "decode-rawstd" && [1, 3, 6].contains short
    && answer ⟨c.op, c.input.extract 0 (c.input.size - short)⟩ == go

/-- `s` is `spelled` but for the unused bits of the last character before the padding. -/
def sameButLastBits (spelled s : List Char) : Bool :=
  let last := (spelled.filter (· ≠ '=')).length - 1
  spelled.length == s.length && (spelled.zip s).zipIdx.all fun ((a, b), i) =>
    a == b || (i == last && (value? b).isSome)

/-- Go does not check that the unused bits of the last character are zero, and when padded reads
nothing after the padding of a last group. -/
def lenient (c : Case) (go : Answer) : Bool :=
  match encodingOf c, go, String.fromUTF8? c.input with
  | some e, some (.str hex), some s =>
    match Bytes.unhex? hex with
    | some out =>
      let spelled := (encode e out).toList
      answer c == none && s.toList != spelled && spelled.length ≤ s.length
        && (e.padded || spelled.length == s.length)
        && sameButLastBits spelled (s.toList.take spelled.length)
    | none => false
  | _, _, _ => false

def package : Package where
  name := "base32"
  edges := (rfc.map fun (_, coded) => text coded "decode-std")
    ++ (rfc.map fun (plain, _) => text plain "encode-std")
    ++ (encodings.map fun (name, _) => text "MZXW6YQ" s!"decode-{name}")
    ++ (["A", "MZ", "MZXW6A", "ABCDEFGHA", "MZXW6===AB", "MY======"].map (text · "decode-rawstd"))
    ++ (["MZ======", "MZXW6===AB", "MY=====", "MY======MY======"].map (text · "decode-std"))
  case := case
  answer := answer
  known c go :=
    let s := stripped c
    if s.input.size != c.input.size && answer s == go then some "Go skips \\r and \\n in the input"
    else if dropsShortGroup s go then
      some "Go reads a last group of one, three or six characters without padding as no bytes"
    else if lenient s go then
      some "Go does not check the unused bits, and reads nothing after a last group's padding"
    else none

end LanesTests.Oracle.Base32
