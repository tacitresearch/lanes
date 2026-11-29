/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Encoding.QuotedPrintable
import Lanes.Lib.Mail

/-! `Lanes.QuotedPrintable` against RFC 2045 §6.7 and against Go's `mime/quotedprintable`. -/

namespace Tests.Oracle.QuotedPrintable

open Lanes Lanes.QuotedPrintable

/-- A body as a message carries it: each line of Mail's encoder ended by CR LF. -/
def body (text : String) : String :=
  String.join ((Mail.quotedPrintable text).map fun l => String.ofList l ++ "\r\n")

def bytesOf? (s : String) : Option (List UInt8) := (decode s).map (·.data.toList)

/-- Longer than any stack, on one line, so the reader must run in constant stack. -/
def large : String := String.ofList (List.replicate 1000000 'a')

def tests : List (String × Bool) :=
  [ ("quoted-printable: a soft break, an escape, a kept break",
      bytesOf? "caf=C3=A9 =\r\nau lait\r\nfin" == some ("café au lait\r\nfin".toUTF8.data.toList)),
    ("quoted-printable: lower-case hex, trailing blanks dropped, LF kept as written",
      bytesOf? "=e9 \t\nx" == some [0xe9, 10, 0x78]),
    ("quoted-printable: every byte is read in both cases of its hex digits, and no other character is one",
      (List.range 256).all (fun n =>
          let hex := Bytes.hex ⟨#[n.toUInt8]⟩
          bytesOf? ("=" ++ hex) == some [n.toUInt8] && bytesOf? ("=" ++ hex.toUpper) == some [n.toUInt8])
        && (List.range 128).all fun n =>
          (hexValue? (Char.ofNat n)).isSome == "0123456789ABCDEFabcdef".toList.contains (Char.ofNat n)),
    ("quoted-printable: refused: a bare =, a byte past ASCII, a control character, a lone CR",
      ["=4", "=G0", "a=b", "é", "a\x01", "a\rb"].all fun s => (decode s).isNone),
    ("quoted-printable: a soft break needs a break: refused at the end of the text",
      bytesOf? "a=" == none && bytesOf? "a=\r\n" == some [0x61] && bytesOf? "a= \nb" == some [0x61, 0x62]),
    ("quoted-printable: Mail's encoder reads back",
      ["", "héllo wörld", "a\nb\r\nc\rd", "trailing space ", "=?x?=\t", String.ofList (List.replicate 200 'é')].all
        fun t => bytesOf? (body t) == some ((Mail.splitLines [] t.toList).flatMap
          fun l => l.flatMap String.utf8EncodeChar ++ [13, 10])),
    ("quoted-printable: a megabyte on one line", (decode large).map (·.size) == some 1000000) ]

def answer (c : Case) : Answer :=
  match c.op with
  | "decode" => (String.fromUTF8? c.input).bind decode |>.map fun b => .str (Bytes.hex b)
  | _ => none

def alphabet : List Char :=
  "=0123456789ABCDEFabcdefz~ \t\r\n".toList ++ ['é', '\x01', '\x7f']

def case : Gen Case := do
  let s ← match ← Gen.below 4 with
    | 0 => pure (body (← Gen.text (alphabet ++ ['ü', '€']) 100))
    | 1 | 2 => Gen.mutate alphabet (body (← Gen.text (alphabet ++ ['ü', '€']) 100))
    | _ => Gen.text alphabet 20
  return text s "decode"

def has (c : Case) (p : UInt8 → Bool) : Bool := c.input.data.any p

def chars (c : Case) : List Char := (String.fromUTF8? c.input).map String.toList |>.getD []

def hexDigits : List Char := "0123456789ABCDEFabcdef".toList

/-- Go takes a `=` not followed by two hex digits as itself. -/
def bareEquals : List Char → Bool
  | '=' :: h :: l :: rest => !hexDigits.contains h || !hexDigits.contains l || bareEquals rest
  | ['=', _] => true
  | _ :: rest => bareEquals rest
  | [] => false

/-- Go takes a CR not followed by LF as itself. -/
def loneCr : List Char → Bool
  | '\r' :: '\n' :: rest => loneCr rest
  | '\r' :: _ => true
  | _ :: rest => loneCr rest
  | [] => false

/-- Blanks between a `=` and a line break. -/
def blankAfterSoft : List Char → Bool
  | '=' :: b :: rest => (isBlank b && (rest.dropWhile isBlank).head? ∈ [some '\r', some '\n'])
      || blankAfterSoft (b :: rest)
  | _ :: rest => blankAfterSoft rest
  | [] => false

/-- The last line ends in `=`, before blanks and a CR. -/
def lastSoft (cs : List Char) : Bool :=
  ((cs.reverse.takeWhile (· != '\n')).dropWhile fun c => isBlank c || c == '\r').head? == some '='

def package : Package where
  name := "quotedprintable"
  edges := ["", "a", "=41", "=4a", "a=", "=", "a=\r\n", "a =\r\nb", "a \r\n", "=\r\n", "a=\r", "=4",
    "=G0", "a=b", "é", "\x01", "a\rb", "a\r \n", "a=  \r\nb"].map (text · "decode")
  case := case
  answer := answer
  known c go :=
    if answer c == none && has c (· ≥ 0x80) then some "Go takes bytes past ASCII as themselves"
    else if answer c == none && bareEquals (chars c) then
      some "Go takes a = not followed by two hex digits as itself"
    else if answer c == none && loneCr (chars c) then some "Go takes a CR not followed by LF as itself"
    else if answer c == none && lastSoft (chars c) then
      some "Go takes a = that ends the text as a soft break"
    else if go == none && blankAfterSoft (chars c) then
      some "Go refuses blanks between a soft break's = and its line break, which RFC 2045 has a reader drop"
    else none

end Tests.Oracle.QuotedPrintable
