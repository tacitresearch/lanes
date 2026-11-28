/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
Quoted-printable (RFC 2045 §6.7), read. A line's bytes are printable ASCII but `=`, spaces and
tabs, each itself, or `=` and two hex digits, the byte they spell; a line that ends in `=` breaks
softly, into nothing, and the others keep their break, CR LF or LF; a `=` that ends the text,
with no break after it, is refused. Blanks that end a line are dropped (rule 3), and lower-case
hex digits are read, as the RFC lets a robust reader do.

Mail's encoder (`Mail.quotedPrintable`) is proved to read back: each line of the text, every
break as CR LF (`Lanes/Lib/Encoding/QuotedPrintableSound.lean`). Go's `mime/quotedprintable` also
takes a `=` not followed by two hex digits, bytes past ASCII, a CR alone and a `=` that ends the
text, which this refuses, and refuses blanks after a soft break's `=` (`oracles/README.md`).
-/

@[expose] public section

namespace Lanes.QuotedPrintable

def hexValue? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else none

/-- A character that stands for itself. -/
def literal (c : Char) : Bool := (33 ≤ c.toNat && c.toNat ≤ 126 && c != '=') || c == ' ' || c == '\t'

/-- The bytes a line's text spells, after `acc`, which holds those before, last first. -/
def content (acc : List UInt8) : List Char → Option (List UInt8)
  | [] => some acc.reverse
  | c :: rest =>
    if c = '=' then
      match rest with
      | h :: l :: more =>
        match hexValue? h, hexValue? l with
        | some a, some b => content ((a * 16 + b).toUInt8 :: acc) more
        | _, _ => none
      | _ => none
    else if literal c then content (c.toNat.toUInt8 :: acc) rest
    else none

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- A line, without its LF: its bytes, and its break unless it ends in `=` or is the last. The
last line has no break to soften. -/
def line (text : List Char) (last : Bool) : Option (List UInt8) :=
  let (body, cr) := if text.getLast? = some '\r' then (text.dropLast, true) else (text, false)
  let kept := (body.reverse.dropWhile isBlank).reverse
  if kept.getLast? = some '=' then (if last then none else content [] kept.dropLast)
  else (content [] kept).map fun bytes =>
    bytes ++ (if last then [] else if cr then [13, 10] else [10])

/-- The text cut at each LF, which it drops; `cur` holds the line so far, last first. -/
def lines (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
  | [] => (cur.reverse :: acc).reverse
  | '\n' :: rest => lines [] (cur.reverse :: acc) rest
  | c :: rest => lines (c :: cur) acc rest

def decodeLines (acc : List UInt8) : List (List Char) → Option (List UInt8)
  | [] => some acc.reverse
  | [l] => (line l true).map (acc.reverse ++ ·)
  | l :: l' :: rest =>
    match line l false with
    | some bytes => decodeLines (bytes.reverse ++ acc) (l' :: rest)
    | none => none

def decodeList (chars : List Char) : Option (List UInt8) := decodeLines [] (lines [] [] chars)

def decode (s : String) : Option ByteArray := (decodeList s.toList).map fun bytes => ⟨bytes.toArray⟩

end Lanes.QuotedPrintable
