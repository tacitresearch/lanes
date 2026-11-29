/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Digits

/-!
# Floats as decimals

A binary64 number (IEEE 754) written as the shortest decimal that reads back as the same bits
(`Binary64.format`), and a decimal read as the nearest binary64, ties to even
(`Binary64.parse`). Lean's `Float` is opaque to proofs, so everything is stated on the bits:
`Float.shortest` and `Float.parse?` only convert.

The spec is `scaled`, the number a magnitude (the bits without the sign) denotes in units of
`2 ^ -1074`, and `Nearest`, which says that a fraction lies between the midpoints to the two
neighbours of a magnitude. Magnitudes are ordered as their numbers are, and the magnitude of
infinity is the next after the largest finite one, so `Nearest` covers overflow too. The
arithmetic is exact, on `Nat`. `Lanes/Lib/Encoding/FloatSound.lean` proves that `nearest` is
`Nearest`, and that `parse` reads back what `format` writes.

The text is what Go's `strconv.FormatFloat(x, 'g', -1, 64)` writes (`oracles/go/float`).
-/

@[expose] public section

namespace Lanes.Binary64

/-! ## What the bits mean -/

/-- The magnitude of infinity. Every smaller one is finite, every larger one a NaN. -/
def infinity : Nat := 0x7ff0000000000000

def nan : UInt64 := 0x7ff8000000000000

/-- The power of two a magnitude's significand is multiplied by, counted from the subnormals'. -/
def shift (b : Nat) : Nat := b / 2 ^ 52 - 1

/-- A magnitude's significand, with the leading bit of a normal number. -/
def significand (b : Nat) : Nat := b - shift b * 2 ^ 52

/-- The number a magnitude denotes, in units of `2 ^ -1074`. -/
def scaled (b : Nat) : Nat := significand b * 2 ^ shift b

/-- Twice the midpoint between a magnitude and the one below, in units of `2 ^ -1074`. -/
def lowMid (b : Nat) : Nat := scaled (b - 1) + scaled b

def highMid (b : Nat) : Nat := scaled b + scaled (b + 1)

/-- `p / q`, in units of `2 ^ -1074`, rounds to the magnitude `b` (IEEE 754 §4.3.1,
roundTiesToEven): it is no farther from `b` than a midpoint, and at a midpoint `b` is even. -/
structure Nearest (p q b : Nat) : Prop where
  low : lowMid b * q ≤ 2 * p
  high : 2 * p ≤ highMid b * q
  tie : b % 2 = 1 → lowMid b * q ≠ 2 * p ∧ 2 * p ≠ highMid b * q

/-! ## From a decimal -/

/-- The largest magnitude that denotes at most `n`. -/
def floor (n : Nat) : Nat :=
  let s := n.log2 - 52
  s * 2 ^ 52 + n / 2 ^ s

def nearest (p q : Nat) : Nat :=
  let b := floor (p / q)
  if highMid b * q < 2 * p ∨ (highMid b * q = 2 * p ∧ b % 2 = 1) then b + 1 else b

/-- One, in `scaled`'s units. -/
def one : Nat := 2 ^ 1074

/-- The magnitude nearest `digits * 10 ^ exponent`: infinity past the largest finite one. -/
def ofDecimal (digits : Nat) (exponent : Int) : Nat :=
  min infinity (nearest (digits * 10 ^ exponent.toNat * one) (10 ^ (-exponent).toNat))

/-! ## To a decimal -/

/-- A quarter of the gap from `b` to the next magnitude, `2 ^ (shift b - 1076)`, in units of
`10 ^ -(1076 - shift b)`, the coarsest power of ten that divides it. -/
def quarter (b : Nat) : Nat := 2 ^ (shift b - 1076) * 5 ^ (1076 - shift b)

/-- The midpoint below `b`, in quarters of the gap above: the gap below a power of two is half
the gap above. -/
def lowQuarters (b : Nat) : Nat :=
  if significand b = 2 ^ 52 ∧ 0 < shift b then 4 * significand b - 1 else 4 * significand b - 2

/-- The numbers that round to the magnitude `b`, in `quarter`'s units: the least and the greatest
that are whole, and `b`'s own between. A midpoint rounds to `b` when `b` is even. -/
def interval (b : Nat) : Nat × Nat × Nat :=
  (lowQuarters b * quarter b + b % 2, 4 * significand b * quarter b,
    (4 * significand b + 2) * quarter b - b % 2)

/-- A power of ten no larger than `quarter b`, so that `trim` starts near its answer. -/
def start (b : Nat) : Nat := 3 * ((shift b - 1076) / 10) + 9 * ((1076 - shift b) / 13)

/-- The largest `k` from `j` up with a positive multiple of `10 ^ k` in `[low, high]`, given
one of `10 ^ j`. -/
def trim (low high j : Nat) : Nat :=
  if _h : 10 ^ (j + 1) ≤ high ∧ (low + 10 ^ (j + 1) - 1) / 10 ^ (j + 1) ≤ high / 10 ^ (j + 1) then
    trim low high (j + 1)
  else j
termination_by high - j
decreasing_by
  have : j + 1 < 10 ^ (j + 1) := Nat.lt_pow_self (by decide)
  omega

/-- The multiple of `10 ^ j` in `[low, high]` nearest `centre`, ties to even, in units of
`10 ^ j`. -/
def pick (low centre high j : Nat) : Nat :=
  let p := 10 ^ j
  let d := centre / p
  let r := centre % p
  let d := if p < 2 * r ∨ (p = 2 * r ∧ d % 2 = 1) then d + 1 else d
  max ((low + p - 1) / p) (min (high / p) d)

/-- The digits and the exponent of the shortest decimal that rounds to the magnitude `b`, the
nearest to `b` of those, for a `b` that is finite and not zero. -/
def shortest (b : Nat) : Nat × Int :=
  let (low, centre, high) := interval b
  let j := trim low high (start b)
  (pick low centre high j, (j : Int) - (1076 - shift b : Nat))

/-! ## Text -/

/-- The exponent of the first digit from which a number is written with an exponent, as Go's
`%g` does at its shortest. -/
def exponentFrom : Int := 6

def zeros (n : Nat) : List Char := List.replicate n '0'

/-- `e-07`, `e+21`, `e+300`: two digits at least. -/
def renderExponent (e : Int) : List Char :=
  'e' :: (if e < 0 then '-' else '+') :: zeros (2 - (Digits.toChars 10 e.natAbs).length)
    ++ Digits.toChars 10 e.natAbs

/-- Digits, a point before the fraction if there is one, and what follows. -/
def layout (whole fraction tail : List Char) : List Char :=
  whole ++ (if fraction = [] then [] else '.' :: fraction) ++ tail

/-- `digits * 10 ^ exponent` as Go's `%g` writes it: `1.5e+25` when the first digit's exponent
is under -4 or from `exponentFrom`, and `0.00015`, `1.5` or `1500` otherwise. -/
def render (digits : Nat) (exponent : Int) : List Char :=
  let ds := Digits.toChars 10 digits
  let point : Int := ds.length + exponent
  if point < -3 ∨ exponentFrom < point then layout (ds.take 1) (ds.drop 1) (renderExponent (point - 1))
  else if point ≤ 0 then layout ['0'] (zeros (-point).toNat ++ ds) []
  else layout (ds.take point.toNat ++ zeros (point.toNat - ds.length)) (ds.drop point.toNat) []

def formatMagnitude (b : Nat) : List Char :=
  if b = 0 then ['0']
  else if b = infinity then "Inf".toList
  else render (shortest b).1 (shortest b).2

/-- `NaN`, `+Inf`, `-Inf`, `-0`, and otherwise the shortest decimal that `parse` reads as `x`. -/
def format (x : UInt64) : String :=
  let b := x.toNat % 2 ^ 63
  if infinity < b then "NaN"
  else if 2 ^ 63 ≤ x.toNat then String.ofList ('-' :: formatMagnitude b)
  else if b = infinity then String.ofList ('+' :: formatMagnitude b)
  else String.ofList (formatMagnitude b)

/-- The longest text `parse` reads, in bytes. A binary64 in full is under 770 digits. -/
def maxLength : Nat := 4096

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The largest exponent read as it is written: every text of `maxLength` digits is zero or
infinite from here on, in either direction. -/
def exponentBound : Nat := 2 * maxLength

/-- What follows the digits: nothing, or `e` or `E`, a sign if any, and digits. -/
def parseExponent : List Char → Option Int
  | [] => some 0
  | c :: rest =>
    if c = 'e' ∨ c = 'E' then
      let negative := rest.head? = some '-'
      let ds := if negative ∨ rest.head? = some '+' then rest.tail else rest
      if ds = [] then none
      else (Digits.ofChars? 10 ds).map fun n =>
        if negative then -(min n exponentBound : Nat) else (min n exponentBound : Nat)
    else none

/-- Digits with a point among them or none, at least one digit, and an exponent or none: the
digits as a number and the power of ten it is multiplied by. -/
def parseDecimal (cs : List Char) : Option (Nat × Int) :=
  let whole := cs.takeWhile digit
  let afterWhole := cs.dropWhile digit
  let pointed := afterWhole.head? = some '.'
  let fraction := if pointed then afterWhole.tail.takeWhile digit else []
  let rest := if pointed then afterWhole.tail.dropWhile digit else afterWhole
  if whole ++ fraction = [] then none
  else (parseExponent rest).bind fun exponent =>
    (Digits.ofChars? 10 (whole ++ fraction)).map fun digits => (digits, exponent - fraction.length)

def parseMagnitude (cs : List Char) : Option Nat :=
  if cs = "Inf".toList then some infinity
  else (parseDecimal cs).map fun (digits, exponent) => ofDecimal digits exponent

def parseChars (cs : List Char) : Option UInt64 :=
  if cs = "NaN".toList then some nan
  else if cs.head? = some '-' then (parseMagnitude cs.tail).map fun b => (2 ^ 63 + b).toUInt64
  else if cs.head? = some '+' then (parseMagnitude cs.tail).map Nat.toUInt64
  else (parseMagnitude cs).map Nat.toUInt64

/-- The bits of the binary64 nearest a decimal, ties to even: a sign or none, then `Inf`, or
digits with a point or none and an exponent or none (`1`, `1.5`, `.5`, `5.`, `1e-7`, `1.5E+300`);
or `NaN`. A decimal past the largest finite number is an infinity. Refused past `maxLength`. -/
def parse (s : String) : Option UInt64 :=
  if maxLength < s.utf8ByteSize then none else parseChars s.toList

end Lanes.Binary64

namespace Lanes

/-- The shortest decimal that `Float.parse?` reads as `x`. -/
def Float.shortest (x : Float) : String := Binary64.format x.toBits

def Float.parse? (s : String) : Option Float := (Binary64.parse s).map Float.ofBits

end Lanes
