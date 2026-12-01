/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Encoding.Float

/-!
`Lanes.Binary64` against Go's `strconv`: what `format` writes against `FormatFloat(x, 'g', -1,
64)`, and what `parse` reads against `ParseFloat`, on bit patterns and on decimals at and beside
the midpoints between two neighbours.
-/

namespace Tests.Oracle.Float

open Lanes Lanes.Binary64

def bigEndian (n : UInt64) : ByteArray :=
  ⟨((List.range 8).reverse.map fun i => (n >>> (8 * i).toUInt64).toUInt8).toArray⟩

def ofBigEndian (b : ByteArray) : UInt64 :=
  b.data.foldl (fun acc x => acc <<< 8 ||| x.toUInt64) 0

def hex (x : UInt64) : String := String.ofList (Digits.toChars 16 x.toNat)

def reads (text : String) (bits : UInt64) : Bool := parse text == some bits

def writes (bits : UInt64) (text : String) : Bool := format bits == text && reads text bits

/-- The largest finite magnitude. -/
def largest : Nat := infinity - 1

/-- The midpoint between the magnitude `b` and the next, in full: `highMid b * 2 ^ -1075`. -/
def midpoint (b : Nat) : String :=
  String.ofList (render (highMid b * 5 ^ 1075) (-1075))

def aboveMidpoint (b : Nat) : String :=
  String.ofList (render (highMid b * 5 ^ 1075 * 10 + 1) (-1076))

/-- The midpoint above one, then zeros and `last`, `maxBytes` bytes in all. -/
def atLimit (last : Char) : String :=
  let mid := (midpoint 0x3ff0000000000000).toList
  String.ofList (mid ++ zeros (maxBytes - mid.length - 1) ++ [last])

/-- The machine's own floats at each boundary, made by its arithmetic, with their bits and their
text. -/
def machine : List (Float × UInt64 × String) :=
  let tiny := Float.scaleB 1 (-1074)
  let normal := Float.scaleB 1 (-1022)
  let huge := Float.scaleB (2 - Float.scaleB 1 (-52)) 1023
  [(0, 0, "0"), (-0.0, 0x8000000000000000, "-0"), (tiny, 1, "5e-324"),
    (normal - tiny, 0x000fffffffffffff, "2.225073858507201e-308"),
    (normal, 0x0010000000000000, "2.2250738585072014e-308"),
    (huge, 0x7fefffffffffffff, "1.7976931348623157e+308"),
    (huge * 2, 0x7ff0000000000000, "+Inf"), (-huge * 2, 0xfff0000000000000, "-Inf")]

/-- A one, as a fraction of `maxBytes` bytes: zeros, a one, and the exponent that undoes them. -/
def longFraction : String :=
  let n := maxBytes - 8
  String.ofList ("0.".toList ++ zeros n ++ '1' :: 'e' :: Digits.toChars 10 (n + 1))

def nines (n : Nat) : List Char := List.replicate n '9'

/-- Texts of `bytes` bytes that are digits to the end: of a whole number, of a fraction, of an
exponent, and of a number divided by a power of ten as long. -/
def costly (bytes : Nat) : List (String × String) :=
  [("nines", String.ofList (nines bytes)),
    ("a fraction of nines", String.ofList ("0.".toList ++ nines (bytes - 2))),
    ("1e and nines", String.ofList ("1e".toList ++ nines (bytes - 2))),
    ("nines and e-4096", String.ofList (nines (bytes - 6) ++ "e-4096".toList))]

@[noinline] def parses (text : String) : Bool := (parse text).isSome

/-- Nanoseconds to parse `quarter` and `full`, each the fastest of `runs` runs taken in turn, so
that a busy machine slows both; `none` if a run refused its text. -/
def costs (quarter full : String) (runs : Nat := 31) : IO (Option (Nat × Nat)) := do
  let mut best : Option (Nat × Nat) := none
  for _ in [0:runs] do
    let t0 ← IO.monoNanosNow
    let readQuarter := parses quarter
    let t1 ← IO.monoNanosNow
    let readFull := parses full
    let t2 ← IO.monoNanosNow
    if !(readQuarter && readFull) then return none
    best := some (match best with
      | some (q, f) => (min q (t1 - t0), min f (t2 - t1))
      | none => (t1 - t0, t2 - t1))
  return best

def parseLimit_ms : Nat := 50

/-- Rule 5.13: the time `parse` takes at `maxBytes`, and at a quarter of it for the growth. A text
of digits is a big number, whose arithmetic (GMP's) grows as Karatsuba's, about `n ^ 1.58`: four
times the bytes take at most about nine times as long. A quadratic parser takes sixteen, so the limit
is eleven, with room on both sides for a busy machine. -/
def timeTests : IO (List (String × Bool)) := do
  let mut within := true
  let mut subquadratic := true
  for ((name, quarter), (_, full)) in (costly (maxBytes / 4)).zip (costly maxBytes) do
    let cost ← costs quarter full
    let shown := cost.elim "refused" fun (q, f) => s!"{f / 1000} µs, {quarter.utf8ByteSize} bytes in {q / 1000} µs"
    IO.eprintln s!"float: {name}: {full.utf8ByteSize} bytes parse in {shown}"
    within := within && full.utf8ByteSize == maxBytes && (parse (full.push '9')).isNone
      && cost.any fun (_, f) => f ≤ parseLimit_ms * 1000000
    subquadratic := subquadratic && cost.any fun (q, f) => f < 11 * q
  return [(s!"float: each costly text of maxBytes bytes is read within {parseLimit_ms} ms, and refused a byte longer", within),
    ("float: a costly text of maxBytes bytes takes under eleven times the time of one a quarter as long", subquadratic)]

def tests : List (String × Bool) :=
  [ ("float: zero, one, a tenth and their signs",
      writes 0 "0" && writes 0x8000000000000000 "-0" && writes 0x3ff0000000000000 "1"
        && writes 0x3fb999999999999a "0.1" && writes 0xbff8000000000000 "-1.5"),
    ("float: an exponent under -4 or from 6 is written, with two digits at least",
      writes 0x3f1a36e2eb1c432d "0.0001" && writes 0x3ee4f8b588e368f1 "1e-05"
        && writes 0x40f86a0000000000 "100000" && writes 0x412e848000000000 "1e+06"
        && writes 0x4132d687cccccccd "1.2345678e+06" && writes 0x7e37e43c8800759c "1e+300"),
    ("float: the smallest, the largest, and the smallest normal number",
      writes 1 "5e-324" && writes largest.toUInt64 "1.7976931348623157e+308"
        && writes 0x0010000000000000 "2.2250738585072014e-308"
        && writes 0x000fffffffffffff "2.225073858507201e-308"),
    ("float: infinities and NaN, whatever a NaN's payload",
      writes 0x7ff0000000000000 "+Inf" && writes 0xfff0000000000000 "-Inf"
        && reads "Inf" 0x7ff0000000000000 && writes nan "NaN" && format 0xfff0000000000001 == "NaN"),
    ("float: the shortest of several, and the nearest of the shortest",
      writes 0x44b52d02c7e14af6 "1e+23" && writes 0x3fd3333333333334 "0.30000000000000004"
        && writes 0x4340000000000000 "9.007199254740992e+15" && writes 0x0000000000000002 "1e-323"),
    ("float: of two shortest decimals as near, the one with an even last digit",
      writes 0x4310000000000001 "1.1258999068426242e+15" && writes 0x4310000000000003 "1.1258999068426248e+15"),
    ("float: a midpoint goes to the even neighbour, and a digit beside it to the nearer",
      reads "9007199254740993" 0x4340000000000000 && reads "9007199254740995" 0x4340000000000002
        && reads "1.00000000000000011102230246251565404236316680908203125" 0x3ff0000000000000
        && reads "1.00000000000000011102230246251565404236316680908203126" 0x3ff0000000000001
        && reads "1.00000000000000033306690738754696212708950042724609375" 0x3ff0000000000002
        && reads (midpoint 0) 0 && reads (aboveMidpoint 0) 1 && reads (midpoint 1) 2),
    ("float: past the midpoint above the largest number is an infinity",
      reads "1.7976931348623158e308" largest.toUInt64 && reads "1.7976931348623159e308" infinity.toUInt64
        && reads (midpoint largest) infinity.toUInt64 && reads "-1e400" 0xfff0000000000000
        && reads "1e99999999999999999999" infinity.toUInt64 && reads "0e99999999999999999999" 0
        && reads "1e-99999999999999999999" 0),
    ("float: an exponent at exponentBound and past it, and one as long as the text allows that counts",
      reads "1e8192" infinity.toUInt64 && reads "1e8193" infinity.toUInt64 && reads "1e-8192" 0
        && reads "1e-8193" 0 && reads "0e8193" 0 && longFraction.utf8ByteSize == maxBytes
        && reads longFraction 0x3ff0000000000000),
    ("float: a point at either end, a sign, an exponent in either case",
      reads ".5" 0x3fe0000000000000 && reads "5." 0x4014000000000000 && reads "+5" 0x4014000000000000
        && reads "5E-1" 0x3fe0000000000000 && reads "0005e+0" 0x4014000000000000),
    ("float: no digit, two points, an exponent with no digit, a blank and hex are refused",
      [".", "", "+", "e5", "1.2.3", "1e", "1e+", " 1", "1 ", "0x1p0", "1_0", "inf", "nan", "+NaN"].all
        fun s => parse s == none),
    ("float: a text over maxBytes bytes is refused",
      reads (String.ofList (zeros maxBytes)) 0 && parse (String.ofList (zeros (maxBytes + 1))) == none),
    ("float: a text of maxBytes bytes is read to its last digit",
      reads (atLimit '0') 0x3ff0000000000000 && reads (atLimit '1') 0x3ff0000000000001),
    ("float: a Float as text and back",
      Float.shortest 0.1 == "0.1" && Float.shortest (0.1 + 0.2) == "0.30000000000000004"
        && ((Float.parse? "2.5e-3").map (·.toBits)) == some (0.0025 : Float).toBits),
    ("float: the machine's own floats at each boundary have the model's bits, as text and back",
      (machine.all fun (x, bits, text) => x.toBits == bits && Float.shortest x == text
          && (Float.parse? text).map (·.toBits) == some bits)
        && Float.shortest (0 / 0) == "NaN" && (Float.parse? "NaN").map Float.isNaN == some true) ]

def answer (c : Case) : Answer :=
  match c.op with
  | "format" => some (.str (format (ofBigEndian c.input)))
  | "parse" => (String.fromUTF8? c.input).bind fun s =>
    (parse s).map fun x => .str (if infinity < x.toNat % 2 ^ 63 then "nan" else hex x)
  | _ => none

/-- A magnitude: any, a subnormal, a power of two or a number of few digits, or one beside. -/
def magnitude : Gen Nat := do
  let b ← match ← Gen.below 6 with
    | 0 => Gen.below (2 ^ 52)
    | 1 => return (← Gen.below 2047) * 2 ^ 52
    | 2 => return ofDecimal (← Gen.below (10 ^ (1 + (← Gen.below 17)))) ((← Gen.below 660) - 340 : Int)
    | 3 => Gen.pick [0, 1, 2 ^ 52 - 1, 2 ^ 52, largest, infinity, infinity + 1, 2 ^ 63 - 1]
    | _ => Gen.below (2 ^ 63)
  return (b + (← Gen.pick [0, 0, 0, 1, 2, 2 ^ 63 - 1, 2 ^ 63 - 2])) % 2 ^ 63

def bits : Gen UInt64 := return ((← magnitude) + (← Gen.pick [0, 2 ^ 63])).toUInt64

/-- The last digit one more or one less, or a digit more: just off a midpoint. -/
def beside (digits : Nat) (exponent : Int) : Gen (Nat × Int) := do
  match ← Gen.below 4 with
  | 0 => return (digits + 1, exponent)
  | 1 => return (digits - 1, exponent)
  | 2 => return (digits * 10 + (← Gen.pick [1, 9]), exponent - 1)
  | _ => return (digits, exponent)

def decimal : Gen String := do
  let (digits, exponent) ← match ← Gen.below 6 with
    | 0 => beside (highMid (← magnitude) * 5 ^ 1075) (-1075)
    | 5 => pure (scaled ((← magnitude) % infinity) * 5 ^ 1074, (-1074 : Int))
    | 1 => let (d, e) := shortest (← magnitude); beside d e
    | 2 => pure (← Gen.below (10 ^ (1 + (← Gen.below 40))), ((← Gen.below 700) - 360 : Int))
    | 3 => pure (← Gen.below (10 ^ (1 + (← Gen.below 20))), ((← Gen.below 40) - 20 : Int))
    | _ => let (d, e) := shortest (← magnitude); pure (d, e)
  let s := String.ofList (render digits exponent)
  match ← Gen.below 8 with
  | 0 => return "-" ++ s
  | 1 => return toString digits ++ "e" ++ toString exponent
  | 2 => return "0." ++ toString digits ++ "E" ++ toString (exponent + (toString digits).length)
  | _ => return s

/-- A decimal at a bound: an exponent at `exponentBound` or one to either side, or a fraction of
many zeros with the exponent that undoes them. -/
def atBound : Gen String := do
  let digits ← Gen.below (10 ^ (1 + (← Gen.below 20)))
  match ← Gen.below 3 with
  | 0 => return s!"{digits}e{exponentBound + (← Gen.below 3) - 1}"
  | 1 => return s!"{digits}e-{exponentBound + (← Gen.below 3) - 1}"
  | _ =>
    let n ← Gen.below (maxBytes - 40)
    return String.ofList ("0.".toList ++ zeros n) ++ s!"{digits}e{n + (← Gen.below 40)}"

def alphabet : List Char := "0123456789.eE+-_xpinfINFaNty ".toList

def spellings : List String :=
  ["NaN", "nan", "Inf", "+Inf", "-Inf", "inf", "-INF", "Infinity", "+infinity", "infinit", "+NaN",
    "0x1p-2", "0X1.8P1", "1_000", "1__0", "_1", "1e1_0", ".", "+.", ".e1", "1e", "1e+", "1.e1", "+.5",
    "0e0", "-0", "00012", "1e400", "-1e400", "1e-400", "1e99999999999999999999", "0e99999999999999999999"]

def case : Gen Case := do
  match ← Gen.below 10 with
  | 0 | 1 | 2 | 3 => return ⟨"format", bigEndian (← bits)⟩
  | 4 => return text (← Gen.pick spellings) "parse"
  | 5 => return text (← Gen.mutate alphabet (← decimal)) "parse"
  | 6 => return text (← Gen.text alphabet 10) "parse"
  | 7 => return text (← if ← Gen.chance 20 then atBound else decimal) "parse"
  | _ => return text (← decimal) "parse"

def lowercase (s : String) : String := String.ofList (s.toList.map Char.toLower)

def unsigned (s : String) : String :=
  match s.toList with
  | '+' :: cs | '-' :: cs => String.ofList cs
  | _ => s

/-- What Go reads in place of a text with over 800 digits before the point, when it reads it
digit by digit: its `decimal` keeps 800 digits and whether a later one was not zero, and takes
the 800 for the whole number. -/
def goTruncated (s : String) : Option String :=
  let cs := (unsigned s).toList
  let whole := (cs.takeWhile digit).dropWhile (· == '0')
  let (fraction, rest) := match cs.dropWhile digit with
    | '.' :: rest => (rest.takeWhile digit, rest.dropWhile digit)
    | rest => ([], rest)
  if whole.length ≤ 800 then none
  else
    let sticky := (whole.drop 800 ++ fraction).any (· != '0')
    some ((if s.startsWith "-" then "-" else "") ++ String.ofList (whole.take 800)
      ++ (if sticky then ".1" else "") ++ String.ofList rest)

def package : Package where
  name := "float"
  edges := [1, largest.toUInt64, 0x0010000000000000, 0x000fffffffffffff, 0x8000000000000000, nan,
      0xfff0000000000000, 0x44b52d02c7e14af6, 0x4340000000000000, 0x412e848000000000].map (⟨"format", bigEndian ·⟩)
    ++ [midpoint 0, aboveMidpoint 0, midpoint largest, aboveMidpoint largest, midpoint (2 ^ 52 - 1), "1.7976931348623158e308",
      "9007199254740993", String.ofList (zeros (maxBytes + 1)), atLimit '1', longFraction,
      String.ofList (nines maxBytes), String.ofList ("1e".toList ++ nines (maxBytes - 2)),
      String.ofList ("1e-".toList ++ nines (maxBytes - 3)), "1e8192", "1e8193", "1e-8192", "1e-8193",
      "0e8193"].map (text · "parse")
    ++ spellings.map (text · "parse")
  case := case
  answer := answer
  known c go :=
    match c.op == "parse" && (answer c).isNone && go.isSome, String.fromUTF8? c.input with
    | true, some s =>
      if maxBytes < s.utf8ByteSize then some "ours refuses a text over 4096 bytes, Go has no bound"
      else if ["inf", "infinity", "nan"].contains (lowercase (unsigned s)) then
        some "Go reads inf, infinity and nan in any case; ours Inf and NaN as they are written"
      else if s.contains '_' then some "Go reads an underscore between digits"
      else if (lowercase s).contains 'x' then some "Go reads hexadecimal floats"
      else none
    | false, some s =>
      if c.op == "parse" && (goTruncated s).any fun kept => answer (text kept "parse") == go then
        some "Go takes the first 800 of more digits before the point for the whole number"
      else none
    | _, _ => none

end Tests.Oracle.Float
