/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Unicode.Precis.Context

/-! PRECIS against `precis_i18n`, and `Unicode.bidiClassOf` against Python's
`unicodedata.bidirectional`: the properties over every code point, and the contextual rules and
the Bidi Rule on generated strings. Strings are written as code points. -/

namespace Tests.Oracle.Precis

open Lanes Lanes.Unicode Lanes.Unicode.Precis

def codePoints : Nat := 0x110000

def str (codes : List Nat) : String := String.ofList (codes.map Char.ofNat)

def propertyName : Property → String
  | .pvalid => "PVALID"
  | .freePval => "FREE_PVAL"
  | .contextJ => "CONTEXTJ"
  | .contextO => "CONTEXTO"
  | .disallowed => "DISALLOWED"
  | .unassigned => "UNASSIGNED"

def pointOps : List (String × (Nat → String)) :=
  [("derived", fun c => propertyName (derivedProperty c)),
    ("bidi", fun c => ((bidiClassOf c).map (·.abbreviation)).getD "-"),
    ("marks", fun c => marks.get.get "" c)]

/-- The values of `count` code points from `start`, as `PVALID94 DISALLOWED33`: each run and its
length. -/
def valueRuns (value : Nat → String) (start count : Nat) : String :=
  let runs := (List.range count).foldl (init := ([] : List (String × Nat))) fun runs i =>
    let v := value (start + i)
    match runs with
    | (last, n) :: rest => if last == v then (last, n + 1) :: rest else (v, 1) :: runs
    | [] => [(v, 1)]
  " ".intercalate (runs.reverse.map fun (v, n) => v ++ toString n)

/-- A case is `start count` in decimal. -/
def pointAnswer (c : Case) : Answer :=
  match pointOps.lookup c.op,
    (String.fromUTF8? c.input).map (·.splitOn " " |>.map String.toNat?) with
  | some value, some [some start, some count] =>
    if start + count ≤ codePoints then some (.str (valueRuns value start count)) else none
  | _, _ => none

def blockSize : Nat := 0x1000

/-- Every code point under every op, a block to a case. -/
def everyPoint : List Case :=
  pointOps.flatMap fun (op, _) =>
    (List.range (codePoints / blockSize)).map fun i => text s!"{blockSize * i} {blockSize}" op

def pointCase : Gen Case := do
  let plane ← if ← Gen.chance 80 then Gen.below 2 else Gen.below 17
  let start := 0x10000 * plane + (← Gen.below 0x10000)
  return text s!"{start} {min (← Gen.below 256) (codePoints - start)}"
    (← Gen.pick (pointOps.map (·.1)))

def points : Package where
  name := "precis-points"
  reference := .python "precis"
  edges := everyPoint ++ pointOps.flatMap fun (op, _) =>
    ["0 0", "55295 2", "1114111 1", "1114112 0", "0 1114113", "A"].map (text · op)
  case := pointCase
  answer := pointAnswer
  shrinks := false
  recorded := 900
  answers := "points.jsonl"

def contextHoldsFrom (whole : Whole) (before : List Char) : List Char → Bool
  | [] => true
  | c :: after =>
    (derivedProperty c.toNat ∉ [.contextJ, .contextO] || contextRule whole before c after)
      && contextHoldsFrom whole (c :: before) after

/-- Every character that needs a contextual rule passes it. -/
def contextHolds (s : String) : Bool := contextHoldsFrom (.of s.toList) [] s.toList

def ruleAnswer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "rtl", some s => some (.bool (rightToLeft s.toList))
  | "bidirule", some s => if s.isEmpty then none else some (.bool (bidiRule s.toList))
  | "context", some s => some (.bool (contextHolds s))
  | _, _ => none

def zwnj : Nat := 0x200C
def zwj : Nat := 0x200D
def middleDot : Nat := 0x00B7
def keraia : Nat := 0x0375
def geresh : Nat := 0x05F3
def gershayim : Nat := 0x05F4
def katakanaMiddleDot : Nat := 0x30FB
def virama : Nat := 0x094D
def ka : Nat := 0x0915
def beh : Nat := 0x0628
def alef : Nat := 0x0627
def fatha : Nat := 0x064E
def phagsPaSuperfixed : Nat := 0xA872
def arabicThree : Nat := 0x0663
def extendedFive : Nat := 0x06F5
def alpha : Nat := 0x03B1
def hebrewAlef : Nat := 0x05D0
def dagesh : Nat := 0x05BC
def hiraganaA : Nat := 0x3042
def katakanaA : Nat := 0x30A2
def han : Nat := 0x65E5
def acute : Nat := 0x0301
def rightToLeftIsolate : Nat := 0x2067

/-- Characters the rules name or test for: each code point with a contextual rule, and one or
more of each joining type, script, virama and bidi class the rules read. -/
def ruleChars : List Char :=
  "la1-.+% ".toList ++ [zwnj, zwj, middleDot, keraia, geresh, gershayim, katakanaMiddleDot, virama,
    0x0D4D, ka, beh, alef, fatha, 0x0670, phagsPaSuperfixed, 0x0640, 0x0660, arabicThree, 0x0669,
    0x06F0, extendedFive, 0x06F9, alpha, 0x03A3, hebrewAlef, dagesh, hiraganaA, katakanaA, han,
    acute, 0x00A0, rightToLeftIsolate].map Char.ofNat

def blockChar : Gen Char := do
  let block ← Gen.pick [0x0000, 0x0080, 0x0370, 0x0590, 0x0600, 0x0700, 0x0900, 0x0D00, 0x1800,
    0x2000, 0x3000, 0xA840, 0xFB00, 0xFE70, 0xFF00, 0x10800, 0x10A00, 0x1E900]
  return Char.ofNat (block + (← Gen.below 0x100))

def ruleChar : Gen Char := do
  match ← Gen.below 10 with
  | 0 => return Char.ofNat (← Gen.below codePoints)
  | 1 | 2 => blockChar
  | _ => Gen.pick ruleChars

def ruleText : Gen String := return String.ofList (← Gen.list (← Gen.below 7) ruleChar)

def ruleCase : Gen Case := return text (← ruleText) (← Gen.pick ["rtl", "bidirule", "context"])

/-- Appendix A's rules, each where it holds and where it fails. -/
def contextExamples : List (List Nat × Bool) :=
  let l := 'l'.toNat
  let a := 'a'.toNat
  [([ka, virama, zwnj], true), ([ka, zwnj], false), ([zwnj], false),
    ([beh, zwnj, beh], true), ([beh, fatha, zwnj, fatha, alef], true),
    ([phagsPaSuperfixed, zwnj, beh], true), ([alef, zwnj, beh], false), ([beh, zwnj], false),
    ([beh, zwnj, phagsPaSuperfixed], false), ([beh, zwnj, a], false), ([beh, a, zwnj, beh], false),
    ([ka, virama, zwj], true), ([ka, zwj], false), ([beh, zwj, beh], false), ([zwj], false),
    ([l, middleDot, l], true), ([l, middleDot], false), ([middleDot, l], false),
    ([a, middleDot, l], false), ([l, middleDot, a], false), (['L'.toNat, middleDot, l], false),
    ([keraia, alpha], true), ([keraia, a], false), ([alpha, keraia], false),
    ([hebrewAlef, geresh], true), ([a, geresh], false), ([geresh, hebrewAlef], false),
    ([hebrewAlef, gershayim], true), ([alpha, gershayim], false), ([gershayim], false),
    ([katakanaA, katakanaMiddleDot], true), ([katakanaMiddleDot, hiraganaA], true),
    ([a, katakanaMiddleDot, han], true), ([a, katakanaMiddleDot], false),
    ([arabicThree, a, 0x0669], true), ([extendedFive, a, 0x06F0], true),
    ([arabicThree, a, extendedFive], false), ([extendedFive, arabicThree], false)]

/-- RFC 5893 §2's conditions, each where it holds and where it fails. -/
def bidiExamples : List (List Nat × Bool) :=
  let a := 'a'.toNat
  let one := '1'.toNat
  let hyphen := '-'.toNat
  [([a], true), ([hebrewAlef], true), ([beh], true),
    ([one, a], false), ([hyphen, a], false), ([acute, a], false), ([arabicThree, beh], false),
    ([hebrewAlef, a], false), ([hebrewAlef, rightToLeftIsolate, beh], false),
    ([hebrewAlef, hyphen, one, '.'.toNat, '+'.toNat, '%'.toNat, 0xAD, dagesh, beh], true),
    ([hebrewAlef, one], true), ([hebrewAlef, arabicThree], true),
    ([hebrewAlef, dagesh, dagesh], true), ([hebrewAlef, hyphen], false),
    ([hebrewAlef, hyphen, dagesh], false),
    ([hebrewAlef, one, arabicThree], false), ([hebrewAlef, arabicThree, one], false),
    ([hebrewAlef, one, one], true), ([hebrewAlef, arabicThree, 0x0669], true),
    ([a, hebrewAlef], false), ([a, arabicThree], false), ([a, rightToLeftIsolate, a], false),
    ([a, hyphen, one, '.'.toNat, '+'.toNat, '%'.toNat, 0xAD, acute, a], true),
    ([a, one], true), ([a, acute, acute], true), ([a, hyphen], false), ([a, hyphen, acute], false),
    ([a, 0x0378], false)]

def rules : Package where
  name := "precis-rules"
  reference := .python "precis"
  edges := contextExamples.map (fun (s, _) => text (str s) "context")
    ++ bidiExamples.flatMap (fun (s, _) => [text (str s) "bidirule", text (str s) "rtl"])
    ++ ["rtl", "bidirule", "context"].map (text "")
  case := ruleCase
  answer := ruleAnswer
  answers := "rules.jsonl"

def property (codePoint : Nat) : String := propertyName (derivedProperty codePoint)

def tests : List (String × Bool) :=
  [ ("precis: the derived property of a code point from each category of RFC 8264 §9",
      [(0x00DF, "PVALID"), (middleDot, "CONTEXTO"), (0x0640, "DISALLOWED"),
        (0x0378, "UNASSIGNED"), (0xFFFF, "DISALLOWED"), (0x21, "PVALID"), (0x7E, "PVALID"),
        (0x20, "FREE_PVAL"), (0x7F, "DISALLOWED"), (zwnj, "CONTEXTJ"), (zwj, "CONTEXTJ"),
        (0x1100, "DISALLOWED"), (0x00AD, "DISALLOWED"), (0xFDD0, "DISALLOWED"),
        (0x0A, "DISALLOWED"), (0x2163, "FREE_PVAL"), (0xFF41, "FREE_PVAL"), (0x00E9, "PVALID"),
        (0x45, "PVALID"), (han, "PVALID"), (acute, "PVALID"), (arabicThree, "CONTEXTO"),
        (0x01C5, "FREE_PVAL"), (0x1F88, "FREE_PVAL"), (0x16EE, "FREE_PVAL"), (0x20DD, "FREE_PVAL"),
        (0x00A0, "FREE_PVAL"), (0x1680, "FREE_PVAL"), (0x221E, "FREE_PVAL"), (0x2666, "FREE_PVAL"),
        (0x00A1, "FREE_PVAL"), (0xE000, "DISALLOWED"), (0xD800, "DISALLOWED"),
        (codePoints, "UNASSIGNED")].all fun (codePoint, name) => property codePoint == name),
    ("precis: the exceptions are RFC 5892 §2.6's forty-one, each once",
      exceptions.length == 41 && (exceptions.map (·.1)).eraseDups.length == 41
        && (exceptions.filter (·.2 == .pvalid)).length == 6
        && (exceptions.filter (·.2 == .contextO)).length == 25
        && (exceptions.filter (·.2 == .disallowed)).length == 10),
    ("precis: the runs of marks and of bidi classes cover every code point, and none is empty",
      ((markRuns ()).map (·.1)).sum == codePoints && (markRuns ()).all (0 < ·.1)
        && ((bidiClassRuns ()).map (·.1)).sum == codePoints && (bidiClassRuns ()).all (0 < ·.1)),
    ("precis: every line of the bidi table names a class or is -, and its neighbours another",
      let names := (bidiClassText.splitOn "\n").map fun line => (line.splitOn " ").getD 1 ""
      names.all (fun name => name == "-" || (BidiClass.ofAbbreviation? name).isSome)
        && (names.zip (names.drop 1)).all fun (a, b) => a != b),
    ("precis: each bidi class reads back from its abbreviation",
      BidiClass.abbreviations.all fun (name, bidiClass) =>
        bidiClass.abbreviation == name && BidiClass.ofAbbreviation? name == some bidiClass),
    ("precis: every mark of the table is one the library reads",
      (markRuns ()).all fun (_, marks) =>
        marks == "-" || marks.toList.all "icjvLDRTghk".toList.contains),
    ("precis: each contextual rule of RFC 5892 appendix A, where it holds and where it fails",
      contextExamples.all fun (s, holds) => contextHolds (str s) == holds),
    ("precis: each condition of the Bidi Rule, where it holds and where it fails",
      bidiExamples.all fun (s, holds) => bidiRule (str s).toList == holds),
    ("precis: a string is right to left when it has a character of class R, AL or AN",
      [[hebrewAlef], [beh], [arabicThree]].all (fun s => rightToLeft (str ('a'.toNat :: s)).toList)
        && !rightToLeft (str ['a'.toNat, '1'.toNat, extendedFive, '-'.toNat]).toList
        && !rightToLeft [] && !bidiRule []) ]

end Tests.Oracle.Precis
