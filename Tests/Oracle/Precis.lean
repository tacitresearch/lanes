/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Unicode.BidiClass
import Lanes.Lib.Unicode.Precis.Property

/-! PRECIS against `precis_i18n`, and `Unicode.bidiClassOf` against Python's
`unicodedata.bidirectional`: the properties over every code point. -/

namespace Tests.Oracle.Precis

open Lanes Lanes.Unicode Lanes.Unicode.Precis

def codePoints : Nat := 0x110000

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

def property (c : Char) : String := propertyName (derivedProperty c.toNat)

def tests : List (String × Bool) :=
  [ ("precis: the derived property of a code point from each category of RFC 8264 §9",
      property 'ß' == "PVALID" && property '·' == "CONTEXTO" && property 'ـ' == "DISALLOWED"
        && property '͸' == "UNASSIGNED" && property '￿' == "DISALLOWED"
        && property '!' == "PVALID" && property '~' == "PVALID" && property ' ' == "FREE_PVAL"
        && property '\u007F' == "DISALLOWED" && property '‌' == "CONTEXTJ"
        && property '‍' == "CONTEXTJ" && property 'ᄀ' == "DISALLOWED"
        && property '­' == "DISALLOWED" && property '﷐' == "DISALLOWED"
        && property '\n' == "DISALLOWED" && property 'Ⅳ' == "FREE_PVAL"
        && property 'ａ' == "FREE_PVAL" && property 'é' == "PVALID" && property 'E' == "PVALID"
        && property '日' == "PVALID" && property '́' == "PVALID" && property '٣' == "CONTEXTO"
        && property 'ǅ' == "FREE_PVAL" && property 'ᾈ' == "FREE_PVAL"
        && property 'ᛮ' == "FREE_PVAL" && property '⃝' == "FREE_PVAL"
        && property ' ' == "FREE_PVAL" && property ' ' == "FREE_PVAL"
        && property '∞' == "FREE_PVAL" && property '♦' == "FREE_PVAL" && property '¡' == "FREE_PVAL"
        && property '' == "DISALLOWED" && propertyName (derivedProperty 0xD800) == "DISALLOWED"
        && propertyName (derivedProperty codePoints) == "UNASSIGNED"),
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
      (markRuns ()).all fun (_, marks) => marks == "-" || marks.toList.all "icjvLDRTghk".toList.contains) ]

end Tests.Oracle.Precis
