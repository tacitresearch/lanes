/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Unicode.GeneralCategory

/-! `Unicode.generalCategoryOf` against Python's `unicodedata.category`, over every code point. -/

namespace Tests.Oracle.GeneralCategory

open Lanes Lanes.Unicode

def codePoints : Nat := 0x110000

/-- The categories of `count` code points from `start`, as `Lu26 Ps1`: each run and its length. -/
def categoryRuns (start count : Nat) : String :=
  let runs := (List.range count).foldl (init := ([] : List (GeneralCategory × Nat))) fun runs i =>
    let category := generalCategoryOf (start + i)
    match runs with
    | (last, n) :: rest => if last = category then (last, n + 1) :: rest else (category, 1) :: runs
    | [] => [(category, 1)]
  " ".intercalate (runs.reverse.map fun (category, n) => category.abbreviation ++ toString n)

/-- A case is `start count` in decimal. -/
def answer (c : Case) : Answer :=
  match c.op, (String.fromUTF8? c.input).map (·.splitOn " " |>.map String.toNat?) with
  | "category", some [some start, some count] =>
    if start + count ≤ codePoints then some (.str (categoryRuns start count)) else none
  | _, _ => none

def range (start count : Nat) : Case := text s!"{start} {count}" "category"

def category (c : Char) : String := (generalCategory c).abbreviation

def tests : List (String × Bool) :=
  [ ("general category: letters, marks, numbers, punctuation, symbols, separators and others",
      category 'A' == "Lu" && category 'a' == "Ll" && category 'ǅ' == "Lt" && category 'ʰ' == "Lm"
        && category '日' == "Lo" && category '́' == "Mn" && category 'ः' == "Mc"
        && category '⃝' == "Me" && category '7' == "Nd" && category 'Ⅷ' == "Nl"
        && category '½' == "No" && category '_' == "Pc" && category '-' == "Pd"
        && category '(' == "Ps" && category ')' == "Pe" && category '«' == "Pi"
        && category '»' == "Pf" && category '!' == "Po" && category '+' == "Sm"
        && category '€' == "Sc" && category '^' == "Sk" && category '©' == "So"
        && category ' ' == "Zs" && category ' ' == "Zl" && category ' ' == "Zp"
        && category '\n' == "Cc" && category '‍' == "Cf" && category '' == "Co"
        && category '͸' == "Cn" && category '😀' == "So"),
    ("general category: a surrogate is Cs, and a number that is no code point is Cn",
      generalCategoryOf 0xD800 == .Cs && generalCategoryOf 0xDFFF == .Cs
        && generalCategoryOf 0x10FFFF == .Cn && generalCategoryOf codePoints == .Cn
        && generalCategoryOf (2 ^ 64) == .Cn),
    ("general category: the runs cover every code point, and none is empty",
      ((generalCategoryRuns ()).map (·.1)).sum == codePoints
        && (generalCategoryRuns ()).all (0 < ·.1)),
    ("general category: every line of the table names a category, and its neighbours another",
      let names := (generalCategoryText.splitOn "\n").map fun line => (line.splitOn " ").getD 1 ""
      names.all (GeneralCategory.ofAbbreviation? · |>.isSome)
        && (names.zip (names.drop 1)).all fun (a, b) => a != b),
    ("general category: each category reads back from its abbreviation",
      GeneralCategory.abbreviations.all fun (name, category) =>
        category.abbreviation == name && GeneralCategory.ofAbbreviation? name == some category) ]

def blockSize : Nat := 0x1000

/-- Every code point, a block to a case. -/
def every : List Case :=
  (List.range (codePoints / blockSize)).map fun i => range (blockSize * i) blockSize

def case : Gen Case := do
  let plane ← if ← Gen.chance 80 then Gen.below 2 else Gen.below 17
  let start := 0x10000 * plane + (← Gen.below 0x10000)
  return range start (min (← Gen.below 256) (codePoints - start))

def package : Package where
  name := "category"
  reference := .python "unicode"
  edges := every ++ [range 0 0, range 0xD7FF 2, range 0x10FFFF 1, range codePoints 0,
    text "0 1114113" "category", text "A" "category"]
  case := case
  answer := answer
  shrinks := false
  recorded := 400
  answers := "category.jsonl"

end Tests.Oracle.GeneralCategory
