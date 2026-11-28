/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Unicode.CaseFold

/-! `Unicode.caseFold` against Python's `str.casefold`, over every code point that folds. -/

namespace Tests.Oracle.CaseFold

open Lanes

def answer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "casefold", some s => some (.str (Unicode.caseFold s))
  | _, _ => none

def tests : List (String × Bool) :=
  [ ("case fold: ASCII, full foldings and supplementary planes",
      Unicode.caseFold "Hello, World" == "hello, world" && Unicode.caseFold "Straße" == "strasse"
        && Unicode.caseFold "ΣΑΣ" == Unicode.caseFold "σας" && Unicode.caseFold "ﬃ" == "ffi"
        && Unicode.caseFold "K" == "k" && Unicode.caseFold "İ" == "i̇"
        && Unicode.caseFold "𐐀" == "𐐨" && Unicode.caseFold "日本" == "日本"),
    ("case fold: every line of the table read, each code point once",
      Unicode.folds.get.size == (Unicode.caseFoldingText.splitOn "\n").length) ]

/-- The code points that fold, from the table. -/
def folding : List Char :=
  ((Unicode.caseFoldingText.splitOn "\n").filterMap fun line =>
    (line.splitOn " ").head?.map (Char.ofNat ∘ Unicode.hexNat))

def anyChar : Gen Char := do
  match ← Gen.below 4 with
  | 0 => return Char.ofNat (← Gen.below 0x110000)
  | 1 => return Char.ofNat (0x370 + (← Gen.below 0x500))
  | _ => return Char.ofNat (32 + (← Gen.below 95))

def case : Gen Case := do
  let chars ← Gen.list (← Gen.below 12) do
    if ← Gen.chance 50 then Gen.pick folding else anyChar
  return text (String.ofList chars) "casefold"

/-- Every code point that folds, fifty to a case. -/
def every : List Case :=
  (List.range ((folding.length + 49) / 50)).map fun i =>
    text (String.ofList ((folding.drop (50 * i)).take 50)) "casefold"

def package : Package where
  name := "casefold"
  reference := .python "unicode"
  edges := every ++ ["", "Straße", "ΣΑΣ σας", "İı", "ﬃ ǅ ᾼ", "KΩÅ"].map (text · "casefold")
  case := case
  answer := answer

end Tests.Oracle.CaseFold
