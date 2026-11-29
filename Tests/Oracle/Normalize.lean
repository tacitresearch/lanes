/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Unicode.Normalize

/-! `Unicode.nfc` and `Unicode.nfd` against Unicode's `NormalizationTest.txt`, all of it, and
against Python's `unicodedata.normalize` on generated text. -/

namespace Tests.Oracle.Normalize

open Lanes Lanes.Unicode

def answer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "nfc", some s => some (.str (nfc s))
  | "nfd", some s => some (.str (nfd s))
  | _, _ => none

def mappings : List (Nat × List Nat) := readMappings decompositionText

/-- The code points of the decomposition table: those that decompose, and their parts. -/
def tabled : List Char := mappings.flatMap fun (code, to) => (code :: to).map Char.ofNat

def anyChar : Gen Char := do
  match ← Gen.below 8 with
  | 0 => return Char.ofNat (← Gen.below 0x110000)
  | 1 => return Char.ofNat (0x300 + (← Gen.below 0x70))
  | 2 => return Char.ofNat (Hangul.leadBase + (← Gen.below 0x100))
  | 3 => return Char.ofNat (Hangul.syllableBase + (← Gen.below Hangul.syllableCount))
  | 4 => return Char.ofNat (0x900 + (← Gen.below 0x700))
  | 5 => return Char.ofNat (32 + (← Gen.below 95))
  | _ => Gen.pick tabled

def someText : Gen String := return String.ofList (← Gen.list (← Gen.below 12) anyChar)

def case : Gen Case := return text (← someText) (if ← Gen.chance 60 then "nfc" else "nfd")

/-- Every code point of the decomposition table, forty to a case, in both forms. -/
def every : List Case :=
  (List.range ((tabled.length + 39) / 40)).flatMap fun i =>
    let s := String.ofList ((tabled.drop (40 * i)).take 40)
    [text s "nfc", text s "nfd"]

/-- A pair at each end of each range of `Hangul.compose?`, inside it and one past it. -/
def hangulBounds : List String :=
  ["\u1100\u1161", "\u1112\u1175\u11C2", "\uAC00\u11A8", "\uD788\u11C2",
    "\u10FF\u1161", "\u1113\u1161", "\u1100\u1160", "\u1100\u1176",
    "\uAC00\u11A7", "\uAC00\u11C3", "\uAC01\u11A8", "\uD7A4\u11A8", "a\u11A8"]

def examples : List String :=
  ["", "Hello", "é", "é", "Å", "Å", "q̣̇", "ǟ", "ǟ", "각",
    "각", "̈́", "क़", "ো", "ḍ̇", "à֮̀̕b"]

def package : Package where
  name := "normalize"
  reference := .python "unicode"
  edges := examples.flatMap (fun s => [text s "nfc", text s "nfd"]) ++ every
    ++ hangulBounds.map (text · "nfc")
  case := case
  answer := answer
  recorded := 600
  answers := "normalize.jsonl"

def t : Normalization := normalization.get

def tests : List (String × Bool) :=
  [ ("normalize: composition, decomposition, order of marks and Hangul",
      nfc "é" == "é" && nfd "é" == "é" && nfc "Å" == "Å" && nfc "Å" == "Å"
        && nfd "Å" == "Å" && nfc "q̣̇" == "q̣̇"
        && nfc "ǟ" == "ǟ" && nfd "ǟ" == "ǟ"
        && nfc "각" == "각" && nfd "각" == "각"
        && nfc "가" == "가" && nfc "각" == "각" && nfc "각ᆨ" == "각ᆨ"),
    ("normalize: an excluded composite stays decomposed, and a blocked mark does not compose",
      nfc "क़" == "क़" && nfc "̈́" == "̈́"
        && nfc "à̕" == "à̕" && nfc "à̀" == "à̀"
        && nfc "à֮" == "à֮" && nfc "áb́" == "áb́"),
    ("normalize: every line of the tables is read",
      t.decompositions.size == mappings.length && t.classes.ends.back? == some 0x110000
        && t.compositions.size + (compositionExclusionText.splitOn "\n").length
          == (mappings.filter (·.2.length == 2)).length),
    ("normalize: no decomposition below U+00C0, and no class or composition below U+0300",
      mappings.all (fun (code, to) => Normalization.firstDecomposition ≤ code
          && (to.length != 2 || Normalization.firstMark ≤ to.getD 1 0))
        && (List.range Normalization.firstMark).all (t.classes.get 0 · == 0)),
    ("normalize: every decomposition is whole at its depth, and none is of a Hangul syllable",
      let byCode : Std.HashMap Nat (List Nat) := Std.HashMap.ofList mappings
      mappings.all fun (code, _) =>
        expand byCode (decompositionDepth + 1) code == expand byCode decompositionDepth code
          && (Hangul.decompose? (Char.ofNat code)).isNone),
    ("normalize: generated texts are stable: NFC and NFD of a normal form are that form",
      (Gen.run 1 (Gen.list 5000 someText)).all fun s =>
        nfc (nfc s) == nfc s && nfd (nfd s) == nfd s && nfc (nfd s) == nfc s
          && nfd (nfc s) == nfd s),
    ("normalize: text below U+00C0 is unchanged",
      let s := String.ofList ((List.range Normalization.firstDecomposition).map Char.ofNat)
      nfc s == s && nfd s == s),
    ("normalize: a hundred thousand marks in falling order of class",
      let marks := String.ofList ((List.replicate 50000 ['\u0301', '\u0323']).flatten)
      nfc ("a" ++ marks) == String.ofList
        ('\u1EA1' :: List.replicate 49999 '\u0323' ++ List.replicate 50000 '\u0301')) ]

def codes (field : String) : String :=
  String.ofList ((field.splitOn " ").map fun h => Char.ofNat (hexNat h))

/-- UAX #15's conformance: for each line `c1;c2;c3;c4;c5;`, `c2` is the NFC of `c1`, `c2` and
`c3`, and `c4` of `c4` and `c5`; `c3` is the NFD of `c1`, `c2` and `c3`, and `c5` of `c4` and
`c5`. -/
def conforms (columns : List String) : Bool :=
  match columns.map codes with
  | [c1, c2, c3, c4, c5] =>
    [c1, c2, c3].all (nfc · == c2) && [c4, c5].all (nfc · == c4)
      && [c1, c2, c3].all (nfd · == c3) && [c4, c5].all (nfd · == c5)
  | _ => false

def fileTests : IO (List (String × Bool)) := do
  let text ← IO.FS.readFile "oracles/unicode/NormalizationTest.txt"
  let lines := (text.splitOn "\n").filter (· != "")
  let parts := lines.splitBy fun _ line => !line.startsWith "@"
  let rows := (lines.filter (!·.startsWith "@")).map fun line => (line.splitOn ";").take 5
  let failed := rows.filter (!conforms ·)
  for row in failed.take 5 do
    IO.eprintln s!"normalize: {row}: ours NFC {(row.headD "" |> codes |> nfc).toList.map (·.toNat)}"
  let part1 : Std.HashSet Nat := Std.HashSet.ofList
    (((parts.getD 1 []).drop 1).map fun line => hexNat ((line.splitOn ";").headD ""))
  let others := (List.range 0x110000).filter fun code =>
    !part1.contains code && !(0xD800 ≤ code && code ≤ 0xDFFF)
  let changed := others.filter fun code =>
    let s := String.singleton (Char.ofNat code)
    nfc s != s || nfd s != s
  return [
    (s!"normalize: the {rows.length} lines of NormalizationTest.txt {normalizationVersion}",
      failed.isEmpty && rows.length > 19000 && parts.length == 4),
    (s!"normalize: the {others.length} characters outside its part 1 are their own normal forms",
      changed.isEmpty && part1.size > 16000) ]

end Tests.Oracle.Normalize
