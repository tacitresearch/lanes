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
    ("normalize: every line of the tables is read, and none is left out as breaking a proof",
      t.decompositions.size == mappings.length && t.classes.ends.back? == some 0x110000
        && t.compositions.size + (compositionExclusionText.splitOn "\n").length
          == (mappings.filter (·.2.length == 2)).length),
    ("normalize: a line that would break a proof is left out, with what composes to it",
      let withLine (line : String) :=
        Normalization.read combiningClassText (decompositionText ++ "\n" ++ line)
          compositionExclusionText
      let syllablePart := withLine "F0000 AC00 0300"
      let ofJamo := withLine "1100 0041 0300"
      let belowFirst := withLine "0041 0042 0300"
      !syllablePart.decompositions.contains 0xF0000
        && !syllablePart.compositions.contains (pairKey 0xAC00 0x300)
        && syllablePart.decompositions.size == mappings.length
        && !ofJamo.decompositions.contains 0x1100
        && !ofJamo.compositions.contains (pairKey 0x41 0x300)
        && !belowFirst.compositions.contains (pairKey 0x42 0x300)
        && (withLine "F0000 0041 0300").decompositions.contains 0xF0000),
    ("normalize: U+1100 to U+11C2 are leads, vowels and trails, and no other",
      Hangul.jamo 0x1100 && Hangul.jamo 0x11C2 && !Hangul.jamo 0x10FF && !Hangul.jamo 0x11C3),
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
    ("normalize: U+00BF is the last character returned as it came, and U+00C0 decomposes",
      belowDecompositions "a\u00BF" && !belowDecompositions "a\u00C0" && belowDecompositions ""
        && nfd "a\u00BF" == "a\u00BF" && nfd "a\u00C0" == "aA\u0300"
        && nfc "aA\u0300" == "a\u00C0"),
    ("normalize: a text of the most bytes allowed is normalized, and one of a byte more refused",
      nfcWithin 3 "e\u0301" == some "\u00E9" && nfcWithin 2 "e\u0301" == none
        && nfdWithin 3 "\u00E9" == some "e\u0301" && nfdWithin 2 "e\u0301a" == none
        && nfcWithin 0 "" == some "" && nfdWithin 0 "a" == none),
    ("normalize: no character's NFD or NFC is over three times its bytes, U+0DDD's NFD and \
        U+1D1C0's NFC are three times, and no composite is longer than the two it composes from",
      let scalars := (List.range 0x110000).filter fun code => !(0xD800 ≤ code && code ≤ 0xDFFF)
      scalars.all (fun code =>
          let s := String.singleton (Char.ofNat code)
          (nfd s).utf8ByteSize ≤ 3 * s.utf8ByteSize && (nfc s).utf8ByteSize ≤ 3 * s.utf8ByteSize)
        && (nfd "\u0DDD").utf8ByteSize == 9 && (nfc (String.singleton (Char.ofNat 0x1D1C0))).utf8ByteSize == 12
        && t.compositions.toList.all fun (key, composite) =>
          composite.utf8Size ≤ (Char.ofNat (key / 0x110000)).utf8Size
            + (Char.ofNat (key % 0x110000)).utf8Size),
    ("normalize: the quick checks pass a normal text and not one with a character that is not",
      let passes := ["\u00E9t\u00E9 fran\u00E7ais", "\u65E5\u672C\u8A9E\u304C", "\uD55C\uAD6D\uC5B4",
        "a\u00E9\uAC00\u3042"]
      let marked := ["\u00E9\u0323", "a\u0301", "\u1100\u1161", "\uAC00\u11A8", "\u0915\u093C",
        "\u0E01\u0E48", "\u212B", "\u00C5\u0300"]
      passes.all (fun s => t.isComposed quickCheck.get s && nfc s == s)
        && marked.all (fun s => !t.isComposed quickCheck.get s)
        && ["e\u0301", "e\u0323\u0301", "\u1100\u1161", "\u0E01\u0E48"].all
          (fun s => t.isDecomposed s && nfd s == s)
        && ["\u00E9", "e\u0301\u0323", "\uAC00", "\u212B"].all (fun s => !t.isDecomposed s)
        && t.isComposed quickCheck.get "" && t.isDecomposed ""),
    ("normalize: generated texts that pass a quick check are their own normal form by the tables",
      (Gen.run 2 (Gen.list 5000 someText)).all fun s =>
        (!t.isComposed quickCheck.get s || String.ofList (t.composed (t.decomposed s.toList)) == s)
          && (!t.isDecomposed s || String.ofList ((t.decomposed s.toList).map (·.2)) == s)),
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

/-- Each line of `oracles/unicode/SHA256SUMS`: whether the file it names has its digest. -/
def digestTests : IO (List (String × Bool)) := do
  let sums ← IO.FS.readFile "oracles/unicode/SHA256SUMS"
  let lines := (sums.splitOn "\n").filter (· != "")
  let checked ← lines.mapM fun line => do
    match line.splitOn "  " with
    | [digest, path] =>
      let found := Bytes.hex (Sha256.hash (← IO.FS.readBinFile path))
      return (s!"normalize: {path} is the file scripts/unicode-tables.py wrote", found == digest)
    | _ => return (s!"normalize: a line of SHA256SUMS is a digest and a path: {line}", false)
  return ("normalize: SHA256SUMS names the seven files", lines.length == 7) :: checked

def megabyte : Nat := 1 <<< 20

def timingTests : IO (List (String × Bool)) := do
  -- Read from a reference, so that the texts are normalized here and not when the program starts.
  let size ← (← IO.mkRef megabyte).get
  let plain := "".pushn 'a' size
  let accented := String.join (List.replicate (size / 3) "e\u0301") ++ "a"
  let mut plain_ns := 0
  let mut plainDone := true
  for i in [0:3] do
    let t0 ← IO.monoNanosNow
    plainDone := plainDone && nfcWithin (size + i) plain == some plain
    let t1 ← IO.monoNanosNow
    plain_ns := if i = 0 then t1 - t0 else min plain_ns (t1 - t0)
  let french := String.join (List.replicate (size / 3) "a\u00E9") ++ "a"
  let japanese := String.join (List.replicate (size / 3) "\u304C") ++ "a"
  let korean := String.join (List.replicate (size / 3) "\uAC01") ++ "a"
  let late := french ++ "\u0301"
  let best (work : Nat → Option String) (answer : String) : IO (Bool × Nat) := do
    let mut done := true
    let mut best_ns := 0
    for i in [0:3] do
      let start ← IO.monoNanosNow
      done := done && work (size + 3 + i) == some answer
      let took_ns := (← IO.monoNanosNow) - start
      best_ns := if i = 0 then took_ns else min best_ns took_ns
    return (done, best_ns)
  let whole (s : String) (maxBytes : Nat) : Option String :=
    if s.utf8ByteSize ≤ maxBytes then some (String.ofList (t.composed (t.decomposed s.toList))) else none
  let mut ratios := []
  for text in [french, japanese, korean] do
    let (quickDone, quick_ns) ← best (nfcWithin · text) text
    let (wholeDone, whole_ns) ← best (whole text) text
    ratios := (quickDone && wholeDone && quick_ns * 3 ≤ whole_ns * 2, quick_ns / 1000, whole_ns / 1000) :: ratios
  let (markedDone, marked_ns) ← best (nfdWithin · accented) accented
  let (lateDone, late_ns) ← best (nfcWithin · late) ((french.dropEnd 1).toString ++ "\u00E1")
  IO.eprintln s!"normalize: a normal megabyte of Korean, Japanese and French in NFC, and whole: \
    {ratios.map (·.2)} µs; marks in NFD {marked_ns / 1000} µs; French with a last mark that \
    composes {late_ns / 1000} µs"
  let t1 ← IO.monoNanosNow
  let composed := (nfcWithin size accented).map (·.length)
  let t2 ← IO.monoNanosNow
  let decomposed := (nfdWithin size accented).map (·.length)
  let t3 ← IO.monoNanosNow
  IO.eprintln s!"normalize: a megabyte below U+00C0 in {plain_ns / 1000} µs, a megabyte of \
    marks composed in {(t2 - t1) / 1000000} ms and decomposed in {(t3 - t2) / 1000000} ms"
  return [
    ("normalize: a megabyte below U+00C0 takes under a quarter of the time of one that composes",
      plainDone && plain_ns * 4 ≤ t2 - t1),
    ("normalize: a megabyte of marks is composed and decomposed, each within five seconds",
      plain.utf8ByteSize == megabyte && accented.utf8ByteSize == megabyte
        && composed == some (megabyte / 3 + 1) && decomposed == some (megabyte / 3 * 2 + 1)
        && t2 - t1 ≤ 5000000000 && t3 - t2 ≤ 5000000000),
    ("normalize: a normal megabyte is given back in under two thirds of the time of composing it whole",
      ratios.all (·.1)),
    ("normalize: a megabyte normal in NFD, and one normal but for its end, within five seconds",
      markedDone && lateDone && marked_ns ≤ 5000000000 && late_ns ≤ 5000000000),
    ("normalize: a megabyte and a byte is refused",
      nfcWithin size (accented ++ "a") == none && nfdWithin size (plain ++ "a") == none) ]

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
  return (← digestTests) ++ (← timingTests) ++ [
    (s!"normalize: the {rows.length} lines of NormalizationTest.txt {normalizationVersion}",
      failed.isEmpty && rows.length > 19000 && parts.length == 4),
    (s!"normalize: the {others.length} characters outside its part 1 are their own normal forms",
      changed.isEmpty && part1.size > 16000) ]

end Tests.Oracle.Normalize
