/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Unicode.Precis

/-! PRECIS against `precis_i18n`, and `Unicode.bidiClassOf` against Python's
`unicodedata.bidirectional`: the properties and mappings over every code point, and the
contextual rules, the Bidi Rule and the profiles of RFC 8265 on generated strings. Strings are
written as code points. -/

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

/-- What a code point maps to, as `69.307`, or `=` when the mapping has no line for it. -/
def mapped (mapping : Std.HashMap Nat String) (codePoint : Nat) : String :=
  match mapping[codePoint]? with
  | some to => ".".intercalate (to.toList.map fun c => String.ofList (Nat.toDigits 16 c.toNat))
  | none => "="

def pointOps : List (String × (Nat → String)) :=
  [("derived", fun c => propertyName (derivedProperty c)),
    ("bidi", fun c => ((bidiClassOf c).map (·.abbreviation)).getD "-"),
    ("marks", fun c => marks.get.get "" c),
    ("lower", mapped lowercase.get), ("width", mapped widths.get)]

/-- The values of `count` code points from `start`, as `PVALID:94 DISALLOWED:33`: each run and
its length. -/
def valueRuns (value : Nat → String) (start count : Nat) : String :=
  let runs := (List.range count).foldl (init := ([] : List (String × Nat))) fun runs i =>
    let v := value (start + i)
    match runs with
    | (last, n) :: rest => if last == v then (last, n + 1) :: rest else (v, 1) :: runs
    | [] => [(v, 1)]
  " ".intercalate (runs.reverse.map fun (v, n) => s!"{v}:{n}")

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
  recorded := 1400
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

def profiles : List (String × Profile) :=
  [("UsernameCaseMapped", .usernameCaseMapped), ("UsernameCasePreserved", .usernameCasePreserved),
    ("OpaqueString", .opaqueString)]

/-- The reference has no bound: one no generated case reaches. -/
def referenceMaxBytes : Nat := 1 <<< 20

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def enforced (p : Profile) (maxBytes : Nat) (codes : List Nat) : Except Refusal (List Nat) :=
  (p.enforce maxBytes (str codes)).map (·.toList.map Char.toNat)

def profileAnswer (c : Case) : Answer :=
  match profiles.lookup c.op, String.fromUTF8? c.input with
  | some p, some s => (p.enforce referenceMaxBytes s).toOption.map .str
  | _, _ => none

def capitalSigma : Nat := 0x03A3
def smallSigma : Nat := 0x03C3
def finalSigma : Nat := 0x03C2

def withoutFinalSigma (s : String) : String :=
  s.map fun c => if c.toNat = finalSigma then Char.ofNat smallSigma else c

def halfwidthHangul (c : Char) : Bool := 0xFFA0 ≤ c.toNat && c.toNat ≤ 0xFFDC

def profileKnown (c : Case) (reference : Answer) : Option String :=
  match c.op, String.fromUTF8? c.input, profileAnswer c, reference with
  | "UsernameCaseMapped", some input, some (.str ours), some (.str theirs) =>
    if input.toList.contains (Char.ofNat capitalSigma)
        && withoutFinalSigma theirs == withoutFinalSigma ours then
      some "Python's str.lower writes U+03A3 at the end of a word as U+03C2 (Final_Sigma); \
        ours maps each code point alone, to U+03C3"
    else none
  | "UsernameCaseMapped", some input, none, some _
  | "UsernameCasePreserved", some input, none, some _ =>
    if input.toList.any halfwidthHangul then
      some "precis_i18n maps a halfwidth Hangul letter by NFKC, to a conjoining jamo that may \
        compose; its decomposition mapping (RFC 8264 §5.2.1) is a compatibility jamo, which the \
        IdentifierClass refuses"
    else none
  | _, _, _, _ => none

/-- Characters the mappings change, or that a class refuses, beside those the rules read. -/
def profileChars : List Char :=
  ruleChars ++ "AZez@_".toList ++ [0xFF21, 0xFF41, 0xFF10, 0xFF76, 0xFF9E, 0xFFA0, 0xFFA1, 0x3000,
    0xFFE3, capitalSigma, smallSigma, finalSigma, 0x0130, 0x0131, 0x01C5, 0x1F88, 0x212B, 0x2126,
    0x212A, 0x023A, 0x00DF, 0x1E9E, 0x00C5, 0x0344, 0x0323, 0x1680, 0x2003, 0x2163, 0x221E,
    0x2666, 0x09, 0x0378, 0xFFFF, 0xE000, 0x1100, 0x00AD].map Char.ofNat

/-- The code points the width and lowercase mappings have a line for. -/
def mappedChars : List Char :=
  (widths.get.keys ++ lowercase.get.keys).map Char.ofNat

def profileChar : Gen Char := do
  match ← Gen.below 10 with
  | 0 => return Char.ofNat (← Gen.below codePoints)
  | 1 => blockChar
  | 2 | 3 => Gen.pick mappedChars
  | _ => Gen.pick profileChars

def profileText : Gen String := return String.ofList (← Gen.list (← Gen.below 9) profileChar)

def profileCase : Gen Case := return text (← profileText) (← Gen.pick (profiles.map (·.1)))

/-- RFC 8265's tables 1 and 2, userparts: each with what `usernameCaseMapped` and
`usernameCasePreserved` give, none when they refuse. -/
def userparts : List (List Nat × Option (List Nat) × Option (List Nat)) :=
  let codes (s : String) := s.toList.map Char.toNat
  let same (s : List Nat) := (s, some s, some s)
  [same (codes "juliet@example.com"), same (codes "fussball"),
    same (codes "fu" ++ [0x00DF] ++ codes "ball"), same [0x03C0],
    ([capitalSigma], some [smallSigma], some [capitalSigma]), same [smallSigma], same [finalSigma],
    (codes "foo bar", none, none), ([], none, none), (codes "henry" ++ [0x2163], none, none),
    ([0x221E], none, none)]

/-- RFC 8265's tables 3 and 4, passwords: each with what `opaqueString` gives. -/
def passwords : List (List Nat × Option (List Nat)) :=
  let same (s : String) := (s.toList.map Char.toNat, some (s.toList.map Char.toNat))
  let codes (s : String) := s.toList.map Char.toNat
  [same "correct horse battery staple", same "Correct Horse Battery Staple",
    ([0x03C0, 0x00DF, 0x00E5], some [0x03C0, 0x00DF, 0x00E5]),
    (codes "Jack of " ++ [0x2666, 's'.toNat], some (codes "Jack of " ++ [0x2666, 's'.toNat])),
    (codes "foo" ++ [0x1680] ++ codes "bar", some (codes "foo bar")),
    ([], none), (codes "my cat is a " ++ [0x09] ++ codes "by", none)]

def profile : Package where
  name := "precis"
  reference := .python "precis"
  edges := (userparts.map (·.1) ++ passwords.map (·.1) ++ contextExamples.map (·.1)
      ++ bidiExamples.map (·.1) ++ profileChars.map fun c => ['x'.toNat, c.toNat]).flatMap fun s =>
    profiles.map fun (op, _) => text (str s) op
  case := profileCase
  answer := profileAnswer
  known := profileKnown
  recorded := 1500

def property (codePoint : Nat) : String := propertyName (derivedProperty codePoint)

def tests : List (String × Bool) :=
  [ ("precis: the derived property of a code point from each category of RFC 8264 §9",
      [(0x00DF, "PVALID"), (middleDot, "CONTEXTO"), (0x0640, "DISALLOWED"),
        (0x0378, "UNASSIGNED"), (0xFFFF, "DISALLOWED"), (0x21, "PVALID"), (0x7E, "PVALID"),
        (0x20, "FREE_PVAL"), (0x7F, "DISALLOWED"), (zwnj, "CONTEXTJ"), (zwj, "CONTEXTJ"),
        (0x1100, "DISALLOWED"), (0x00AD, "DISALLOWED"), (0x034F, "DISALLOWED"),
        (0xFDD0, "DISALLOWED"),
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
    ("precis: a soft hyphen and a variation selector are default ignorable, and a letter is not",
      defaultIgnorable (Char.ofNat 0x00AD) && defaultIgnorable (Char.ofNat 0xFE0F)
        && !defaultIgnorable 'a'),
    ("precis: each contextual rule of RFC 5892 appendix A, where it holds and where it fails",
      contextExamples.all fun (s, holds) => contextHolds (str s) == holds),
    ("precis: a code point with no contextual rule fails one",
      !contextRule (.of []) [] 'a' [] && !contextRule (.of []) ['l'] 'l' ['l']),
    ("precis: each condition of the Bidi Rule, where it holds and where it fails",
      bidiExamples.all fun (s, holds) => bidiRule (str s).toList == holds),
    ("precis: a string is right to left when it has a character of class R, AL or AN",
      [[hebrewAlef], [beh], [arabicThree]].all (fun s => rightToLeft (str ('a'.toNat :: s)).toList)
        && !rightToLeft (str ['a'.toNat, '1'.toNat, extendedFive, '-'.toNat]).toList
        && !rightToLeft [] && !bidiRule []),
    ("precis: RFC 8265's tables 1 and 2, userparts, under both user name profiles",
      userparts.all fun (s, mapped, preserved) =>
        (enforced .usernameCaseMapped 64 s).toOption == mapped
          && (enforced .usernameCasePreserved 64 s).toOption == preserved),
    ("precis: RFC 8265's tables 3 and 4, passwords",
      passwords.all fun (s, kept) => (enforced .opaqueString 64 s).toOption == kept),
    ("precis: one account for the spellings of a name, and two for names that differ",
      let same (p : Profile) (a b : List Nat) := p.equivalent 64 (str a) (str b)
      let alice := "alice".toList.map Char.toNat
      same .usernameCaseMapped (0xFF21 :: alice.drop 1) alice
        && same .usernameCaseMapped ("ALICE".toList.map Char.toNat) alice
        && same .usernameCaseMapped ['e'.toNat, acute] [0x00E9]
        && same .usernameCaseMapped [capitalSigma] [smallSigma]
        && same .usernameCaseMapped [0x0130] ['i'.toNat, 0x0307]
        && same .usernameCasePreserved (0xFF41 :: alice.drop 1) alice
        && same .opaqueString ['e'.toNat, acute, 0x3000] [0x00E9, 0x20]
        && !same .usernameCaseMapped [smallSigma] [finalSigma]
        && !same .usernameCaseMapped [0x00DF] ['s'.toNat, 's'.toNat]
        && !same .usernameCasePreserved ("ALICE".toList.map Char.toNat) alice
        && !same .opaqueString ("ALICE".toList.map Char.toNat) alice
        && !same .opaqueString (0xFF41 :: alice.drop 1) alice
        && !same .usernameCaseMapped [0x20] [0x20] && !same .opaqueString [] []),
    ("precis: no name is the account of a refused one, on either side",
      [(Profile.usernameCaseMapped, "admin", "a b"), (.usernameCasePreserved, "admin", "a b"),
        (.opaqueString, "admin", "a\tb")].all fun (p, kept, refused) =>
          p.equivalent 255 kept kept && !p.equivalent 255 kept refused
            && !p.equivalent 255 refused kept && !p.equivalent 255 refused refused),
    ("precis: a confusable letter is accepted and is another name",
      [Profile.usernameCaseMapped, .usernameCasePreserved, .opaqueString].all fun p =>
        p.equivalent 255 "аdmin" "аdmin" && !p.equivalent 255 "аdmin" "admin"),
    ("precis: characters RFC 8265 refuses before the mappings, which the mappings make allowed",
      [Profile.usernameCaseMapped, .usernameCasePreserved, .opaqueString].all (fun p =>
          enforced p 64 [0x1100, 0x1161] == .ok [0xAC00] && enforced p 64 [0x037E] == .ok [0x3B]
            && enforced p 64 [0x1FEF] == .ok [0x60]
            && enforced p 64 ['l'.toNat, 0x0387, 'l'.toNat] == .ok ['l'.toNat, 0x00B7, 'l'.toNat])),
    ("precis: the class is checked on the mapped string, in RFC 8264 §7's order",
      enforced .usernameCasePreserved 64 [0x212B] == .ok [0x00C5]
        && enforced .usernameCaseMapped 64 [0x1F88] == .ok [0x1F80]
        && enforced .usernameCasePreserved 64 [0x1F88] == .error (.disallowed (Char.ofNat 0x1F88))),
    ("precis: each refusal",
      enforced .usernameCaseMapped 64 [] == .error .empty
        && enforced .opaqueString 64 [] == .error .empty
        && enforced .usernameCaseMapped 64 ['a'.toNat, 0x20] == .error (.disallowed ' ')
        && enforced .opaqueString 64 ['a'.toNat, 0x09] == .error (.disallowed '\t')
        && enforced .opaqueString 64 [0x0378] == .error (.disallowed (Char.ofNat 0x0378))
        && enforced .opaqueString 64 ['a'.toNat, zwnj] == .error (.disallowed (Char.ofNat zwnj))
        && enforced .usernameCaseMapped 64 [hebrewAlef, 'a'.toNat] == .error .bidiRule
        && enforced .usernameCasePreserved 64 [hebrewAlef, 'a'.toNat] == .error .bidiRule
        && enforced .opaqueString 64 [hebrewAlef, 'a'.toNat] == .ok [hebrewAlef, 'a'.toNat]
        && enforced .usernameCaseMapped 64 ['1'.toNat, 'a'.toNat] == .ok ['1'.toNat, 'a'.toNat]),
    ("precis: a string of maxBytes is taken and one a byte longer refused, before and after mapping",
      let name := List.replicate 64 'a'.toNat
      enforced .usernameCaseMapped 64 name == .ok name
        && enforced .usernameCaseMapped 64 ('a'.toNat :: name) == .error .tooLong
        && enforced .opaqueString 0 [] == .error .empty
        && enforced .usernameCaseMapped 3 [0xFF41] == .ok ['a'.toNat]
        && enforced .usernameCaseMapped 2 [0xFF41] == .error .tooLong
        && enforced .usernameCaseMapped 3 [0x023A] == .ok [0x2C65]
        && enforced .usernameCaseMapped 2 [0x023A] == .error .tooLong),
    ("precis: a rule settled at its fourth application is taken, and one that is not refused",
      let grow (length : Nat) (s : String) := if s.length < length then s ++ "a" else s
      settle (grow 3) applications "" == some "aaa" && settle (grow 4) applications "" == none
        && settle id applications "a" == some "a" && settle (grow 1) 1 "" == none),
    ("precis: every line of the mapping tables is read, each code point once",
      widths.get.size == (widthText.splitOn "\n").length
        && lowercase.get.size == (lowercaseText.splitOn "\n").length),
    ("precis: what is enforced from generated strings is enforced to itself, and some are taken",
      let cases := (Gen.run 1 (Gen.list 20000 profileText)).flatMap fun s =>
        profiles.map fun (_, p) => (p, p.enforce 24 s)
      let taken := cases.filterMap fun (p, result) => result.toOption.map (p, ·)
      taken.length > 2000 && cases.any (·.2 == .error .tooLong)
        && taken.all fun (p, t) => p.enforce 24 t == .ok t) ]

def megabyte : Nat := 1 <<< 20

/-- Ten times what the three profiles took on a megabyte when measured, about a second; a pass
over the string for each of its characters took 54 s for one profile. -/
def megabyteBudget_ms : Nat := 10000

/-- Each profile on a megabyte of the character whose rule reads the whole string, after the
one that makes the rule hold. -/
def limitTests : IO (List (String × Bool)) := do
  let dots := str (katakanaA :: List.replicate ((megabyte - 4) / 3) katakanaMiddleDot ++ ['a'.toNat])
  let start ← IO.monoMsNow
  let taken ← IO.lazyPure fun _ => profiles.all fun (_, p) =>
    (p.enforce megabyte dots).toOption == some dots
  let elapsed_ms := (← IO.monoMsNow) - start
  return [(s!"precis: a megabyte of contextual characters is enforced within {megabyteBudget_ms} ms",
    dots.utf8ByteSize == megabyte && taken && elapsed_ms < megabyteBudget_ms)]

end Tests.Oracle.Precis
