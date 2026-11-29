/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Unicode.Runs
public import Lanes.Lib.Unicode.BidiClassRuns

/-!
Unicode's Bidi_Class (UAX #9, table 4) of a code point: `bidiClass 'a'` is `L`, and a Hebrew
letter's is `R`. The classes are the runs of `Lanes/Lib/Unicode/BidiClassRuns.lean`, written by
`scripts/unicode-tables.py` from a pinned version of Unicode, and `bidiClassOf_eq_runs` says the
lookup answers as they do. A code point `UnicodeData.txt` does not list has none. The index is
built the first time a class is asked for, not when a program starts.

Its own root: `import Lanes.Lib.Unicode.BidiClass`.
-/

@[expose] public section

namespace Lanes.Unicode

/-- The classes under Unicode's own abbreviations. -/
inductive BidiClass where
  | L | R | AL
  | EN | ES | ET | AN | CS | NSM | BN
  | B | S | WS | ON
  | LRE | LRO | RLE | RLO | PDF | LRI | RLI | FSI | PDI
  deriving DecidableEq

namespace BidiClass

def abbreviations : List (String × BidiClass) :=
  [("L", L), ("R", R), ("AL", AL), ("EN", EN), ("ES", ES), ("ET", ET), ("AN", AN), ("CS", CS),
    ("NSM", NSM), ("BN", BN), ("B", B), ("S", S), ("WS", WS), ("ON", ON), ("LRE", LRE),
    ("LRO", LRO), ("RLE", RLE), ("RLO", RLO), ("PDF", PDF), ("LRI", LRI), ("RLI", RLI),
    ("FSI", FSI), ("PDI", PDI)]

def ofAbbreviation? (abbreviation : String) : Option BidiClass :=
  abbreviations.lookup abbreviation

def abbreviation (bidiClass : BidiClass) : String :=
  ((abbreviations.find? (·.2 == bidiClass)).map (·.1)).getD "L"

end BidiClass

/-- The runs of the table: a name that is no class reads as none, as `-` does, and
`Tests/Oracle/Precis.lean` checks that `-` is the only one. -/
@[never_extract] def bidiClassRuns (_ : Unit) : List (Nat × Option BidiClass) :=
  readRuns BidiClass.ofAbbreviation? bidiClassText

@[never_extract] def buildBidiClasses (_ : Unit) : RunTable (Option BidiClass) :=
  .ofRuns (bidiClassRuns ())

def bidiClasses : Thunk (RunTable (Option BidiClass)) := Thunk.mk buildBidiClasses

def bidiClassOf (codePoint : Nat) : Option BidiClass := bidiClasses.get.get none codePoint

def bidiClass (c : Char) : Option BidiClass := bidiClassOf c.toNat

theorem bidiClassOf_eq_runs (codePoint : Nat) :
    bidiClassOf codePoint = runsGet none (bidiClassRuns ()) codePoint :=
  RunTable.get_ofRuns _ _ _

end Lanes.Unicode
