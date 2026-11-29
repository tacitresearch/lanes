/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Unicode.Runs
public import Lanes.Lib.Unicode.MarkRuns

/-!
Properties of a code point that are true or false, or one of a few values, kept together as
marks: `defaultIgnorable` is Default_Ignorable_Code_Point (`DerivedCoreProperties.txt`), and
`hasMark` reads the others that `Lanes/Lib/Unicode/MarkRuns.lean` lists. The marks are the runs
of that file, written by `scripts/unicode-tables.py` from a pinned version of Unicode, and
`marks_eq_runs` says the lookup answers as they do. The index is built the first time a mark is
asked for, not when a program starts.

Its own root: `import Lanes.Lib.Unicode.Marks`.
-/

@[expose] public section

namespace Lanes.Unicode

@[never_extract] def markRuns (_ : Unit) : List (Nat × String) := readRuns id marksText

@[never_extract] def buildMarks (_ : Unit) : RunTable String := .ofRuns (markRuns ())

def marks : Thunk (RunTable String) := Thunk.mk buildMarks

/-- Whether the table gives the code point the mark, one of those `marksText` lists. -/
def hasMark (mark : Char) (codePoint : Nat) : Bool := (marks.get.get "" codePoint).contains mark

def defaultIgnorable (c : Char) : Bool := hasMark 'i' c.toNat

theorem marks_eq_runs (codePoint : Nat) :
    marks.get.get "" codePoint = runsGet "" (markRuns ()) codePoint :=
  RunTable.get_ofRuns _ _ _

end Lanes.Unicode
