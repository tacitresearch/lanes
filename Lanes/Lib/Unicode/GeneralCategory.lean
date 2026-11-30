/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Unicode.Runs
public import Lanes.Lib.Unicode.GeneralCategoryRuns

/-!
Unicode's General_Category (The Unicode Standard §4.5) of a code point: `generalCategory 'A'` is
`Lu`. The categories are the runs of `Lanes/Lib/Unicode/GeneralCategoryRuns.lean`, written by
`scripts/unicode-tables.py` from a pinned version of Unicode, and `generalCategoryOf_eq_runs`
says the lookup answers as they do. The index is built the first time a category is asked for,
not when a program starts.

Its own root: `import Lanes.Lib.Unicode.GeneralCategory`.
-/

@[expose] public section

namespace Lanes.Unicode

/-- The categories under Unicode's own abbreviations. -/
inductive GeneralCategory where
  | Lu | Ll | Lt | Lm | Lo
  | Mn | Mc | Me
  | Nd | Nl | No
  | Pc | Pd | Ps | Pe | Pi | Pf | Po
  | Sm | Sc | Sk | So
  | Zs | Zl | Zp
  | Cc | Cf | Cs | Co | Cn
  deriving DecidableEq

namespace GeneralCategory

def abbreviations : List (String × GeneralCategory) :=
  [("Lu", Lu), ("Ll", Ll), ("Lt", Lt), ("Lm", Lm), ("Lo", Lo), ("Mn", Mn), ("Mc", Mc), ("Me", Me),
    ("Nd", Nd), ("Nl", Nl), ("No", No), ("Pc", Pc), ("Pd", Pd), ("Ps", Ps), ("Pe", Pe), ("Pi", Pi),
    ("Pf", Pf), ("Po", Po), ("Sm", Sm), ("Sc", Sc), ("Sk", Sk), ("So", So), ("Zs", Zs), ("Zl", Zl),
    ("Zp", Zp), ("Cc", Cc), ("Cf", Cf), ("Cs", Cs), ("Co", Co), ("Cn", Cn)]

def ofAbbreviation? (abbreviation : String) : Option GeneralCategory :=
  abbreviations.lookup abbreviation

def abbreviation (category : GeneralCategory) : String :=
  ((abbreviations.find? (·.2 == category)).map (·.1)).getD "Cn"

end GeneralCategory

/-- The runs of the table: a name that is no category would read as `Cn`, and
`Tests/Oracle/GeneralCategory.lean` checks that there is none. -/
@[never_extract] def generalCategoryRuns (_ : Unit) : List (Nat × GeneralCategory) :=
  readRuns (fun name => (GeneralCategory.ofAbbreviation? name).getD .Cn) generalCategoryText

@[never_extract] def buildGeneralCategories (_ : Unit) : RunTable GeneralCategory :=
  .ofRuns (generalCategoryRuns ())

def generalCategories : Thunk (RunTable GeneralCategory) := Thunk.mk buildGeneralCategories

/-- The category of a code point; `Cs` for a surrogate, `Cn` for a number that is no code point. -/
def generalCategoryOf (codePoint : Nat) : GeneralCategory := generalCategories.get.get .Cn codePoint

def generalCategory (c : Char) : GeneralCategory := generalCategoryOf c.toNat

theorem generalCategoryOf_eq_runs (codePoint : Nat) :
    generalCategoryOf codePoint = runsGet .Cn (generalCategoryRuns ()) codePoint :=
  RunTable.get_ofRuns _ _ _

end Lanes.Unicode
