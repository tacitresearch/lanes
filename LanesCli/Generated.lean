/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# What `lanes lint --fix` writes

Text that is derived from other files, so that no one types it and two branches never edit it
by hand: the line counts in `TRUST.md` (`` `path.lean`, N lines `` or `` `path.c`, N lines ``),
from the files, and the README's trusted-line total, the number `lanes stats` prints rounded to
the nearest thousand.

Every line written is about one file, except the README's total: it is the one total over the
repository that a committed file holds. It is rounded so that most changes to trusted files leave
it as it is; two branches that both move it are merged by running `lanes lint --fix`.

A plan is the edits that would make the files agree, and the findings no edit can fix. `lanes
lint` reports the edits as findings; `lanes lint --fix` performs them.
-/

namespace Lanes.Cli.Generated

/-- The text the file at `path`, relative to the project's root, is to hold, and what `lanes
lint` reports while it does not. -/
structure Edit where
  path : String
  text : String
  rule : String
  message : String

/-- A problem `--fix` cannot repair: a file, a line, a rule and a message. -/
abbrev Problem := String × Nat × String × String

structure Plan where
  edits : List Edit := []
  problems : List Problem := []

instance : Append Plan := ⟨fun a b => ⟨a.edits ++ b.edits, a.problems ++ b.problems⟩⟩

def lineCount (text : String) : Nat :=
  (text.splitOn "\n").length - 1

def readIfExists (file : System.FilePath) : IO (Option String) := do
  if ← file.pathExists then return some (← IO.FS.readFile file) else return none

def sortStrings (xs : List String) : List String :=
  (xs.toArray.qsort (· < ·)).toList

/-- Whether `part` occurs in `whole`. `String.splitOn` takes seconds over every file. -/
def occursIn (part whole : ByteArray) : Bool := Id.run do
  if part.size > whole.size then return false
  if part.size == 0 then return true
  let first := part[0]!
  for i in [0:whole.size - part.size + 1] do
    if whole[i]! == first then
      let mut same := true
      for j in [1:part.size] do
        if whole[i + j]! != part[j]! then
          same := false
          break
      if same then return true
  return false

/-- A write that changes nothing is no edit. -/
def writeIfChanged (root : System.FilePath) (path text rule message : String) :
    IO (List Edit) := do
  if (← readIfExists (root / path)) == some text then return []
  else return [⟨path, text, rule, message⟩]

/-- The Markdown files of a directory, sorted by name. -/
def markdownIn (dir : System.FilePath) : IO (List String) := do
  if !(← dir.isDir) then return []
  let names := (← dir.readDir).toList.map (·.fileName)
  return sortStrings (names.filter (·.endsWith ".md"))

/-! ## Line counts of trusted files -/

/-- `", N lines…"` read as `N` and what follows the number. -/
def parseCount (after : String) : Option (Nat × String) := do
  let cs := after.toList
  guard (cs.take 2 == [',', ' '])
  let digits := (cs.drop 2).takeWhile Char.isDigit
  let tail := String.ofList ((cs.drop 2).dropWhile Char.isDigit)
  guard (!digits.isEmpty && tail.startsWith " lines")
  return ((String.ofList digits).toNat!, tail)

def isTrustedSource (path : String) : Bool :=
  path.endsWith ".lean" || path.endsWith ".c" || path.endsWith ".h"

/-- The `` `path.lean`, N lines ``, `` `path.c`, N lines `` and `` `path.h`, N lines `` entries of `TRUST.md`. -/
def trustedSizes (trusted : String) : List (String × Nat) :=
  let parts := trusted.splitOn "`"
  (parts.zip (parts.drop 1)).filterMap fun (path, after) =>
    if isTrustedSource path then (parseCount after).map fun (n, _) => (path, n) else none

/-- The `` `path`, third-party: what, SHA-256 `hex` `` entries of `TRUST.md`, each a path and
its checksum: C, or a script the browser runs, vendored as its authors released it, trusted as
theirs and not counted.
`LanesTests/Sqlite/Binding.lean` checks each file against its checksum. -/
def thirdParty (trusted : String) : List (String × String) :=
  let parts := trusted.splitOn "`"
  ((parts.zip (parts.drop 1)).zip (parts.drop 2)).filterMap fun ((path, after), sum) =>
    if (path.endsWith ".c" || path.endsWith ".h" || path.endsWith ".js")
        && after.startsWith ", third-party: "
        && after.endsWith " SHA-256 " && sum.length == 64 then some (path, sum)
    else none

/-- `TRUST.md` with each entry's count replaced by `actual path`, where that is known. -/
def rewriteSizes (trusted : String) (actual : String → Option Nat) : String :=
  let parts := trusted.splitOn "`"
  let fixed := (parts.zip ("" :: parts)).map fun (part, path) =>
    if isTrustedSource path then
      match parseCount part, actual path with
      | some (_, tail), some n => s!", {n}{tail}"
      | _, _ => part
    else part
  "`".intercalate fixed

/-- `1587` as `1,587`. -/
def withCommas (n : Nat) : String :=
  let digits := (toString n).toList.reverse
  let groups := (List.range ((digits.length + 2) / 3)).map fun k =>
    String.ofList ((digits.drop (3 * k)).take 3).reverse
  ",".intercalate groups.reverse

/-- Trusted sources written `` `path`, lines `` with no number before `lines`, as a merge
leaves an entry when it drops the count: `trustedSizes` cannot read them, so they would be
left out of the total. -/
def countless (trusted : String) : List String :=
  let parts := trusted.splitOn "`"
  (parts.zip (parts.drop 1)).filterMap fun (path, after) =>
    let rest := (after.toList.drop 1).dropWhile (· == ' ')
    if isTrustedSource path && after.startsWith "," && String.ofList (rest.take 5) == "lines"
    then some path else none

def trustedPlan (root : System.FilePath) : IO Plan := do
  let some trusted ← readIfExists (root / "TRUST.md") | return {}
  let mut actual : List (String × Nat) := []
  let mut problems : List Problem := (countless trusted).map fun path =>
    ("TRUST.md", 1, "unproved-size", s!"`{path}` is listed with no line count: write `{path}`, N lines")
  for (path, _) in trustedSizes trusted do
    match ← readIfExists (root / path) with
    | some text => actual := (path, lineCount text) :: actual
    | none => problems := ("TRUST.md", 1, "unproved-size", s!"`{path}` does not exist") :: problems
  let lookup := fun path => (actual.find? (·.1 == path)).map (·.2)
  let wrong := (trustedSizes trusted).filterMap fun (path, listed) =>
    (lookup path).bind fun n =>
      if n == listed then none else some s!"`{path}` has {n} lines, not {listed}"
  let edits ← writeIfChanged root "TRUST.md" (rewriteSizes trusted lookup) "unproved-size"
    s!"{"; ".intercalate wrong}: run `lake exe lanes lint --fix`"
  return { edits, problems := problems.reverse }

/-- The trusted files `TRUST.md` counts, and their lines as the files have them now. -/
def trustedTotal (root : System.FilePath) : IO (Nat × Nat) := do
  let some trusted ← readIfExists (root / "TRUST.md") | return (0, 0)
  let paths := (trustedSizes trusted).map (·.1) |>.eraseDups
  let mut total := 0
  for path in paths do
    if let some text ← readIfExists (root / path) then total := total + lineCount text
  return (paths.length, total)

/-! ## The README's trusted-line total -/

/-- What follows the total in the README's sentence that gives it, on the total's line. -/
def readmeTotalTail : String := " lines as `lake exe lanes stats` prints it"

/-- `readme` with the number before each `readmeTotalTail` written as `total`, and the numbers
it held there. -/
def rewriteReadmeTotal (readme : String) (total : Nat) : String × List String :=
  let parts := readme.splitOn readmeTotalTail
  let n := parts.length - 1
  let numeral := fun (c : Char) => c.isDigit || c == ','
  let cut := fun (part : String) =>
    let cs := part.toList.reverse
    (String.ofList (cs.dropWhile numeral).reverse, String.ofList (cs.takeWhile numeral).reverse)
  let pieces := (parts.take n).map cut
  (readmeTotalTail.intercalate (pieces.map (·.1 ++ withCommas total) ++ parts.drop n),
    pieces.map (·.2))

/-- `n` to the nearest thousand, half up. -/
def roundedTotal (n : Nat) : Nat :=
  (n + 500) / 1000 * 1000

def readmePlan (root : System.FilePath) : IO Plan := do
  let some readme ← readIfExists (root / "README.md") | return {}
  let total := (← trustedTotal root).2
  let (rewritten, held) := rewriteReadmeTotal readme (roundedTotal total)
  if held.isEmpty then
    if occursIn "`lake exe lanes stats`".toUTF8 readme.toUTF8 then
      return { problems := [("README.md", 1, "unproved-total",
        s!"`lake exe lanes stats` is named with no total before it: write `N{readmeTotalTail}` on one line")] }
    return {}
  let edits ← writeIfChanged root "README.md" rewritten "unproved-total"
    s!"the README gives {", ".intercalate held} trusted lines, and `lanes stats` counts {withCommas total}, about {withCommas (roundedTotal total)}: run `lake exe lanes lint --fix`"
  return { edits }

/-! ## Applying a plan -/

def plan (root : System.FilePath) : IO Plan :=
  return (← trustedPlan root) ++ (← readmePlan root)

def Edit.describe (e : Edit) : String :=
  s!"{e.path}: rewritten"

def apply (root : System.FilePath) (e : Edit) : IO Unit :=
  IO.FS.writeFile (root / e.path) e.text

/-- Make the plan's edits, and return them. -/
def fix (root : System.FilePath) : IO (List Edit) := do
  let p ← plan root
  for e in p.edits do apply root e
  return p.edits

end Lanes.Cli.Generated
