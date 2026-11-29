/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The seams of rule 5.12, for `lanes lint`: where one is, and what a catch-all looks like. -/

namespace Lanes.Cli.Seams

/-- A declaration with one of these as the last part of its name classes an outcome. -/
def names : List String :=
  ["classify", "answer", "interpret", "again"]

def inIO (path : String) : Bool :=
  (path.splitOn "/").dropLast.contains "IO"

def modifiers : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "public"]

/-- Whether a line that starts in the first column declares a function of `names`. -/
def declares (line : String) : Bool :=
  match ((line.splitOn " ").filter (· != "")).dropWhile
      (fun w => modifiers.contains w || w.startsWith "@[") with
  | keyword :: name :: _ =>
    (keyword == "def" || keyword == "abbrev")
      && names.contains ((name.splitOn ".").getLast?.getD "")
  | _ => false

/-- For each line of `code`, whether it is in a seam: every line of a file in a directory `IO`,
and elsewhere the lines of a declaration of `names`, up to the next line that starts in the
first column. -/
def seamLines (path : String) (lines : List String) : List Bool :=
  if inIO path then lines.map fun _ => true
  else (lines.foldl (init := (false, #[])) fun (inside, acc) line =>
    let top := !line.isEmpty && !(line.startsWith " ")
    let inside := if top then declares line else inside
    (inside, acc.push inside)).2.toList

def constructors : List String :=
  ["none", "true", "false", "nil", "unit", "zero", "rfl"]

def isName (p : String) : Bool :=
  !p.isEmpty && p.all (fun c => c.isAlphanum || c == '_' || c == '\'')
    && (p.front.isLower || p.front == '_')

/-- `_`, `_e`, `x@_`. -/
def isHole (p : String) : Bool :=
  (p.startsWith "_" && isName p) || (p.endsWith "@_" && isName (p.dropEnd 2).toString)

/-- A pattern that takes every value: holes, in any tuple or anonymous constructor, or names a
match binds (`| x =>`, `| a, b =>`) that are no constructor of `constructors`. -/
def catchAllPattern (pattern : String) : Bool :=
  let bare := (pattern.splitOn ",").map (·.trimAscii.toString)
  let leaves := (String.ofList (pattern.toList.filter fun c => !"()⟨⟩".contains c)).splitOn ","
    |>.map (·.trimAscii.toString)
  leaves.all isHole || bare.all fun p => isHole p || (isName p && !constructors.contains p)

/-- What comes before a `=>`, if it is a handler of every exception: `catch _`, `catch e`,
`catch _ : IO.Error`. -/
def catchesAll (before : String) : Bool :=
  let words := (before.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
  match (words.reverse.takeWhile (· != "catch")).reverse with
  | [name] => words.contains "catch" && isName name
  | name :: ":" :: _ => words.contains "catch" && isName name
  | _ => false

def newlines (s : String) : Nat :=
  s.toList.count '\n'

/-- The lines, from 1, where an arm or a handler that takes every case begins: `code` is cut at
each `=>`, and what is before one is read back to its `|` or its `catch`. The second `|` of
`a || b` begins no arm. -/
def catchAlls (code : String) : List Nat :=
  ((code.splitOn "=>").dropLast.foldl (init := (1, #[])) fun (line, found) before =>
    let next := line + newlines before
    let arm := (before.splitOn "|").reverse
    let start := next - newlines (arm.headD "")
    if catchesAll before then
      (next, found.push (next - newlines (((before.splitOn "catch").getLast?).getD "")))
    else match arm with
      | pattern :: before :: _ =>
        (next, if !before.isEmpty && catchAllPattern pattern then found.push start else found)
      | _ => (next, found)).2.toList

/-- The catch-alls each seam had when the rule began, as `path count` lines (issue #468).
`lanes lint --fix` lowers a count and never raises one. -/
def baselinePath : String := "LanesCli/seams-baseline.txt"

def parseBaseline (text : String) : List (String × Nat) :=
  (text.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | [path, count] => count.toNat?.map (path, ·)
    | _ => none

def renderBaseline (entries : List (String × Nat)) : String :=
  String.join (entries.map fun (path, count) => s!"{path} {count}\n")

/-- The baseline with each count lowered to what its file has now, and a file with none left
out. -/
def lowered (baseline : List (String × Nat)) (actual : String → Nat) : List (String × Nat) :=
  baseline.filterMap fun (path, count) =>
    let now := min count (actual path)
    if now == 0 then none else some (path, now)

end Lanes.Cli.Seams
