/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The seams of rule 5.12, for `lanes lint`: where one is, and what a catch-all looks like. -/

namespace Lanes.Cli.Seams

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

def isHole (p : String) : Bool :=
  (p.startsWith "_" && isName p) || (p.endsWith "@_" && isName (p.dropEnd 2).toString)

/-- A pattern that takes every value: holes, in any tuple or anonymous constructor, or names a
match binds (`| x =>`, `| a, b =>`) that are no constructor of `constructors`. -/
def catchAllPattern (pattern : String) : Bool :=
  let bare := (pattern.splitOn ",").map (·.trimAscii.toString)
  let leaves := (String.ofList (pattern.toList.filter fun c => !"()⟨⟩".contains c)).splitOn ","
    |>.map (·.trimAscii.toString)
  leaves.all isHole || bare.all fun p => isHole p || (isName p && !constructors.contains p)

/-- The name a handler of every exception binds (`catch _`, `catch e`, `catch _ : IO.Error`),
from what comes before its `=>`. -/
def caughtAs (before : String) : Option String :=
  let words := (before.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
  if !words.contains "catch" then none
  else match (words.reverse.takeWhile (· != "catch")).reverse with
    | [name] => if isName name then some name else none
    | name :: ":" :: _ => if isName name then some name else none
    | _ => none

def indent (line : String) : Nat :=
  (line.toList.takeWhile (· == ' ')).length

/-- Whether the handler whose `catch` is on line `k`, counted from 0, always throws what it
caught as `name`: its last statement, at the indentation of its first, is `throw name`, and
nothing before it leaves. `after` is the text after its `=>`. -/
def rethrows (lines : Array String) (k : Nat) (name after : String) : Bool :=
  let (first, below) := match after.splitOn "\n" with
    | first :: rest => (first, rest)
    | [] => ("", [])
  let body := below.takeWhile fun l =>
    l.trimAscii.isEmpty || indent l > indent (lines[k]?.getD "")
  let body := body.filter (!·.trimAscii.isEmpty)
  let statements := (if first.trimAscii.isEmpty then [] else [first]) ++ body
  let leaves := statements.any fun l =>
    (l.split fun c => !(c.isAlphanum || c == '_')).toList.any fun w =>
      ["return", "break", "continue"].contains w.toString
  let last := (((statements.getLast?.getD "").splitOn ";").getLast?.getD "").trimAscii.toString
  let level := match body.head?, body.getLast? with
    | some a, some b => indent a == indent b
    | _, _ => true
  let inline := first.trimAscii.isEmpty || body.isEmpty
  last == s!"throw {name}" && level && inline && !leaves

def newlines (s : String) : Nat :=
  s.toList.count '\n'

/-- The lines, from 1, where an arm or a handler that takes every case begins: `code` is cut at
each `=>`, and what is before one is read back to its `|` or its `catch`. The second `|` of
`a || b` begins no arm, and a handler that throws again what it caught takes no case. -/
def catchAlls (code : String) : List Nat := Id.run do
  let lines := (code.splitOn "\n").toArray
  let mut found := #[]
  let mut next := 1
  let mut pieces := code.splitOn "=>"
  repeat
    let before :: rest := pieces | break
    if rest.isEmpty then break
    pieces := rest
    next := next + newlines before
    match caughtAs before, (before.splitOn "|").reverse with
    | some name, _ =>
      let start := next - newlines (((before.splitOn "catch").getLast?).getD "")
      unless rethrows lines (start - 1) name ("=>".intercalate rest) do found := found.push start
    | none, pattern :: outside :: _ =>
      if !outside.isEmpty && catchAllPattern pattern then
        found := found.push (next - newlines pattern)
    | none, _ => pure ()
  return found.toList

/-- `path count` lines: the catch-alls each seam may have (issue #468). `lanes lint --fix` lowers
a count and never raises one. -/
def baselinePath : String := "LanesCli/seams-baseline.txt"

/-- The entries, and the lines, from 1, that are none or give a path again. -/
def parseBaseline (text : String) : List (String × Nat) × List Nat := Id.run do
  let mut entries := #[]
  let mut unreadable := #[]
  for (line, k) in (text.splitOn "\n").zipIdx do
    if line.isEmpty then continue
    match line.splitOn " " with
    | [path, count] =>
      match count.toNat? with
      | some n =>
        if entries.any (·.1 == path) then unreadable := unreadable.push (k + 1)
        else entries := entries.push (path, n)
      | none => unreadable := unreadable.push (k + 1)
    | _ => unreadable := unreadable.push (k + 1)
  return (entries.toList, unreadable.toList)

def renderBaseline (entries : List (String × Nat)) : String :=
  String.join (entries.map fun (path, count) => s!"{path} {count}\n")

/-- The baseline with each count lowered to what its file has now, and a file with none left
out. -/
def lowered (baseline : List (String × Nat)) (actual : String → Nat) : List (String × Nat) :=
  baseline.filterMap fun (path, count) =>
    let now := min count (actual path)
    if now == 0 then none else some (path, now)

end Lanes.Cli.Seams
