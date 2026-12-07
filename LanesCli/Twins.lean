/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import LanesCli.Seams

/-!
`twins`: a declaration beside one of the same namespace whose name is its own with the affix of a
replacement (`step` and `stepTyped`), and comments that say code is kept though replaced. A
replacement lands with its predecessor's deletion (`AGENTS.md`).
-/

namespace Lanes.Cli.Twins

/-- `X` and `X ++ suffix` are twins. `M` and `'` only on a function's name: `Db` and `DbM` are a
type and its monad. -/
def suffixes : List String :=
  ["E", "ME", "Typed", "Safe", "With", "2", "New", "Old", "Legacy"]

def functionSuffixes : List String := ["M", "'"]

/-- `X` and `prefix ++ X` are twins, `X`'s first letter in either case. Not `raw`: `rawUrl` beside
`url` is an encoding without padding. -/
def prefixes : List String :=
  ["Effect", "Typed", "Raw", "effect", "typed"]

def declares : List String :=
  ["def", "abbrev", "structure", "inductive", "class", "opaque"]

def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '?' || c == '!' || c.toNat > 127

/-- The name a declaration's line gives after its keyword, without universe parameters. -/
def declared (word : String) : Option String :=
  let name := String.ofList (word.toList.takeWhile nameChar)
  let name := ((name.splitOn ".{").headD "")
  let name := (name.dropEndWhile (· == '.')).toString
  if name.isEmpty || !(name.front.isAlpha || name.front == '_' || name.front.toNat > 127) then none
  else some name

/-- The declarations of `code`, a file's text without comments: each full name, by the
namespaces open at its line, with its line from 1. Instances and theorems are none. -/
def declarations (code : String) : List (String × Nat) := Id.run do
  let mut open_ : List (Option String) := []
  let mut found := #[]
  for (line, k) in (code.splitOn "\n").zipIdx do
    let words := Seams.stripAttrsAndMods line
    let words := if words.head? == some "lanes_data" then words.drop 1 else words
    let words := match words with
      | "class" :: "inductive" :: rest => "inductive" :: rest
      | "class" :: "abbrev" :: rest => "abbrev" :: rest
      | other => other
    match words with
    | "namespace" :: name :: _ => open_ := some name :: open_
    | "section" :: _ | ["mutual"] => open_ := none :: open_
    | "end" :: _ => open_ := open_.drop 1
    | keyword :: word :: _ =>
      if declares.contains keyword then
        if let some name := declared word then
          let full := if name.startsWith "_root_." then (name.drop 7).toString
            else ".".intercalate (open_.reverse.filterMap id ++ [name])
          found := found.push (full, k + 1)
    | _ => pure ()
  return found.toList

def splitLast (full : String) : String × String :=
  match (full.splitOn ".").reverse with
  | last :: before => (".".intercalate before.reverse, last)
  | [] => ("", full)

def join (ns last : String) : String :=
  if ns.isEmpty then last else ns ++ "." ++ last

def capitalized (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toUpper :: rest)
  | [] => s

/-- The names that would be twins of `full`: it with each affix. -/
def twinsOf (full : String) : List String :=
  let (ns, last) := splitLast full
  let function := last.front.isLower
  ((suffixes ++ if function then functionSuffixes else []).map fun s => join ns (last ++ s))
    ++ prefixes.flatMap fun p => [join ns (p ++ capitalized last), join ns (p ++ last)]

/-- Each pair of twins among the declarations, the older name first, with the file and line of
the second. -/
def pairs (declarations : List (String × String × Nat)) : List (String × String × String × Nat) :=
  Id.run do
  let mut places : Std.HashMap String (String × Nat) := {}
  for (name, file, line) in declarations do
    unless places.contains name do places := places.insert name (file, line)
  let mut found := #[]
  let mut seen : Std.HashSet (String × String) := {}
  for (name, _, _) in declarations do
    for twin in (twinsOf name).eraseDups do
      if twin != name && !seen.contains (name, twin) then
        if let some (file, line) := places[twin]? then
          seen := seen.insert (name, twin)
          found := found.push (name, twin, file, line)
  return found.toList

/-- What a comment says of code that is kept though replaced. -/
def keptWords : List String := ["legacy", "deprecated", "kept for"]

/-- The lines, from 1, of `comments`, a file's comments, that hold one of `keptWords`. -/
def keptLines (comments : String) : List Nat :=
  (comments.splitOn "\n").zipIdx.filterMap fun (line, k) =>
    let lower := line.toLower
    if keptWords.any fun w => (lower.splitOn w).length > 1 then some (k + 1) else none

/-- `X Y` lines: the twins that were there when the check began. `lanes lint --fix` removes a
line whose pair is gone, and never adds one. -/
def baselinePath : String := "LanesCli/twins-baseline.txt"

/-- `path count` lines: the comments with `keptWords` each file of `Lanes/` may have. -/
def keptBaselinePath : String := "LanesCli/kept-baseline.txt"

/-- The pairs, and the lines, from 1, that are none or give a pair again. -/
def parseBaseline (text : String) : List (String × String) × List Nat := Id.run do
  let mut entries := #[]
  let mut unreadable := #[]
  for (line, k) in (text.splitOn "\n").zipIdx do
    if line.isEmpty then continue
    match line.splitOn " " with
    | [a, b] =>
      if entries.contains (a, b) then unreadable := unreadable.push (k + 1)
      else entries := entries.push (a, b)
    | _ => unreadable := unreadable.push (k + 1)
  return (entries.toList, unreadable.toList)

def renderBaseline (entries : List (String × String)) : String :=
  String.join (entries.map fun (a, b) => s!"{a} {b}\n")

end Lanes.Cli.Twins
