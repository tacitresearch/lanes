/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The lists `lanesReach` reads: lines of `package name reason`, and `#` comments. -/

namespace Lanes.Reach

/-- One line: the package (`lanes`, or an example's directory name), a declaration's full name,
and why it is listed. -/
structure Entry where
  package : String
  name : String
  reason : String
  deriving BEq, Repr

def Entry.render (e : Entry) : String :=
  s!"{e.package} {e.name} {e.reason}\n"

/-- The library's public API: lines of `name reason`, the reason saying why an application
calls it. With the server they are the library's roots. -/
def publicApiPath : String := "LanesCli/reach/public-api.txt"
/-- Reference semantics, each with the gated theorem that relates it to what runs. -/
def linksPath : String := "LanesCli/reach/links.txt"
/-- The definitions gated theorems may be about though nothing served reaches them, and the
gated theorems about no production definition. `lanesReach --fix` removes lines, never adds. -/
def provedRunsPath : String := "LanesCli/reach/proved-runs-baseline.txt"
/-- The production definitions nothing served reaches. `lanesReach --fix` removes lines. -/
def unusedPath : String := "LanesCli/reach/unused-baseline.txt"

/-- The file's comment lines, its entries, and the lines, from 1, that are neither or give a
name again or no reason. -/
def parse (text : String) : List String × List Entry × List Nat := Id.run do
  let mut comments := #[]
  let mut entries : Array Entry := #[]
  let mut unreadable := #[]
  for (line, k) in (text.splitOn "\n").zipIdx do
    if line.isEmpty then continue
    if line.startsWith "#" then
      comments := comments.push line
      continue
    match line.splitOn " " with
    | package :: name :: reason =>
      if reason.isEmpty || reason.all (·.isEmpty)
          || entries.any (fun e => e.package == package && e.name == name) then
        unreadable := unreadable.push (k + 1)
      else entries := entries.push ⟨package, name, " ".intercalate reason⟩
    | _ => unreadable := unreadable.push (k + 1)
  return (comments.toList, entries.toList, unreadable.toList)

/-- The public API's names, and its lines, from 1, that are not `name reason`, give a name
again, or give an example for the reason: no example has to call the library's API. -/
def parseApi (text : String) : List String × List Nat :=
  let lines := (text.splitOn "\n").map fun line =>
    if line.isEmpty || line.startsWith "#" then line else "lanes " ++ line
  let (_, entries, unreadable) := parse ("\n".intercalate lines)
  let byExample := lines.zipIdx.filterMap fun (line, k) =>
    if !line.startsWith "#" && (line.splitOn "examples/").length > 1 then some (k + 1) else none
  (entries.map (·.name), unreadable ++ byExample.filter (!unreadable.contains ·))

def render (comments : List String) (entries : List Entry) : String :=
  String.join (comments.map (· ++ "\n")) ++ String.join (entries.map (·.render))

/-- The entries of `package` that allow nothing now: `stillNeeded` does not hold of their name. -/
def stale (package : String) (entries : List Entry) (stillNeeded : String → Bool) : List Entry :=
  entries.filter fun e => e.package == package && !stillNeeded e.name

end Lanes.Reach
