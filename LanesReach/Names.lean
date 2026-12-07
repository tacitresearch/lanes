/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import LanesCli.Lint

/-!
# `names`

Every dotted name a Markdown file writes in backquotes names a declaration or a module of what
was built (`AGENTS.md`, "What `lanesReach` checks").
-/

open Lean Lanes.Cli

namespace Lanes.Reach.Names

def isPart (part : String) : Bool :=
  match part.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_') && rest.all fun c => c.isAlphanum || "_'!?".contains c

/-- A last part that makes a span a file's name, not a declaration's. -/
def fileEndings : List String := ["lean", "md", "toml", "json", "yml", "c", "h", "py", "txt"]

/-- Stand-ins the documents write for an application's own names and a version's numbers. -/
def placeholders : List String := ["MyApp", "X"]

/-- The parts of a code span that is written as a declaration's name: two parts or more, the
first capitalised, and no file's ending. Names of other languages (`http.ParseCookie`) and of
fields (`gate.maxPending`) begin in lower case and are not read. -/
def candidate? (span : String) : Option (List String) :=
  let parts := span.splitOn "."
  match parts with
  | first :: _ :: _ =>
    if parts.all isPart && (first.front).isUpper && !placeholders.contains first
        && !fileEndings.contains (parts.getLastD "") then some parts
    else none
  | _ => none

def partsOf (name : Name) : List String :=
  (((privateToUserName? name).getD name).components.map (·.toString (escape := false)))

/-- The candidates that are a run of consecutive parts of one of `names`: `Stage.next` names
`Lanes.Sqlite.DbMStage.next` only if `Stage` is a part of it, which it is not. -/
def named (candidates : List (List String)) (names : Array (List String)) :
    Std.HashSet (List String) := Id.run do
  let mut byFirst : Std.HashMap String (List (List String)) := {}
  for c in candidates do
    byFirst := byFirst.insert (c.headD "") (c :: byFirst.getD (c.headD "") [])
  let mut found : Std.HashSet (List String) := {}
  for name in names do
    let mut rest := name
    while !rest.isEmpty do
      for c in byFirst.getD (rest.headD "") [] do
        if c.isPrefixOf rest then found := found.insert c
      rest := rest.tail
  return found

/-- An example as its sources' text, for the library's run, which builds no example: the first
parts of its namespaces, and its words. -/
structure Example where
  roots : List String
  words : Std.HashSet String

def Example.ofText (text : String) : Example :=
  let (found, last) := text.foldl (init := (({} : Std.HashSet String), "")) fun (found, word) c =>
    if c.isAlphanum || "_'!?".contains c then (found, word.push c) else (found.insert word, "")
  { roots := (text.splitOn "\n").filterMap fun line =>
      if line.startsWith "namespace " then ((line.drop 10).toString.trimAscii.toString.splitOn ".").head?
      else none
    words := found.insert last }

/-- Whether `parts` begins with a namespace of the example and is made of its words. -/
def Example.writes (e : Example) (parts : List String) : Bool :=
  e.roots.contains (parts.headD "") && parts.all e.words.contains

def markdown (root : System.FilePath) : IO (List String) := do
  let files ← root.walkDir fun dir => return !(dir.fileName.getD "").startsWith "."
  return Generated.sortStrings <| files.toList.filterMap fun file =>
    if file.extension == some "md" then some (Lint.relativeTo root file) else none

/-- Each candidate of `docs` that is neither a run of parts of one of `names` (the declarations
and modules built) nor written by one of `examples`: where it is, and the name. -/
def unnamed (docs : List (String × String)) (names : Array (List String))
    (examples : List Example := []) : List (String × Nat × String) :=
  let cited := docs.flatMap fun (file, text) =>
    (Lint.codeSpans text).filterMap fun (line, span) =>
      (candidate? span.trimAscii.toString).map fun parts => (file, line, parts)
  let found := named (cited.map (·.2.2)).eraseDups names
  cited.filterMap fun (file, line, parts) =>
    if found.contains parts || examples.any (·.writes parts) then none
    else some (file, line, ".".intercalate parts)

/-- The names an environment gives: its declarations and its modules. -/
def ofEnv (env : Environment) : Array (List String) :=
  env.constants.map₁.fold (fun acc c _ => acc.push (partsOf c)) (env.header.moduleNames.map partsOf)

def fixture : List (String × Bool) :=
  let names := #[["Lanes", "Sqlite", "DbMStage", "next"], ["Lanes", "Services", "Sqlite"]]
  let docs := [("a.md", "`DbMStage.next` and `Stage.next`,\n`Lanes.Services.Sqlite`, `Shop.first`, "
    ++ "`Shop.gone`, `Web.first`, `README.md`, `gate.maxPending`, `MyApp.Web`, `next`\n```\n`Not.read`\n```\n")]
  [("names: a dotted name in backquotes is a run of parts of a declaration or a module, or "
      ++ "begins with an example's namespace and is made of its words; files, fields, stand-ins "
      ++ "and single words are not read",
    unnamed docs names [.ofText "namespace Shop.Web\ndef first := 1"]
      == [("a.md", 1, "Stage.next"), ("a.md", 2, "Shop.gone"), ("a.md", 2, "Web.first")])]

end Lanes.Reach.Names
