/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Seams for `lanes lint`: where an IO or classification seam is, and what a catch-all looks like. -/

namespace Lanes.Cli.Seams

def names : List String :=
  ["classify", "answer", "interpret", "again"]

def inIO (path : String) : Bool :=
  (path.splitOn "/").dropLast.contains "IO"

def modifiers : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "public", "local", "scoped", "meta"]

def declKeywords : List String :=
  ["def", "abbrev", "theorem", "lemma", "instance", "structure", "inductive", "class",
    "opaque", "axiom", "end", "mutual"]

/-- Strip leading whitespace, `@[...]` attribute blocks (including multi-word ones), and
declaration modifiers, returning the remaining whitespace-separated tokens. -/
def stripAttrsAndMods (line : String) : List String := Id.run do
  let cs := line.toList.toArray
  let mut i := 0
  while i < cs.size do
    while i < cs.size && cs[i]!.isWhitespace do i := i + 1
    if i + 1 < cs.size && cs[i]! == '@' && cs[i + 1]! == '[' then
      i := i + 2
      let mut depth := 1
      while i < cs.size && depth > 0 do
        if cs[i]! == '[' then depth := depth + 1
        else if cs[i]! == ']' then depth := depth - 1
        i := i + 1
    else
      let start := i
      while i < cs.size && !cs[i]!.isWhitespace do i := i + 1
      let word := String.ofList (cs.extract start i).toList
      if !modifiers.contains word then
        i := start
        break
  let rest := String.ofList (cs.extract i cs.size).toList
  return (rest.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")

/-- Whether a line declares a function of `names`. -/
def declares (line : String) : Bool :=
  match stripAttrsAndMods line with
  | keyword :: name :: _ =>
    let base := String.ofList (name.toList.takeWhile fun c =>
      c.isAlphanum || c == '_' || c == '\'' || c == '.')
    (keyword == "def" || keyword == "abbrev")
      && names.contains ((base.splitOn ".").getLast?.getD "")
  | _ => false

/-- Whether a line begins a declaration or closes a block (`mutual`/`end`). -/
def startsDecl (line : String) : Bool :=
  match stripAttrsAndMods line with
  | keyword :: _ => declKeywords.contains keyword
  | [] => false

def indent (line : String) : Nat :=
  (line.toList.takeWhile (· == ' ')).length

/-- For each line of `code`, whether it is in a seam: every line of a file in a directory `IO`,
and elsewhere the lines of a declaration of `names` (top-level or indented inside `mutual`), up to
the next line at column 0 or another declaration at the same or lesser indentation. -/
def seamLines (path : String) (lines : List String) : List Bool :=
  if inIO path then lines.map fun _ => true
  else (lines.foldl (init := ((none : Option Nat), #[])) fun (seamCol, acc) line =>
    let seamCol :=
      if line.trimAscii.isEmpty then seamCol
      else
        let col := indent line
        if col == 0 then
          if declares line then some 0
          else if seamCol == some 0 && line.startsWith "|" then some 0
          else none
        else if declares line then
          some col
        else match seamCol with
          | some d =>
            if col < d || (col == d && startsDecl line) then none else some d
          | none => none
    (seamCol, acc.push seamCol.isSome)).2.toList

def constructors : List String :=
  ["none", "true", "false", "nil", "unit", "zero", "rfl"]

def isName (p : String) : Bool :=
  !p.isEmpty && p.all (fun c => c.isAlphanum || c == '_' || c == '\'')
    && (p.front.isLower || p.front == '_')

def isHole (p : String) : Bool :=
  (p.startsWith "_" && isName p) || (p.endsWith "@_" && isName (p.dropEnd 2).toString)

/-- Remove matched outer parentheses `( ... )` around `s`, trimming surrounding whitespace. -/
def stripOuterParens (s : String) : String := Id.run do
  let mut cur := s.trimAscii.toString
  while cur.startsWith "(" && cur.endsWith ")" do
    let cs := cur.toList.toArray
    let mut depth := 0
    let mut wrapsAll := true
    for h : i in [0:cs.size] do
      let c := cs[i]
      if c == '(' then depth := depth + 1
      else if c == ')' then depth := depth - 1
      if depth == 0 && i + 1 < cs.size then
        wrapsAll := false
        break
    if wrapsAll && depth == 0 then
      cur := ((cur.drop 1).dropEnd 1).toString.trimAscii.toString
    else
      break
  return cur

/-- Split `s` on commas at delimiter depth 0 (`(...)` and `⟨...⟩`). -/
def splitTopCommas (s : String) : List String := Id.run do
  let mut parts : Array String := #[]
  let mut cur : Array Char := #[]
  let mut depth : Nat := 0
  for c in s.toList do
    if c == '(' || c == '⟨' then
      depth := depth + 1
      cur := cur.push c
    else if c == ')' || c == '⟩' then
      depth := depth - 1
      cur := cur.push c
    else if c == ',' && depth == 0 then
      parts := parts.push (String.ofList cur.toList)
      cur := #[]
    else
      cur := cur.push c
  parts := parts.push (String.ofList cur.toList)
  return parts.toList

/-- Strip a top-level type ascription `p : T` (ignoring `::` list cons) and outer parens. -/
def stripTypeAscription (s : String) : String := Id.run do
  let cur := stripOuterParens s
  let cs := cur.toList.toArray
  let mut depth : Nat := 0
  for h : i in [0:cs.size] do
    let c := cs[i]
    if c == '(' || c == '⟨' then depth := depth + 1
    else if c == ')' || c == '⟩' then depth := depth - 1
    else if c == ':' && depth == 0 then
      let prevColon := i > 0 && cs[i - 1]! == ':'
      let nextColon := i + 1 < cs.size && cs[i + 1]! == ':'
      if !prevColon && !nextColon then
        return stripOuterParens (String.ofList (cs.extract 0 i).toList)
  return cur

/-- A pattern that takes every value: holes, in any tuple or anonymous constructor, or names a
match binds (`| x =>`, `| (x) =>`, `| (x : Foo) =>`, `| a, b =>`) that are no constructor of
`constructors`. -/
def catchAllPattern (pattern : String) : Bool :=
  let bare := (splitTopCommas pattern).map stripTypeAscription
  let leaves := (String.ofList (pattern.toList.filter fun c => !"()⟨⟩".contains c)).splitOn ","
    |>.map (·.trimAscii.toString)
  leaves.all isHole || bare.all fun p => isHole p || (isName p && !constructors.contains p)

/-- The name a handler of every exception binds (`catch _`, `catch e`, `catch (e)`,
`catch _ : IO.Error`, `catch (e : IO.Error)`), from what comes before its `=>`. -/
def caughtAs (before : String) : Option String :=
  let tokens := (before.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
  if !tokens.contains "catch" then none
  else
    let after := " ".intercalate ((tokens.reverse.takeWhile (· != "catch")).reverse)
    let inner := stripOuterParens after
    let words := ((inner.replace ":" " : ").split Char.isWhitespace).toList.map (·.toString)
      |>.filter (· != "")
    match words with
    | [name] => if isName name then some name else none
    | name :: ":" :: t :: _ => if t != ":" && isName name then some name else none
    | _ => none

def notPlain : List String :=
  ["if", "then", "else", "unless", "match", "with", "let", "have", "return", "break", "continue",
    "do", "for", "in", "while", "repeat", "try", "catch", "finally", "fun", "by", "where", "from",
    "show", "suffices", "nomatch", "open", "set_option", "calc", "assert!", "dbg_trace", "throw",
    "throwThe", "exit"]

/-- A statement of one line: no keyword that branches, binds or leaves, and nothing at its ends
that would join it to the line above or below. -/
def isPlain (line : String) : Bool :=
  let text := line.trimAscii.toString
  let words := (text.split fun c => !(c.isAlphanum || c == '_' || c == '!')).toList.map (·.toString)
  !text.isEmpty && !words.any notPlain.contains && !text.any ([';', '|', 'λ'].contains ·)
    && (text.splitOn ":=").length == 1 && (text.splitOn "=>").length == 1
    && (text.splitOn "←").length == (text.splitOn "(←").length
    && (text.splitOn "<-").length == (text.splitOn "(<-").length
    && (text.front.isAlpha || text.front == '(')
    && (text.back.isAlphanum || [')', ']', '}', '"', '_', '\'', '!'].contains text.back)

/-- `for x in xs do statement`, on one line. -/
def isPlainFor (line : String) : Bool :=
  match line.trimAscii.toString.splitOn " do " with
  | [head, body] =>
    match (head.dropPrefix "for ").toString.splitOn " in " with
    | [x, xs] => head.startsWith "for " && isName x && isPlain (xs.dropPrefix "← ").toString
        && isPlain body
    | _ => false
  | _ => false

/-- Whether the handler whose `catch` is on line `k`, counted from 0, surely throws what it
caught as `name`: it is `throw name`, or lines in one column, each a plain statement or a plain
`for`, and then `throw name`. `after` is the text after its `=>`. -/
def rethrows (lines : Array String) (k : Nat) (name after : String) : Bool :=
  let (first, below) := match after.splitOn "\n" with
    | first :: rest => (first.trimAscii.toString, rest)
    | [] => ("", [])
  let body := (below.takeWhile fun l =>
    l.trimAscii.isEmpty || indent l > indent (lines[k]?.getD "")).filter (!·.trimAscii.isEmpty)
  let throws := s!"throw {name}"
  if !first.isEmpty then first == throws && body.isEmpty
  else match body.reverse with
    | last :: before =>
      last.trimAscii.toString == throws && before.all fun l =>
        indent l == indent last && (isPlain l || isPlainFor l)
    | [] => false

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
