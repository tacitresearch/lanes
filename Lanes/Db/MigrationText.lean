/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.String

/-! Migrations, in whichever store's language: the statements of a file, and the files not yet run. -/

@[expose] public section

namespace Lanes.Db.MigrationText

private inductive Mode where
  | code
  | singleQuote
  | escapeQuote
  | doubleQuote
  | lineComment
  | blockComment (depth : Nat)
  | dollar (tag : List Char)

private def isTagChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

private def dollarTag : List Char → Option (List Char × List Char)
  | [] => none
  | '$' :: rest => some ([], rest)
  | c :: rest =>
    if isTagChar c then
      (dollarTag rest).map fun (t, r) => (c :: t, r)
    else none

private theorem dollarTag_length {r t a : List Char} (h : dollarTag r = some (t, a)) :
    a.length < r.length := by
  induction r generalizing t a with
  | nil => simp [dollarTag] at h
  | cons c rest ih =>
    by_cases hc : c = '$'
    · subst hc
      simp only [dollarTag, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp
    · simp only [dollarTag] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨t', a'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        have := ih h1
        rw [← h2.2]; simp; omega
      · cases h

private def matchPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then matchPrefix ps cs else none
  | _ :: _, [] => none

private theorem matchPrefix_length {p cs a : List Char} (h : matchPrefix p cs = some a) :
    a.length ≤ cs.length := by
  induction p generalizing cs with
  | nil => simp [matchPrefix] at h; subst h; exact Nat.le_refl _
  | cons x ps ih =>
    cases cs with
    | nil => simp [matchPrefix] at h
    | cons y ys =>
      simp only [matchPrefix] at h
      split at h
      · have := ih h; simp; omega
      · cases h

private def flush (cur : List Char) (hasCode : Bool) (done : List String) : List String :=
  if !hasCode then done
  else
    let s := (String.ofList cur.reverse).trimAscii.toString
    if s.isEmpty then done else s :: done

/-- A comment the file ends inside, as a statement: the engine refuses it, so the file is not
taken for run with what the comment swallowed left out. -/
private def unterminated : String := "/* unterminated comment"

private def splitGo (nested : Bool) (mode : Mode) (hasCode : Bool) (cur : List Char)
    (done : List String) : List Char → List String
  | [] =>
    match mode with
    | .blockComment _ => (unterminated :: flush cur hasCode done).reverse
    | _ => (flush cur hasCode done).reverse
  | c :: rest =>
    match mode with
    | .code =>
      match c, rest with
      | '-', '-' :: rest' =>
        splitGo nested .lineComment hasCode cur done rest'
      | '/', '*' :: rest' =>
        splitGo nested (.blockComment 1) hasCode cur done rest'
      | 'E', '\'' :: rest' | 'e', '\'' :: rest' =>
        let precededByIdent := match cur with
          | prev :: _ => isIdentChar prev
          | [] => false
        let nextMode := if precededByIdent then Mode.singleQuote else .escapeQuote
        splitGo nested nextMode true ('\'' :: c :: cur) done rest'
      | '\'', rest =>
        splitGo nested .singleQuote true ('\'' :: cur) done rest
      | '"', rest =>
        splitGo nested .doubleQuote true ('"' :: cur) done rest
      | '$', rest =>
        match _h : dollarTag rest with
        | some (tag, after) =>
          let closeTag := tag ++ ['$']
          let openChars := '$' :: closeTag
          splitGo nested (.dollar closeTag) true (openChars.reverse ++ cur) done after
        | none =>
          splitGo nested .code true ('$' :: cur) done rest
      | ';', rest =>
        let done := if hasCode then flush (';' :: cur) true done else done
        splitGo nested .code false [] done rest
      | c, rest =>
        if c.isWhitespace then
          splitGo nested .code hasCode (if hasCode then c :: cur else cur) done rest
        else
          splitGo nested .code true (c :: cur) done rest
    | .lineComment =>
      if c == '\n' then
        splitGo nested .code hasCode (if hasCode then '\n' :: cur else cur) done rest
      else
        splitGo nested .lineComment hasCode cur done rest
    | .blockComment depth =>
      match c, rest with
      | '/', '*' :: rest' =>
        splitGo nested (.blockComment (if nested then depth + 1 else depth)) hasCode cur done rest'
      | '*', '/' :: rest' =>
        let next := if depth ≤ 1 then Mode.code else .blockComment (depth - 1)
        splitGo nested next hasCode (if hasCode && depth ≤ 1 then ' ' :: cur else cur) done rest'
      | _, rest =>
        splitGo nested (.blockComment depth) hasCode cur done rest
    | .singleQuote =>
      match c, rest with
      | '\'', '\'' :: rest' =>
        splitGo nested .singleQuote true ('\'' :: '\'' :: cur) done rest'
      | '\'', rest =>
        splitGo nested .code true ('\'' :: cur) done rest
      | c, rest =>
        splitGo nested .singleQuote true (c :: cur) done rest
    | .escapeQuote =>
      match c, rest with
      | '\\', next :: rest' =>
        splitGo nested .escapeQuote true (next :: '\\' :: cur) done rest'
      | '\'', '\'' :: rest' =>
        splitGo nested .escapeQuote true ('\'' :: '\'' :: cur) done rest'
      | '\'', rest =>
        splitGo nested .code true ('\'' :: cur) done rest
      | c, rest =>
        splitGo nested .escapeQuote true (c :: cur) done rest
    | .doubleQuote =>
      match c, rest with
      | '"', '"' :: rest' =>
        splitGo nested .doubleQuote true ('"' :: '"' :: cur) done rest'
      | '"', rest =>
        splitGo nested .code true ('"' :: cur) done rest
      | c, rest =>
        splitGo nested .doubleQuote true (c :: cur) done rest
    | .dollar closeTag =>
      if c == '$' then
        match _h : matchPrefix closeTag rest with
        | some after =>
          let full := '$' :: closeTag
          splitGo nested .code true (full.reverse ++ cur) done after
        | none =>
          splitGo nested (.dollar closeTag) true ('$' :: cur) done rest
      else
        splitGo nested (.dollar closeTag) true (c :: cur) done rest
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := dollarTag_length _h; omega)
    | (have := matchPrefix_length _h; omega)

/-- The statements of a migration file, split on `;` outside SQL string literals, quoted
identifiers, dollar-quoted blocks, and `--` / `/* */` comments. A `/* */` comment nests when
`nested`, as PostgreSQL's does and SQLite's does not. A file that ends inside a comment has a
last statement the engine refuses. -/
@[no_expose] def statements (file : String) (nested : Bool := true) : List String :=
  splitGo nested .code false [] [] file.toList

/-- The migrations, each a name and a text, that `applied` does not name, in the order of their
names. -/
def pending (applied : List String) (files : List (String × String)) : List (String × String) :=
  (files.mergeSort fun a b => decide (a.1 ≤ b.1)).filter (!applied.contains ·.1)

/-- Canonical header directive marking a migration file for non-transactional execution
(e.g. `CREATE INDEX CONCURRENTLY`). -/
def noTransactionDirective : String := "-- lanes: no-transaction"

/-- Whether a migration file declares the `-- lanes: no-transaction` directive on a comment line. -/
def noTransaction (file : String) : Bool :=
  (file.splitOn "\n").any fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "--" then
      let body := (trimmed.drop 2).trimAscii.toString.toLower
      body == "lanes: no-transaction"
    else false

/-- Whether a stripped SQL statement uses the `CONCURRENTLY` keyword as an identifier token. -/
def usesConcurrently (stmt : String) : Bool :=
  let words := (stmt.toUpper.split fun c => !(c.isAlphanum || c == '_')).toList.map (·.toString)
  words.contains "CONCURRENTLY"

end Lanes.Db.MigrationText
