/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Environment

/-!
# Dotenv files

A `.env` file, as `Environment.load` (`Lanes/Runtime/IO/Environment.lean`) reads it beside the
process's environment, and the `.env.example` an application prints from its own reader
(`exampleFile`).

## The grammar

A file is at most `Limits.fileBytes` bytes of UTF-8 (a byte-order mark first is dropped), in lines ended by `\n` (a `\r` before it is
dropped), each at most `Limits.lineBytes` bytes. Spaces and tabs around a line, a name, and `=`
are ignored. A line is one of:

- blank;
- a comment: `#` and anything after it;
- an assignment: `NAME=value` or `export NAME=value`, where `NAME` is `[A-Za-z_][A-Za-z0-9_]*`
  (`export = 1` and `export=1` set a variable named `export`).

A value is one of:

- empty;
- single-quoted, `'…'`: every character up to the next `'` as it is, with no escape;
- double-quoted, `"…"`: `\n` is a newline, `\"` a quote and `\\` a backslash; another
  character after a backslash is refused;
- unquoted: up to the end of the line, or up to a `#` at its start or after a space or tab,
  which begins a comment, without the spaces before it. A `#` inside a word (`a#b`) is kept.

After a closing quote only spaces and a comment may follow. A quote is closed on its own line. A
name set twice is refused, so a file cannot say two things of one variable. Nothing is
interpolated: `$` and `${…}` are kept as they are written.

A line that is none of these fails with its number, and nothing of its text, so a secret in a
broken line is never shown (`Error.render`).

Use it through `Environment.load`, which reads `.env` beside the process's environment, and `<app>
--env-example`, which prints `.env.example` from the application's reader. Instead of: a
`.env.example` written by hand, which drifts from what the program reads.
-/

@[expose] public section

namespace Lanes.Environment.Dotenv

/-- How large a file `parse` reads. A file larger, or with a longer line, is refused. -/
structure Limits where
  fileBytes : Nat := 65536
  lineBytes : Nat := 4096
  deriving DecidableEq, Repr

/-- Why a line is refused. None holds any of the line's text but a name. -/
inductive Why where
  /-- Not blank, a comment, nor `NAME=value`. -/
  | noAssignment
  /-- A name not of `[A-Za-z_][A-Za-z0-9_]*`. -/
  | badName
  /-- A quote not closed on its line. -/
  | unclosedQuote
  /-- A backslash in double quotes before a character other than `n`, `"` or `\`. -/
  | badEscape
  /-- Text after a closing quote that is not a comment. -/
  | afterQuote
  /-- `name` was set already, on line `first`. -/
  | twice (name : String) (first : Nat)
  /-- A line longer than `limit` bytes. -/
  | tooLong (limit : Nat)
  deriving DecidableEq, Repr

/-- Why a file is refused. -/
inductive Error where
  | tooLarge (limit : Nat)
  | notUtf8
  | line (number : Nat) (why : Why)
  deriving DecidableEq, Repr

def Why.render : Why → String
  | .noAssignment => "not NAME=value, a comment, or blank"
  | .badName => "a name is letters, digits and _, not starting with a digit"
  | .unclosedQuote => "a quote is not closed on its line"
  | .badEscape => "in double quotes a backslash comes before n, \" or \\ only"
  | .afterQuote => "only a comment may follow a closing quote"
  | .twice name first => s!"{name} is set already, on line {first}"
  | .tooLong limit => s!"longer than {limit} bytes"

/-- The problem with the file at `path`, showing no value. -/
def Error.render (path : String) : Error → String
  | .tooLarge limit => s!"{path}: larger than {limit} bytes"
  | .notUtf8 => s!"{path}: not UTF-8"
  | .line n why => s!"{path}:{n}: {why.render}"

/-! ## Parsing -/

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

def isNameStart (c : Char) : Bool := c.isAlpha || c == '_'

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

def validName (name : List Char) : Bool :=
  match name with
  | [] => false
  | c :: cs => isNameStart c && cs.all isNameChar

/-- The characters of a double-quoted value after its opening quote, unescaped onto `acc` (in
reverse), and what follows the closing quote. -/
def unescape : List Char → List Char → Except Why (List Char × List Char)
  | [], _ => .error .unclosedQuote
  | c :: rest, acc =>
    if c = '"' then .ok (acc.reverse, rest)
    else if c = '\\' then
      match rest with
      | [] => .error .unclosedQuote
      | d :: rest' =>
        if d = 'n' then unescape rest' ('\n' :: acc)
        else if d = '"' ∨ d = '\\' then unescape rest' (d :: acc)
        else .error .badEscape
    else unescape rest (c :: acc)

/-- An unquoted value: up to a `#` after a space or tab, or the end, without the spaces before. -/
def unquoted : List Char → List Char
  | [] => []
  | c :: rest =>
    if isBlank c then
      match rest.dropWhile isBlank with
      | [] => []
      | '#' :: _ => []
      | _ => c :: unquoted rest
    else c :: unquoted rest

/-- What may follow a closing quote: spaces, then a comment or nothing. -/
def ends (rest : List Char) : Except Why Unit :=
  match rest.dropWhile isBlank with
  | [] => .ok ()
  | '#' :: _ => .ok ()
  | _ => .error .afterQuote

/-- A value, from just after `=` and the spaces after it. -/
def value : List Char → Except Why String
  | '"' :: rest => do
    let (v, after) ← unescape rest []
    ends after
    return String.ofList v
  | '\'' :: rest =>
    match rest.span (· != '\'') with
    | (v, '\'' :: after) => do ends after; return String.ofList v
    | _ => .error .unclosedQuote
  | '#' :: _ => .ok ""
  | rest => .ok (String.ofList (unquoted rest))

/-- A line without `export ` before its name. -/
def dropExport (line : List Char) : List Char :=
  match line.dropWhile isNameChar with
  | c :: after =>
    -- `export` is a word before a name, and a name otherwise: `export = 1` sets `export`.
    match after.dropWhile isBlank with
    | n :: _ =>
      if line.takeWhile isNameChar == "export".toList && isBlank c && isNameStart n then
        after.dropWhile isBlank
      else line
    | [] => line
  | [] => line

/-- One line: none when blank or a comment, else its name and value. -/
def parseLine (line : List Char) : Except Why (Option (String × String)) :=
  match line.dropWhile isBlank with
  | [] => .ok none
  | '#' :: _ => .ok none
  | rest =>
    let name := (dropExport rest).takeWhile isNameChar
    match ((dropExport rest).dropWhile isNameChar).dropWhile isBlank with
    | '=' :: v =>
      if validName name then (value (v.dropWhile isBlank)).map fun v => some (String.ofList name, v)
      else .error .badName
    | _ => if rest.contains '=' then .error .badName else .error .noAssignment

/-- A line's text without a `\r` that ends it. -/
def chomp (line : String) : String :=
  if line.endsWith "\r" then (line.dropEnd 1).toString else line

/-- The variables of `lines`, numbered from `n`, after `acc` (in reverse) and the lines where
each name was set (`seen`). -/
def parseLines (limits : Limits) : List String → Nat → Vars → List (String × Nat) → Except Error Vars
  | [], _, acc, _ => .ok acc.reverse
  | line :: rest, n, acc, seen =>
    let line := chomp line
    if line.utf8ByteSize > limits.lineBytes then .error (.line n (.tooLong limits.lineBytes))
    else match parseLine line.toList with
      | .error why => .error (.line n why)
      | .ok none => parseLines limits rest (n + 1) acc seen
      | .ok (some (name, v)) =>
        match seen.lookup name with
        | some first => .error (.line n (.twice name first))
        | none => parseLines limits rest (n + 1) ((name, v) :: acc) ((name, n) :: seen)

/-- The variables a file of `bytes` sets, in order, or why it is refused. -/
def parse (bytes : ByteArray) (limits : Limits := {}) : Except Error Vars :=
  if bytes.size > limits.fileBytes then .error (.tooLarge limits.fileBytes)
  else match String.fromUTF8? bytes with
    | none => .error .notUtf8
    | some text =>
      -- A byte-order mark, which some editors write first, is no part of line 1.
      let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
      parseLines limits (text.splitOn "\n") 1 [] []

/-! ## Beside the process's environment -/

/-- What a reader sees of `name` when the process gives `process` for it and the file holds
`file`: the process's value when it sets the variable at all, even to the empty text, which
unsets it, else the file's. So the process wins (`get_append`). -/
def layered (process : Option String) (file : Vars) (name : String) : Option String :=
  match process with
  | some v => present (some v)
  | none => file.get name

/-- What `Environment.load` says of a file that sets `file` once a reader has asked for each name
of `asked`, the process giving the value beside it: how many of the variables read came from the
file, each counted once, and the names the file sets that were not asked for. Names, never a
value. -/
def report (asked : List (String × Option String)) (file : Vars) : Nat × List String :=
  let names := asked.map (·.1)
  let came := ((asked.filter fun (name, process) => process.isNone && (file.get name).isSome).map
    (·.1)).eraseDups
  (came.length, (file.map (·.1)).filter (!names.contains ·))

/-! ## Writing -/

/-- A character an unquoted value can hold as it is and that `line` leaves unquoted. -/
def isPlain (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ',' || c == ':' || c == '/' || c == '@'
    || c == '+' || c == '=' || c == '%'

/-- A character in double quotes, escaped. -/
def escapeChar (c : Char) : List Char :=
  if c = '\n' then ['\\', 'n'] else if c = '"' ∨ c = '\\' then ['\\', c] else [c]

def escape (cs : List Char) : List Char := cs.flatMap escapeChar

/-- A value as `line` writes it: as it is when every character is plain, else in double quotes. -/
def quote (v : String) : String :=
  if v.toList.all isPlain then v else String.ofList ('"' :: escape v.toList ++ ['"'])

/-- The line `NAME=value` that `parseLine` reads as `name` and `v` (`parseLine_line`). -/
def line (name v : String) : String :=
  name ++ "=" ++ quote v

/-- What a variable is, as the comment above it in `exampleFile` says. -/
def marks (v : Var) : String :=
  match v.required, v.secret with
  | true, true => "Required. Secret: keep it out of the repository and logs."
  | true, false => "Required."
  | false, true => "Secret: keep it out of the repository and logs."
  | false, false => ""

/-- The first of each name in `vars`. -/
def firstOfEach (vars : List Var) : List Var :=
  vars.foldl (fun acc v => if acc.any (·.name == v.name) then acc else acc ++ [v]) []

/-- `text` in lines of at most `width` characters where its words allow, broken at spaces. -/
def wrap (width : Nat) (text : String) : List String :=
  let words := ((text.splitOn " ").filter (!·.isEmpty))
  let (lines, last) := words.foldl (fun (lines, cur) w =>
    if cur.isEmpty then (lines, w)
    else if cur.length + 1 + w.length ≤ width then (lines, cur ++ " " ++ w)
    else (lines ++ [cur], w)) (([] : List String), "")
  if last.isEmpty then lines else lines ++ [last]

/-- One variable of `exampleFile`: its doc text, the rules its value keeps, and marks as comments, then its line. A required
variable's line is set and empty, as unset, for the operator to fill; another's is a comment
with its default, which holds while it is unset. -/
def entry (v : Var) : List String :=
  let rules := v.rules.map fun r => s!"{r.capitalize}."
  let comments := ((v.doc.splitOn "\n").flatMap (wrap 96) ++ rules.flatMap (wrap 96) ++ [marks v]).filter
    (!·.isEmpty)
  let set := match v.required, v.default with
    | true, _ => line v.name ""
    | false, some d => "# " ++ line v.name d
    | false, none => "# " ++ line v.name ""
  comments.map (s!"# {·}") ++ [set]

/-- The `.env.example` of `program`, whose reader asks for `vars` (`describe`): each variable
once, in the order asked, with its doc text, whether it is required or secret, and its default.
`parse` reads it as the required variables set empty (`LanesTests/Environment.lean`). -/
def exampleFile (program : String) (vars : List Var) : String :=
  let header := [
    s!"# The variables {program} reads, printed by `{program} --env-example` from its",
    "# `Environment.Reader`: regenerate it rather than edit it. Copy it to `.env`, which is not",
    "# committed, and fill it in. A variable set in the process wins over `.env`."]
  "\n".intercalate (header ++ (firstOfEach vars).flatMap (fun v => "" :: entry v)) ++ "\n"

/-! ## What is proved -/

/-- A value escaped and closed by a quote is unescaped to itself, whatever follows. -/
theorem unescape_escape (cs rest acc : List Char) :
    unescape (escape cs ++ '"' :: rest) acc = .ok (acc.reverse ++ cs, rest) := by
  induction cs generalizing acc with
  | nil => rw [escape, List.flatMap_nil, List.nil_append, unescape.eq_def]; simp
  | cons c cs ih =>
    simp only [escape, List.flatMap_cons, escapeChar] at ih ⊢
    by_cases hn : c = '\n'
    · subst hn
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      rw [unescape.eq_def]
      simp [ih]
    · by_cases hq : c = '"' ∨ c = '\\'
      · simp only [hn, hq, ↓reduceIte, List.cons_append, List.nil_append]
        rw [unescape.eq_def]
        rcases hq with hq | hq <;> subst hq <;> simp [ih]
      · have h1 : ¬ c = '"' := fun h => hq (.inl h)
        have h2 : ¬ c = '\\' := fun h => hq (.inr h)
        simp only [hn, hq, ↓reduceIte, List.cons_append, List.nil_append]
        rw [unescape.eq_def]
        simp [h1, h2, ih]

/-- An unquoted value with no space is all of it. -/
theorem unquoted_of_no_blank (cs : List Char) (h : ∀ c ∈ cs, isBlank c = false) :
    unquoted cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [unquoted, h.1, ih h.2]

private theorem isBlank_eq_true {c : Char} (h : isBlank c = true) : c = ' ' ∨ c = '\t' := by
  simpa [isBlank] using h

private theorem plain_not_blank {c : Char} (h : isPlain c = true) : isBlank c = false := by
  cases hb : isBlank c
  · rfl
  · rcases isBlank_eq_true hb with rfl | rfl <;> revert h <;> decide

private theorem plain_ne {c : Char} (h : isPlain c = true) : c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '#' := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

private theorem start_nameChar {c : Char} (h : isNameStart c = true) : isNameChar c = true := by
  simp only [isNameStart, isNameChar, Char.isAlphanum, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr h

private theorem start_ne {c : Char} (h : isNameStart c = true) : isBlank c = false ∧ c ≠ '#' := by
  refine ⟨?_, ?_⟩
  · cases hb : isBlank c
    · rfl
    · rcases isBlank_eq_true hb with rfl | rfl <;> revert h <;> decide
  · rintro rfl; revert h; decide

private theorem takeWhile_append {p : Char → Bool} (l : List Char) (c : Char) (rest : List Char)
    (hl : ∀ x ∈ l, p x = true) (hc : p c = false) :
    (l ++ c :: rest).takeWhile p = l ∧ (l ++ c :: rest).dropWhile p = c :: rest := by
  induction l with
  | nil => simp [hc]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    obtain ⟨h1, h2⟩ := ih hl.2
    simp [hl.1, h1, h2]

private theorem quote_toList (v : String) :
    (quote v).toList = v.toList ∧ v.toList.all isPlain = true
      ∨ (quote v).toList = '"' :: escape v.toList ++ ['"'] := by
  unfold quote
  split
  · exact .inl ⟨rfl, by assumption⟩
  · exact .inr (by simp)

private theorem value_plain (cs : List Char) (h : cs.all isPlain = true) :
    value cs = .ok (String.ofList cs) := by
  match cs with
  | [] => rfl
  | c :: rest =>
    have nb : ∀ x ∈ c :: rest, isBlank x = false := fun x hx =>
      plain_not_blank (List.all_eq_true.mp h x hx)
    have hc := plain_ne (List.all_eq_true.mp h c List.mem_cons_self)
    rw [value.eq_def]
    split
    · simp_all
    · simp_all
    · simp_all
    · rw [unquoted_of_no_blank _ nb]

private theorem dropWhile_quote (v : String) :
    ((quote v).toList).dropWhile isBlank = (quote v).toList := by
  rcases quote_toList v with ⟨hp, hpl⟩ | hp
  · rw [hp]
    cases hv : v.toList with
    | nil => rfl
    | cons x xs =>
      rw [hv] at hpl
      simp [plain_not_blank (List.all_eq_true.mp hpl x List.mem_cons_self)]
  · rw [hp]; simp [isBlank]

private theorem value_quote (v : String) : value (quote v).toList = .ok v := by
  rcases quote_toList v with ⟨hp, hpl⟩ | hp
  · rw [hp, value_plain _ hpl, String.ofList_toList]
  · rw [hp, List.cons_append, value.eq_def]
    simp only
    rw [unescape_escape]
    simp [ends, Except.bind, bind, String.ofList_toList]
    rfl

/-- `line` writes what `parseLine` reads: a name and any value, which may hold quotes,
backslashes, `#`, spaces and newlines. -/
theorem parseLine_line (name v : String) (h : validName name.toList = true) :
    parseLine (line name v).toList = .ok (some (name, v)) := by
  obtain ⟨c0, cs, hn⟩ : ∃ c0 cs, name.toList = c0 :: cs := by
    cases hl : name.toList with
    | nil => simp [hl, validName] at h
    | cons c0 cs => exact ⟨c0, cs, rfl⟩
  have hv := h
  simp only [validName, hn, Bool.and_eq_true] at hv
  have hall : ∀ x ∈ name.toList, isNameChar x = true := by
    intro x hx
    rw [hn] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact start_nameChar hv.1
    · exact List.all_eq_true.mp hv.2 x hx
  have heq : isNameChar '=' = false := by decide
  have htext : (line name v).toList = name.toList ++ '=' :: (quote v).toList := by
    simp [line, String.toList_append]
  obtain ⟨htake, hdropName⟩ := takeWhile_append name.toList '=' (quote v).toList hall heq
  have hstart := start_ne hv.1
  have hexport : dropExport (name.toList ++ '=' :: (quote v).toList)
      = name.toList ++ '=' :: (quote v).toList := by
    rw [dropExport, hdropName]; simp only [isBlank]; split <;> simp
  have hdrop : (name.toList ++ '=' :: (quote v).toList).dropWhile isBlank
      = name.toList ++ '=' :: (quote v).toList := by
    rw [hn]; simp [hstart.1]
  rw [htext, parseLine.eq_def]
  simp only [hdrop]
  rw [hn]
  split
  · simp_all
  · rename_i heq'; simp only [List.cons_append, List.cons.injEq] at heq'; exact absurd heq'.1 hstart.2
  · rw [← hn, hexport, htake, hdropName]
    simp [isBlank, dropWhile_quote, value_quote, h, Except.map]

/-- A variable set in the process wins over the file: reading `name` through `layered` is
reading the process's variables before the file's. -/
theorem get_append (process file : Vars) (name : String) :
    (process ++ file).get name = layered (process.lookup name) file name := by
  induction process with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k, x⟩ := p
    simp only [Vars.get, List.cons_append, List.lookup] at ih ⊢
    cases h : name == k
    · simpa [h] using ih
    · simp [layered]

end Lanes.Environment.Dotenv
