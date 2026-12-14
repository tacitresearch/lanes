/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Reading a `lakefile.toml`

As much of TOML as `lanes` reads in a lakefile, line by line: table headers, and keys whose values
are strings on one line. Any other line is passed over. -/

namespace Lanes.Cli.Toml

/-- `line` without its comment: from a `#` that is in no string to the end. -/
def uncomment (line : String) : String :=
  String.ofList (go line.toList none [])
where
  /-- The characters left, the quote of the string they are in if any, and those kept. -/
  go : List Char → Option Char → List Char → List Char
    | [], _, acc => acc.reverse
    | '\\' :: c :: cs, some '"', acc => go cs (some '"') (c :: '\\' :: acc)
    | c :: cs, none, acc =>
      if c == '#' then acc.reverse
      else go cs (if c == '"' || c == '\'' then some c else none) (c :: acc)
    | c :: cs, some q, acc => go cs (if c == q then none else some q) (c :: acc)

/-- The text of the string `chars` starts with, a basic one (`"…"`, with `\"` and `\\`) or a
literal one (`'…'`), and the characters after it; `none` when `chars` starts with no string, or
one with another escape. -/
def string? (chars : List Char) : Option (String × List Char) :=
  match chars with
  | '\'' :: rest =>
    match rest.dropWhile (· != '\'') with
    | _ :: after => some (String.ofList (rest.takeWhile (· != '\'')), after)
    | [] => none
  | '"' :: rest => basic rest []
  | _ => none
where
  basic : List Char → List Char → Option (String × List Char)
    | [], _ => none
    | '"' :: after, acc => some (String.ofList acc.reverse, after)
    | '\\' :: '"' :: cs, acc => basic cs ('"' :: acc)
    | '\\' :: '\\' :: cs, acc => basic cs ('\\' :: acc)
    | '\\' :: _, _ => none
    | c :: cs, acc => basic cs (c :: acc)

def blank (c : Char) : Bool := c == ' ' || c == '\t'

/-- The key and value of a line `key = "value"`, the key bare or quoted, with a comment or not
after it; `none` for a header, a value that is not a string, or anything else. -/
def keyString? (line : String) : Option (String × String) := do
  let chars := (uncomment line).toList.dropWhile blank
  let (key, rest) ← match chars with
    | '"' :: _ | '\'' :: _ => string? chars
    | _ =>
      let key := chars.takeWhile fun c => c != '=' && !blank c
      some (String.ofList key, chars.drop key.length)
  let '=' :: rest := rest.dropWhile blank | none
  let (value, after) ← string? (rest.dropWhile blank)
  guard (!key.isEmpty && after.all blank)
  return (key, value)

/-- The header of a line that is a table's, `[name]` or `[[name]]`, without its blanks or comment
(`[[lean_exe]]`); a line of an array that starts with `[` is none. -/
def header? (line : String) : Option String :=
  let chars := ((uncomment line).toList.filter (!blank ·))
  let name := chars.filter (· != '[') |>.filter (· != ']')
  let brackets := chars.length - name.length
  let opens := chars.takeWhile (· == '[') |>.length
  if (opens == 1 || opens == 2) && brackets == 2 * opens && chars.drop (chars.length - opens) == List.replicate opens ']'
      && !name.isEmpty && name.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.') then
    some (String.ofList chars)
  else none

/-- Each table of a lakefile, by its header (`""` for the keys before the first), with the keys
in it that have string values, in order. -/
def tables (lakefile : String) : List (String × List (String × String)) :=
  go (lakefile.splitOn "\n") "" [] []
where
  go : List String → String → List (String × String) → List (String × List (String × String)) →
      List (String × List (String × String))
    | [], header, keys, done => (done.reverse ++ [(header, keys.reverse)])
    | line :: rest, header, keys, done =>
      match header? line with
      | some next => go rest next [] ((header, keys.reverse) :: done)
      | none =>
        match keyString? line with
        | some kv => go rest header (kv :: keys) done
        | none => go rest header keys done

end Lanes.Cli.Toml
