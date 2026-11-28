/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Net.PublicSuffix

/-! `Lanes.PublicSuffix` against the list's own tests (`oracles/publicsuffix/test_psl.txt`). -/

namespace Tests.PublicSuffix

open Lanes

/-- A line `checkPublicSuffix('a.b', 'b');` as the domain and its registrable domain; `null`
as `none`. -/
def parseLine (line : String) : Option (Option String × Option String) :=
  let arg (s : String) : Option String :=
    let s := s.trimAscii.toString
    if s == "null" then none else some ((s.drop 1).dropEnd 1).toString
  if line.startsWith "checkPublicSuffix(" && line.endsWith ");" then
    match ((((line.drop 18).dropEnd 2).toString).splitOn ",") with
    | [d, r] => some (arg d, arg r)
    | _ => none
  else none

def tests : List (String × Bool) :=
  [ ("public suffix: suffixes, wildcards and exceptions",
      PublicSuffix.suffix? "www.example.co.uk" == some "co.uk"
        && PublicSuffix.isSuffix "co.uk" && PublicSuffix.isSuffix "anything.ck"
        && !PublicSuffix.isSuffix "www.ck" && PublicSuffix.isSuffix "com"
        && !PublicSuffix.isSuffix "example.com" && PublicSuffix.isSuffix "unlisted"),
    ("public suffix: private rules only when asked",
      PublicSuffix.registrable? "a.b.github.io" == some "b.github.io"
        && PublicSuffix.registrable? "a.b.github.io" (includePrivate := false) == some "github.io"),
    ("public suffix: no empty label",
      ["", ".", "example.com.", "a..com", ".com"].all fun d => (PublicSuffix.suffix? d).isNone) ]

def fileTests : IO (List (String × Bool)) := do
  let text ← IO.FS.readFile "oracles/publicsuffix/test_psl.txt"
  let checks := ((text.splitOn "\n").filterMap parseLine).filterMap fun (d, r) => d.map (·, r)
  let failed := checks.filter fun (d, r) => PublicSuffix.registrable? d != r
  for (d, r) in failed.take 5 do
    IO.eprintln s!"public suffix: {d}: ours {PublicSuffix.registrable? d}, the list's tests {r}"
  return [(s!"public suffix: the list's {checks.length} tests at {PublicSuffix.commit.take 12}",
    failed.isEmpty && checks.length > 50)]

end Tests.PublicSuffix
