/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Short printing of values for traces and counterexamples, dropping namespace prefixes. -/

@[expose] public section

namespace Lanes

/--
Drop namespace prefixes from printed values: `Bank.Msg.credit 1` becomes `credit 1`.
Traces are read by people and agents, and the prefixes are noise. Text inside string literals is
kept as it is.
-/
def shortNames (s : String) : String := Id.run do
  let mut out : List Char := []
  let mut word : List Char := []   -- the identifier being read, reversed
  let mut inString := false
  let mut escaped := false
  let flush := fun (out word : List Char) =>
    let w := word.reverse
    match w with
    | c :: _ =>
      if c.isAlpha then (w.splitOn '.').getLastD w |>.reverse |> (· ++ out) else word ++ out
    | [] => out
  for c in s.toList do
    if inString then
      out := c :: out
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then inString := false
    else if c.isAlphanum || c == '_' || c == '.' then
      word := c :: word
    else
      out := flush out word
      word := []
      out := c :: out
      if c == '"' then inString := true
  return String.ofList (flush out word).reverse

def brief {α : Type} [Repr α] (a : α) : String :=
  shortNames (toString (repr a))

end Lanes
