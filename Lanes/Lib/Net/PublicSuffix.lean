/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Lanes.Lib.Net.PublicSuffix.List

/-!
Public suffixes, such as `com`, `co.uk` and `github.io`: names under which anyone may register a
domain, so that no site owns them. A browser refuses a cookie whose `Domain` is one, and the
registrable domain (a public suffix and one label more) is what "same site" compares.

The lookup is the list's algorithm (https://publicsuffix.org/list/): the matching rule with most
labels prevails, `*` matches one label, an exception rule (`!`) prevails over the others and
drops its first label, and a name no rule matches has its last label as its suffix. A name is
matched in any ASCII case, its labels in Unicode or in A-labels; one with an empty label, a
leading or a trailing dot, has none. The rules are `Lanes/Lib/Net/PublicSuffix/List.lean`,
written by `scripts/public-suffix-list.py` from a pinned commit of the list. The table is built
the first time it is asked for, not when a program starts.

Its own root: `import Lanes.Lib.Net.PublicSuffix`.
-/

@[expose] public section

namespace Lanes.PublicSuffix

/-- Each rule as the list writes it, and whether it is in the list's ICANN section. -/
@[never_extract] def build (_ : Unit) : Std.HashMap String Bool :=
  let add (icann : Bool) (m : Std.HashMap String Bool) (text : String) :=
    (text.splitOn "\n").foldl (fun m rule => m.insert rule icann) m
  add false (add true {} icannRules) privateRules

def rules : Thunk (Std.HashMap String Bool) := Thunk.mk build

/-- How many of the labels, from the last, are the public suffix: at most all of them. -/
def suffixLabels (labels : List String) (includePrivate : Bool := true) : Nat :=
  let has (rule : String) := (rules.get[rule]?).any (· || includePrivate)
  let n := labels.length
  let last (k : Nat) := ".".intercalate (labels.drop (n - k))
  let ks := (List.range n).map (· + 1)
  match (ks.reverse.find? fun k => has ("!" ++ last k)) with
  | some k => k - 1
  | none =>
    ks.foldl (init := 1) fun best k =>
      if has (last k) || (2 ≤ k && has ("*." ++ last (k - 1))) then max best k else best

def labels? (domain : String) : Option (List String) :=
  let labels := domain.toLower.splitOn "."
  if labels.any (·.isEmpty) then none else some labels

/-- The public suffix of a domain: `co.uk` for `www.example.co.uk`. -/
def suffix? (domain : String) (includePrivate : Bool := true) : Option String := do
  let labels ← labels? domain
  return ".".intercalate (labels.drop (labels.length - suffixLabels labels includePrivate))

/-- The public suffix and one label more: `example.co.uk` for `www.example.co.uk`; `none` for a
public suffix itself. -/
def registrable? (domain : String) (includePrivate : Bool := true) : Option String := do
  let labels ← labels? domain
  let k := suffixLabels labels includePrivate
  if labels.length ≤ k then none
  else return ".".intercalate (labels.drop (labels.length - k - 1))

/-- Whether anyone may register names under the domain, so that a cookie must not be set for it. -/
def isSuffix (domain : String) (includePrivate : Bool := true) : Bool :=
  (labels? domain).any fun labels => labels.length ≤ suffixLabels labels includePrivate

end Lanes.PublicSuffix
