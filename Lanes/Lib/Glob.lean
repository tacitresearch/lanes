/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
Glob patterns over paths separated by `/`, as Go's `path.Match` reads them: `*` is any
characters but `/`, `?` one character but `/`, `[...]` one character of a class (`[^...]` one
not in it, ranges `a-z`, `\` quoting), `\c` the character `c`, and anything else itself. A
pattern matches the whole name.

They match as Go's code does, which is not quite what its grammar says. Go cuts the pattern into
chunks, each a run of stars and the characters up to the next star. After a star it takes the
first place where the next chunk matches, skipping no `/`, and it never tries a later one; only
the last chunk must end at the end of the name. A class may match `/` (`[/]`, `[^a]`), so the
first place can be before a `/` that the rest needed: Go answers false to `*[^.]*` and `a/b`,
since the class takes `a` and the last star cannot cross the `/`. And a star skips bytes, not
characters, so a class or `?` after it can read the middle of a character, as U+FFFD: Go
answers true to `*[^é]` and `é`. Lanes keeps both, so that a pattern means here what it means
to Go.

One addition, as in `.gitignore` and most build tools: `**` as a whole name of the pattern
matches across `/`. `**/` is any names, each followed by `/`, possibly none (`a/**/b` matches
`a/b` and `a/x/y/b`), and a last `**` is anything (`a/**` matches what is below `a/`). Elsewhere
`**` is `*`, as in Go. The parts between them are matched as Go matches a pattern, against the
names between them, and every split of the name at its `/`s is tried.

`compile` reads a pattern once and refuses one that is malformed, as Go does with
`ErrBadPattern`. A pattern with no `**` takes the name's length times the pattern's, as Go's
does; a `**` tries the part after it from each `/` of the name, and each end at a `/`.
-/

@[expose] public section

namespace Lanes

namespace Glob

inductive Item where
  | one (c : Char)
  | range (lo hi : Char)
  deriving DecidableEq, Repr

def Item.has (c : Char) : Item → Bool
  | .one d => c == d
  | .range lo hi => lo ≤ c && c ≤ hi

/-- What matches one character of a name, or, for a literal, one byte of it, as Go compares. -/
inductive Elem where
  | byte (b : UInt8)
  /-- `?` -/
  | any
  | set (negated : Bool) (items : List Item)
  deriving DecidableEq, Repr

inductive Node where
  | elem (e : Elem)
  /-- `*` -/
  | star
  /-- A last `**`. -/
  | deep
  /-- `**/`. -/
  | dirs
  deriving DecidableEq, Repr

/-- Go's chunk: elements, after stars or not. -/
structure Chunk where
  star : Bool
  elems : List Elem
  deriving DecidableEq, Repr

end Glob

/-- A compiled pattern. -/
structure Glob where
  /-- The parts of the pattern between its `**/`s, each as Go's chunks. -/
  parts : List (List Glob.Chunk)
  /-- Whether a `**` ends the pattern. -/
  deep : Bool
  deriving DecidableEq, Repr

namespace Glob

/-- A character of a class: not `-` or `]`, or quoted by `\`. -/
def classChar : List Char → Option (Char × List Char)
  | '\\' :: c :: rest => some (c, rest)
  | c :: rest => if c == '\\' || c == '-' || c == ']' then none else some (c, rest)
  | [] => none

/-- The items of a class up to its `]`, which closes it only after an item. Each round reads a
character, so the pattern's length is fuel enough. -/
def classItems : Nat → Bool → List Char → Option (List Item × List Char)
  | 0, _, _ => none
  | fuel + 1, first, cs =>
    match cs with
    | ']' :: rest => if first then none else some ([], rest)
    | _ =>
      match classChar cs with
      | none => none
      | some (lo, '-' :: rest) =>
        match classChar rest with
        | none => none
        | some (hi, rest') => (classItems fuel false rest').map fun (is, r) => (.range lo hi :: is, r)
      | some (c, rest) => (classItems fuel false rest).map fun (is, r) => (.one c :: is, r)

/-- Whether a run of stars is a whole name of the pattern: after its start or `/`, and before its
end or `/`. -/
def wholeName (before : Option Char) (after : List Char) : Bool :=
  (before.isNone || before == some '/') && (after.isEmpty || after.head? == some '/')

/-- The bytes of a literal character. -/
def literal (c : Char) : List Node := (String.utf8EncodeChar c).map fun b => .elem (.byte b)

def parse : Nat → Option Char → List Char → Option (List Node)
  | 0, _, _ => none
  | _, _, [] => some []
  | fuel + 1, before, c :: rest =>
    match c with
    | '\\' =>
      match rest with
      | d :: rest' => (parse fuel (some d) rest').map (literal d ++ ·)
      | [] => none
    | '?' => (parse fuel (some c) rest).map (.elem .any :: ·)
    | '[' =>
      let (negated, body) := match rest with
        | '^' :: body => (true, body)
        | body => (false, body)
      match classItems (body.length + 1) true body with
      | some (items, rest') => (parse fuel (some ']') rest').map (.elem (.set negated items) :: ·)
      | none => none
    | '*' =>
      let more := rest.takeWhile (· == '*')
      let after := rest.drop more.length
      if more.length == 1 && wholeName before after then
        match after with
        | '/' :: after' => (parse fuel (some '/') after').map (.dirs :: ·)
        | _ => (parse fuel (some '*') after).map (.deep :: ·)
      else (parse fuel (some '*') after).map (.star :: ·)
    | _ => (parse fuel (some c) rest).map (literal c ++ ·)

/-- The nodes between `**/`s. -/
def split : List Node → List (List Node)
  | [] => [[]]
  | .dirs :: rest => [] :: split rest
  | n :: rest =>
    match split rest with
    | p :: ps => (n :: p) :: ps
    | [] => [[n]]

/-- Go's `scanChunk`, over a whole part: each chunk is its stars and the elements after them. -/
def chunks : List Node → List Chunk
  | [] => []
  | .elem e :: rest =>
    match chunks rest with
    | ⟨false, es⟩ :: cs => ⟨false, e :: es⟩ :: cs
    | cs => ⟨false, [e]⟩ :: cs
  | .star :: rest =>
    match chunks rest with
    | ⟨_, es⟩ :: cs => ⟨true, es⟩ :: cs
    | [] => [⟨true, []⟩]
  | _ :: rest => chunks rest

/-- The pattern compiled, or `none` if it is malformed. -/
def compile (pattern : String) : Option Glob :=
  (parse (pattern.length + 1) none pattern.toList).map fun ns =>
    let deep := ns.getLast? == some .deep
    ⟨(split (if deep then ns.dropLast else ns)).map chunks, deep⟩

/-! ### Matching, over the name's bytes as Go's code reads them -/

/-- The character Go's `utf8.DecodeRuneInString` reads at `i`, and its length: U+FFFD and 1 in
the middle of a character. A name is UTF-8 and a part of it ends where a character does, so a
first byte has the rest of its character after it. -/
def decode (s : ByteArray) (i : Nat) : Char × Nat :=
  let x := (s.get! i).toNat
  let more (k : Nat) := (s.get! (i + k)).toNat % 64
  if x < 0x80 then (Char.ofNat x, 1)
  else if x < 0xC0 then ('�', 1)
  else if x < 0xE0 then (Char.ofNat (x % 32 * 64 + more 1), 2)
  else if x < 0xF0 then (Char.ofNat ((x % 16 * 64 + more 1) * 64 + more 2), 3)
  else (Char.ofNat (((x % 8 * 64 + more 1) * 64 + more 2) * 64 + more 3), 4)

/-- Go's `matchChunk`: where the elements end if they match from `i`, in a name that ends at `e`. -/
def matchChunk (s : ByteArray) (e : Nat) : List Elem → Nat → Option Nat
  | [], i => some i
  | el :: rest, i =>
    if i < e then
      match el with
      | .byte b => if s.get! i == b then matchChunk s e rest (i + 1) else none
      | .any => if s.get! i == '/'.toUInt8 then none else matchChunk s e rest (i + (decode s i).2)
      | .set negated items =>
        let (c, n) := decode s i
        if items.any (·.has c) != negated then matchChunk s e rest (i + n) else none
    else none

/-- Where Go's `Match` takes a chunk to end: the first place from `i` where it matches, and after a
star the first from any later byte before the next `/`. The last chunk must end at `e`. -/
def place (s : ByteArray) (e : Nat) (c : Chunk) (last : Bool) (i : Nat) : Option Nat :=
  match (matchChunk s e c.elems i).filter fun t => !last || t == e with
  | some t => some t
  | none =>
    if h : i < e then
      if c.star && s.get! i != '/'.toUInt8 then place s e c last (i + 1) else none
    else none
termination_by e - i

/-- Go's `Match` of the chunks against the bytes from `i` to `e`: it commits to each place. -/
def run (s : ByteArray) (e : Nat) : List Chunk → Nat → Bool
  | [], i => i == e
  | c :: cs, i =>
    match place s e c cs.isEmpty i with
    | some t => run s e cs t
    | none => false

/-- `i`, and the places just after each `/` from `i` on. -/
def boundaries (s : ByteArray) (i : Nat) : List Nat :=
  i :: ((List.range' i (s.size - i)).filter (s.get! · == '/'.toUInt8)).map (· + 1)

/-- Whether the parts match from one of `starts`: each part from a start to an end at a `/` (or
where it started), the next from that end or after any `/` beyond it, and the last to the end of
the name, or, after a last `**`, to an end at a `/`. -/
def matchParts (s : ByteArray) (deep : Bool) : List (List Chunk) → List Nat → Bool
  | [], _ => false
  | [p], starts =>
    if deep then starts.any fun a => (boundaries s a).any fun b => run s b p a
    else starts.any fun a => run s s.size p a
  | p :: ps, starts =>
    let ends := (starts.flatMap fun a => (boundaries s a).filter fun b => run s b p a).eraseDups
    matchParts s deep ps (ends.flatMap (boundaries s)).eraseDups

end Glob

/-- Whether the pattern matches all of `name`. -/
def Glob.matches (g : Glob) (name : String) : Bool := Glob.matchParts name.toUTF8 g.deep g.parts [0]

/-- Go's `path.Match`: `none` if the pattern is malformed. -/
def Glob.check (pattern name : String) : Option Bool := (Glob.compile pattern).map (·.matches name)

end Lanes
