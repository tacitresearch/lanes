/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Lib.Unicode.Hex
public import Lanes.Lib.Unicode.Runs
public import Lanes.Lib.Unicode.NormalizationData

/-!
Unicode's canonical normalization forms (UAX #15): `nfd` decomposes every character and puts
combining marks in canonical order, and `nfc` composes the result again, so that two spellings
of one text, as `é` and `e` with a combining acute, become one string. A run of marks is sorted
by merging, so a text of `n` characters takes `n log n` steps whatever it holds.

The data is `Lanes/Lib/Unicode/NormalizationData.lean`, written by `scripts/unicode-tables.py`
from a pinned version of Unicode; Hangul syllables are computed (The Unicode Standard §3.12).
The tables are built the first time a text with a character from U+00C0 up is normalized, not
when a program starts.

- A text of characters below U+00C0 is returned as it came, read once and with nothing
  allocated, whatever the tables hold (`nfc_of_lt`, `nfd_of_lt`).
- A text that passes a quick check is returned as it came, read once more. For NFD the check
  is UAX #15's (`Normalization.isDecomposed`). For NFC it passes a text of starters that
  compose with nothing before them and that normalization gives back
  (`Normalization.isComposed`): one with a combining mark does not pass.
- Any other text is decomposed and composed whole, in lists.
- Whichever way is taken, the answer is what the tables give (`nfc_eq`, `nfd_eq`, in
  `Lanes/Lib/Unicode/NormalizeSound.lean`).
- `nfc` and `nfd` take a text of any size. `nfcWithin` and `nfdWithin` take the most bytes of
  UTF-8 a text may have and refuse a longer one with `none`, for text from outside
  (`nfcWithin_eq_none_iff`). The bound is also the bound on memory and on the answer: a text
  off the fast path takes up to 100 bytes for each of its bytes while it is normalized, and its
  normal form is at most three times its bytes (`docs/CLAIMS.md` has both as measured).
- A `Normalization` carries three facts about its tables as proofs (`whole`, `jamo`,
  `composite`), and `Normalization.read` leaves out a line that would break one. From them
  `Lanes/Lib/Unicode/NormalizeSound.lean` proves a normal form is its own normal form.
  `Tests/Oracle/Normalize.lean` checks that no line of the data is left out.

Its own root: `import Lanes.Lib.Unicode.Normalize`.
-/

@[expose] public section

namespace Lanes.Unicode

namespace Hangul

abbrev syllableBase : Nat := 0xAC00
abbrev leadBase : Nat := 0x1100
abbrev vowelBase : Nat := 0x1161
abbrev trailBase : Nat := 0x11A7
abbrev leadCount : Nat := 19
abbrev vowelCount : Nat := 21
abbrev trailCount : Nat := 28
abbrev syllableCount : Nat := leadCount * vowelCount * trailCount

/-- A syllable as its lead, its vowel and its trail if it has one. -/
def decompose? (c : Char) : Option (List Char) :=
  let s := c.toNat - syllableBase
  if syllableBase ≤ c.toNat ∧ s < syllableCount then
    let lead := Char.ofNat (leadBase + s / (vowelCount * trailCount))
    let vowel := Char.ofNat (vowelBase + s % (vowelCount * trailCount) / trailCount)
    if s % trailCount = 0 then some [lead, vowel]
    else some [lead, vowel, Char.ofNat (trailBase + s % trailCount)]
  else none

/-- A lead and a vowel as their syllable, or a syllable with no trail and a trail as theirs. -/
def compose? (first second : Char) : Option Char :=
  let a := first.toNat
  let b := second.toNat
  if leadBase ≤ a ∧ a < leadBase + leadCount ∧ vowelBase ≤ b ∧ b < vowelBase + vowelCount then
    some (Char.ofNat (syllableBase + ((a - leadBase) * vowelCount + (b - vowelBase)) * trailCount))
  else if syllableBase ≤ a ∧ a < syllableBase + syllableCount
      ∧ (a - syllableBase) % trailCount = 0 ∧ trailBase < b ∧ b < trailBase + trailCount then
    some (Char.ofNat (a + (b - trailBase)))
  else none

/-- A lead, a vowel or a trail: U+1100 to U+11C2. -/
def jamo (code : Nat) : Bool := leadBase ≤ code && code < trailBase + trailCount

end Hangul

def pairKey (first second : Nat) : Nat := first * 0x110000 + second

/-- No code point below this has a decomposition. -/
def Normalization.firstDecomposition : Nat := 0xC0

/-- A character's decomposition, given each code point's that the table has. -/
def decomposeWith (decompositions : Std.HashMap Nat (List Char)) (c : Char) : List Char :=
  if c.toNat < Normalization.firstDecomposition then [c]
  else match Hangul.decompose? c with
    | some jamo => jamo
    | none => decompositions.getD c.toNat [c]

structure Normalization where
  /-- Canonical_Combining_Class, by code point. -/
  classes : RunTable Nat
  /-- Each code point with a canonical decomposition, and the whole of it. -/
  decompositions : Std.HashMap Nat (List Char)
  /-- Each primary composite, under the `pairKey` of the two it composes from. -/
  compositions : Std.HashMap Nat Char
  /-- No character of a decomposition decomposes. -/
  whole : ∀ (code : Nat) (parts : List Char), decompositions[code]? = some parts →
    ∀ d ∈ parts, decomposeWith decompositions d = [d]
  /-- No lead, vowel or trail has a decomposition. -/
  jamo : ∀ code : Nat, Hangul.jamo code → decompositions[code]? = none
  /-- A composite decomposes to what the two it composes from decompose to. -/
  composite : ∀ first second composite : Char,
    compositions[pairKey first.toNat second.toNat]? = some composite →
      decomposeWith decompositions composite
        = decomposeWith decompositions first ++ decomposeWith decompositions second

/-- The decompositions with no character that decomposes, and of no lead, vowel or trail. -/
def wholeDecompositions (all : Std.HashMap Nat (List Char)) : Std.HashMap Nat (List Char) :=
  all.filter fun code parts =>
    !Hangul.jamo code && parts.all fun d => decomposeWith all d == [d]

/-- The composites that decompose to what the two they compose from decompose to. -/
def wholeCompositions (decompositions : Std.HashMap Nat (List Char))
    (all : Std.HashMap Nat Char) : Std.HashMap Nat Char :=
  all.filter fun key composite =>
    decomposeWith decompositions composite
      == decomposeWith decompositions (Char.ofNat (key / 0x110000))
        ++ decomposeWith decompositions (Char.ofNat (key % 0x110000))

theorem decomposeWith_filter {all : Std.HashMap Nat (List Char)} {d : Char}
    (keep : Nat → List Char → Bool) (h : decomposeWith all d = [d]) :
    decomposeWith (all.filter keep) d = [d] := by
  simp only [decomposeWith] at h ⊢
  split
  · rfl
  · next above =>
    simp only [above, ↓reduceIte] at h
    split
    · next found => simpa [found] using h
    · next found =>
      simp only [found, Std.HashMap.getD_eq_getD_getElem?] at h
      rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_filter']
      cases lookup : all[d.toNat]? with
      | none => rfl
      | some parts =>
        obtain rfl : parts = [d] := by simpa [lookup] using h
        cases kept : keep d.toNat [d] <;> simp [Option.filter, kept]

theorem wholeDecompositions_whole (all : Std.HashMap Nat (List Char)) (code : Nat)
    (parts : List Char) (h : (wholeDecompositions all)[code]? = some parts) (d : Char)
    (hd : d ∈ parts) : decomposeWith (wholeDecompositions all) d = [d] := by
  rw [wholeDecompositions, Std.HashMap.getElem?_filter', Option.filter_eq_some_iff] at h
  have kept := (Bool.and_eq_true _ _ ▸ h.2).2
  exact decomposeWith_filter _ (by simpa using List.all_eq_true.mp kept d hd)

theorem wholeDecompositions_jamo (all : Std.HashMap Nat (List Char)) (code : Nat)
    (h : Hangul.jamo code) : (wholeDecompositions all)[code]? = none := by
  rw [wholeDecompositions, Std.HashMap.getElem?_filter']
  cases all[code]? <;> simp [Option.filter, h]

theorem wholeCompositions_composite (decompositions : Std.HashMap Nat (List Char))
    (all : Std.HashMap Nat Char) (first second composite : Char)
    (h : (wholeCompositions decompositions all)[pairKey first.toNat second.toNat]?
      = some composite) :
    decomposeWith decompositions composite
      = decomposeWith decompositions first ++ decomposeWith decompositions second := by
  rw [wholeCompositions, Std.HashMap.getElem?_filter', Option.filter_eq_some_iff] at h
  have valid : second.toNat < 0x110000 := by
    have := second.valid
    simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at this ⊢
    omega
  have first_eq : pairKey first.toNat second.toNat / 0x110000 = first.toNat := by
    simp only [pairKey]; omega
  have second_eq : pairKey first.toNat second.toNat % 0x110000 = second.toNat := by
    simp only [pairKey]; omega
  simpa [first_eq, second_eq] using h.2

/-- A line per code point: the code point and what it maps to, in hex. -/
def readMappings (text : String) : List (Nat × List Nat) :=
  (text.splitOn "\n").map fun line =>
    let codes := (line.splitOn " ").map hexNat
    (codes.headD 0, codes.tail)

/-- The whole decomposition of a code point, through at most `depth` mappings. -/
def expand (mappings : Std.HashMap Nat (List Nat)) : (depth : Nat) → Nat → List Nat
  | 0, code => [code]
  | depth + 1, code =>
    match mappings[code]? with
    | some to => to.flatMap (expand mappings depth)
    | none => [code]

/-- `scripts/unicode-tables.py` refuses data with a decomposition this many mappings deep. -/
def decompositionDepth : Nat := 4

/-- The tables of three texts in the form of `NormalizationData`'s. A line that would break
`Normalization.whole`, `jamo` or `composite` is left out. -/
def Normalization.read (classes decompositions exclusions : String) : Normalization :=
  let mappings := readMappings decompositions
  let byCode : Std.HashMap Nat (List Nat) := Std.HashMap.ofList mappings
  let excluded : Std.HashSet Nat := Std.HashSet.ofList ((exclusions.splitOn "\n").map hexNat)
  let whole := wholeDecompositions <| mappings.foldl (init := {}) fun m (code, _) =>
    m.insert code ((expand byCode decompositionDepth code).map Char.ofNat)
  let pairs : Std.HashMap Nat Char := mappings.foldl (init := {}) fun m (code, to) =>
    match to with
    | [first, second] =>
      if excluded.contains code then m else m.insert (pairKey first second) (Char.ofNat code)
    | _ => m
  { classes := .ofRuns (readRuns (·.toNat?.getD 0) classes)
    decompositions := whole
    compositions := wholeCompositions whole pairs
    whole := wholeDecompositions_whole _
    jamo := wholeDecompositions_jamo _
    composite := wholeCompositions_composite _ _ }

@[never_extract] def buildNormalization (_ : Unit) : Normalization :=
  .read combiningClassText decompositionText compositionExclusionText

def normalization : Thunk Normalization := Thunk.mk buildNormalization

namespace Normalization

/-- No code point below this has a combining class, or composes with the one before it. -/
def firstMark : Nat := 0x300

def combiningClass (t : Normalization) (c : Char) : Nat :=
  if c.toNat < firstMark then 0 else t.classes.get 0 c.toNat

def decompose (t : Normalization) (c : Char) : List Char :=
  decomposeWith t.decompositions c

def composePair (t : Normalization) (first second : Char) : Option Char :=
  if second.toNat < firstMark then none
  else match Hangul.compose? first second with
    | some syllable => some syllable
    | none => t.compositions[pairKey first.toNat second.toNat]?

/-- A character with its combining class. -/
abbrev Classed := Nat × Char

/-- The marks after a starter, given last first, in canonical order before `out`, which is last
first: sorted by class, those of one class in the order they came. -/
def flushMarks (marks out : List Classed) : List Classed :=
  (marks.reverse.mergeSort fun a b => a.1 ≤ b.1).reverseAux out

/-- `state` is what is ordered, and the marks since its last starter, both last first. -/
def addOrdered (t : Normalization) (state : List Classed × List Classed) (c : Char) :
    List Classed × List Classed :=
  let (out, marks) := state
  let k := t.combiningClass c
  if k = 0 then ((0, c) :: flushMarks marks out, []) else (out, (k, c) :: marks)

/-- NFD, each character with its class. -/
def decomposed (t : Normalization) (chars : List Char) : List Classed :=
  let (out, marks) :=
    chars.foldl (fun state c => (t.decompose c).foldl t.addOrdered state) ([], [])
  (flushMarks marks out).reverse

structure Composing where
  /-- What no later character changes, last first. -/
  out : List Char
  /-- The last starter, which a later character may still compose with. -/
  starter : Option Char
  /-- What followed the starter and did not compose with it, last first. -/
  marks : List Classed

def Composing.settled (s : Composing) : List Char :=
  match s.starter with
  | some starter => s.marks.map (·.2) ++ starter :: s.out
  | none => s.out

/-- A character composes with the last starter unless one between them, of its class or a
higher one or a starter, blocks it (UAX #15, D115 and D117). -/
def composeStep (t : Normalization) (s : Composing) (next : Classed) : Composing :=
  match s.starter with
  | none => if next.1 = 0 then { s with starter := some next.2 } else { s with out := next.2 :: s.out }
  | some starter =>
    let blocked : Bool := match s.marks with
      | (k, _) :: _ => next.1 ≤ k
      | [] => false
    match if blocked then none else t.composePair starter next.2 with
    | some composite => { s with starter := some composite }
    | none =>
      if next.1 = 0 then { out := s.settled, starter := some next.2, marks := [] }
      else { s with marks := next :: s.marks }

def composed (t : Normalization) (chars : List Classed) : List Char :=
  (chars.foldl t.composeStep { out := [], starter := none, marks := [] }).settled.reverse

theorem flushMarks_nil (out : List Classed) : flushMarks [] out = out := by
  simp [flushMarks]

theorem decompose_of_lt (t : Normalization) {c : Char} (h : c.toNat < firstDecomposition) :
    t.decompose c = [c] := by
  simp [decompose, decomposeWith, h]

theorem addOrdered_of_lt (t : Normalization) {c : Char} (h : c.toNat < firstDecomposition)
    (out : List Classed) : t.addOrdered (out, []) c = ((0, c) :: out, []) := by
  have : c.toNat < firstMark := Nat.lt_trans h (by decide)
  simp [addOrdered, combiningClass, this, flushMarks_nil]

theorem foldl_decompose_of_lt (t : Normalization) {chars : List Char}
    (h : ∀ c ∈ chars, c.toNat < firstDecomposition) (out : List Classed) :
    chars.foldl (fun state c => (t.decompose c).foldl t.addOrdered state) (out, [])
      = ((chars.map ((0, ·))).reverse ++ out, []) := by
  induction chars generalizing out with
  | nil => rfl
  | cons c rest ih =>
    have hc := h c List.mem_cons_self
    rw [List.foldl_cons, decompose_of_lt t hc, List.foldl_cons, List.foldl_nil,
      addOrdered_of_lt t hc, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp

/-- Text below U+00C0 is its own NFD, whatever the tables hold. -/
theorem decomposed_of_lt (t : Normalization) {chars : List Char}
    (h : ∀ c ∈ chars, c.toNat < firstDecomposition) :
    t.decomposed chars = chars.map ((0, ·)) := by
  simp [decomposed, foldl_decompose_of_lt t h, flushMarks_nil]

theorem foldl_composeStep_of_lt (t : Normalization) {chars : List Char}
    (h : ∀ c ∈ chars, c.toNat < firstDecomposition) (s : Composing) (hs : s.marks = []) :
    ((chars.map ((0, ·))).foldl t.composeStep s).settled = chars.reverse ++ s.settled := by
  induction chars generalizing s with
  | nil => rfl
  | cons c rest ih =>
    have hmark : c.toNat < firstMark := Nat.lt_trans (h c List.mem_cons_self) (by decide)
    have step : (t.composeStep s (0, c)).marks = []
        ∧ (t.composeStep s (0, c)).settled = c :: s.settled := by
      obtain ⟨out, starter, marks⟩ := s
      subst hs
      cases starter <;> simp [composeStep, composePair, hmark, Composing.settled]
    simp only [List.map_cons, List.foldl_cons]
    rw [ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _ step.1, step.2]
    simp

/-- Text below U+00C0 composes to itself, whatever the tables hold. -/
theorem composed_of_lt (t : Normalization) {chars : List Char}
    (h : ∀ c ∈ chars, c.toNat < firstDecomposition) :
    t.composed (chars.map ((0, ·))) = chars := by
  rw [composed, foldl_composeStep_of_lt t h _ rfl]
  simp [Composing.settled]

/-- Whether a character's decomposition is `parts`, begins with a starter and composes back to
the character. -/
def recomposes (t : Normalization) (c : Char) (parts : List Char) : Bool :=
  t.decompose c == parts && t.combiningClass (parts.headD c) == 0
    && t.composed (t.decomposed [c]) == [c]

/-- The decompositions that begin with a starter and compose back: computed once, as
recomposing each character of a text costs as much as normalizing it. -/
structure QuickCheck (t : Normalization) where
  decompositions : Std.HashMap Nat (List Char)
  recomposes : ∀ (code : Nat) (parts : List Char), decompositions[code]? = some parts →
    t.recomposes (Char.ofNat code) parts

def quickCheck (t : Normalization) : QuickCheck t where
  decompositions := t.decompositions.filter fun code parts => t.recomposes (Char.ofNat code) parts
  recomposes code parts h := by
    rw [Std.HashMap.getElem?_filter', Option.filter_eq_some_iff] at h
    exact h.2

/-- Whether `c` after `prev` is a starter that composes with nothing before it and that
normalization gives back. -/
def keeps (t : Normalization) (q : t.QuickCheck) (prev : Option Char) (c : Char) : Bool :=
  let apart (first : Char) := prev.all fun p => (t.composePair p first).isNone
  if c.toNat < firstDecomposition then true
  else match q.decompositions[c.toNat]? with
    | some parts => apart (parts.headD c)
    | none => match Hangul.decompose? c with
      | some parts => parts.all (t.combiningClass · == 0) && apart (parts.headD c)
      | none => !t.decompositions.contains c.toNat && t.combiningClass c == 0 && apart c

/-- The character before, or `none` once a character is not kept. -/
def composedStep (t : Normalization) (q : t.QuickCheck) (state : Option (Option Char)) (c : Char) :
    Option (Option Char) :=
  state.bind fun prev => if t.keeps q prev c then some (some c) else none

/-- A quick check for NFC: every character is kept after the one before it. A text with a
combining mark does not pass. -/
def isComposed (t : Normalization) (q : t.QuickCheck) (s : String) : Bool :=
  (s.foldl (t.composedStep q) (some none)).isSome

/-- The class of the character before, or `none` once a character decomposes or a mark is of a
lower class than the mark before it. -/
def decomposedStep (t : Normalization) (state : Option Nat) (c : Char) : Option Nat :=
  state.bind fun prev =>
    if (t.combiningClass c = 0 || prev ≤ t.combiningClass c) && t.decompose c == [c] then
      some (t.combiningClass c)
    else none

/-- UAX #15's quick check for NFD: no character decomposes and the marks are in order. -/
def isDecomposed (t : Normalization) (s : String) : Bool :=
  (s.foldl t.decomposedStep (some 0)).isSome

end Normalization

@[never_extract] def buildQuickCheck (_ : Unit) : normalization.get.QuickCheck :=
  normalization.get.quickCheck

def quickCheck : Thunk normalization.get.QuickCheck := Thunk.mk buildQuickCheck

/-- Whether every character is below U+00C0: read in place, nothing allocated. -/
def belowDecompositions (s : String) : Bool :=
  s.all fun (c : Char) => decide (c.toNat < Normalization.firstDecomposition)

def nfd (s : String) : String :=
  if belowDecompositions s then s
  else if normalization.get.isDecomposed s then s
  else String.ofList ((normalization.get.decomposed s.toList).map (·.2))

def nfc (s : String) : String :=
  if belowDecompositions s then s
  else if normalization.get.isComposed quickCheck.get s then s
  else String.ofList (normalization.get.composed (normalization.get.decomposed s.toList))

/-- NFD of a text of at most `maxBytes` bytes of UTF-8; a longer one is refused. -/
def nfdWithin (maxBytes : Nat) (s : String) : Option String :=
  if s.utf8ByteSize ≤ maxBytes then some (nfd s) else none

/-- NFC of a text of at most `maxBytes` bytes of UTF-8; a longer one is refused. -/
def nfcWithin (maxBytes : Nat) (s : String) : Option String :=
  if s.utf8ByteSize ≤ maxBytes then some (nfc s) else none

theorem nfdWithin_eq_none_iff {maxBytes : Nat} {s : String} :
    nfdWithin maxBytes s = none ↔ maxBytes < s.utf8ByteSize := by
  simp [nfdWithin]

theorem nfcWithin_eq_none_iff {maxBytes : Nat} {s : String} :
    nfcWithin maxBytes s = none ↔ maxBytes < s.utf8ByteSize := by
  simp [nfcWithin]

theorem nfdWithin_eq_some_iff {maxBytes : Nat} {s t : String} :
    nfdWithin maxBytes s = some t ↔ s.utf8ByteSize ≤ maxBytes ∧ nfd s = t := by
  simp [nfdWithin]

theorem nfcWithin_eq_some_iff {maxBytes : Nat} {s t : String} :
    nfcWithin maxBytes s = some t ↔ s.utf8ByteSize ≤ maxBytes ∧ nfc s = t := by
  simp [nfcWithin]

theorem belowDecompositions_iff {s : String} :
    belowDecompositions s ↔ ∀ c ∈ s.toList, c.toNat < 0xC0 := by
  rw [belowDecompositions, String.all_bool_eq, List.all_eq_true]
  exact ⟨fun h c hc => of_decide_eq_true (h c hc), fun h c hc => decide_eq_true (h c hc)⟩

/-- Text below U+00C0, ASCII with it, is its own NFD. -/
theorem nfd_of_lt {s : String} (h : ∀ c ∈ s.toList, c.toNat < 0xC0) : nfd s = s := by
  simp [nfd, belowDecompositions_iff.mpr h]

/-- Text below U+00C0, ASCII with it, is its own NFC. -/
theorem nfc_of_lt {s : String} (h : ∀ c ∈ s.toList, c.toNat < 0xC0) : nfc s = s := by
  simp [nfc, belowDecompositions_iff.mpr h]

end Lanes.Unicode
