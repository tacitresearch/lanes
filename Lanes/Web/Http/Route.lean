/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic
public import Std.Data.String.ToNat

/-!
Typed routes. A `Route α` is one description of a URL shape that both prints links and matches
requests, so the two cannot drift apart: `Route.match?_link` proves a link printed by a route is
matched by that route, with the value it was printed from. Views take their links from routes,
so a link to a route that does not exist does not compile.

Use it for every URL an application serves or prints: declare each route once
(`Route.get`, `Route.post` and the rest over a `Path`: `Path.root`, `Path.seg`, `Path.slug`,
`Path.nat`, `Path.int64`, `Path.refine` for a refined id, `Path.map` to name several captures,
with optional `Query` parameters), and take links from `Route.link`, forms from the `Form`
component, redirects from `Response.redirectFor`, and test requests from `Route.request` and
`Route.formRequest` (`Lanes.Testing.Route`). Instead of: path strings, `s!"/posts/{id}"`, or
splitting `request.path` in a handler (`docs/ROUTES.md`).
-/

@[expose] public section

namespace Lanes.Http

/-- What a path segment must be to reach the server as it was written: not empty, not `.` or
`..`, and containing no `/` or `\`, which could otherwise sneak a path separator into a `Slug` via
percent-decoding (`%2F` / `%5C`). -/
def Segment.Clean (s : String) : Prop :=
  s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ '/' ∉ s.toList ∧ '\\' ∉ s.toList

instance (s : String) : Decidable (Segment.Clean s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Canonical decimal spelling of an `Int64` (`0`, `42`, `-7`, `-9223372036854775808`). -/
def Path.printInt64 (n : Int64) : String :=
  if 0 ≤ n.toInt then toString n.toInt.toNat
  else "-" ++ toString (-n.toInt).toNat

/-- Parse a canonical decimal `Int64` segment; rejects non-canonical forms (`007`, `+5`, `-0`)
and overflow/underflow without wraparound. -/
def Path.parseInt64? (s : String) : Option Int64 :=
  match s.toList with
  | '-' :: rest =>
    match (String.ofList rest).toNat? with
    | some k =>
      let candidate := Int64.ofInt (-Int.ofNat k)
      if Path.printInt64 candidate = s then some candidate else none
    | none => none
  | _ =>
    match s.toNat? with
    | some k =>
      let candidate := Int64.ofInt (Int.ofNat k)
      if Path.printInt64 candidate = s then some candidate else none
    | none => none

/-- Structural shape of a single URL path segment matcher, used for decidable route-disjointness
checks (`Router.routesDisjoint`). -/
inductive SegPat where
  | lit (s : String)
  | nat
  | int64
  | any
  deriving DecidableEq, Repr

namespace SegPat

def accepts : SegPat → String → Bool
  | .lit t, s => s == t
  | .nat, s => (s.toNat?.filter fun n => toString n = s).isSome
  | .int64, s => (Path.parseInt64? s).isSome
  | .any, _ => true

def acceptsPrefix : List SegPat → List String → Option (List String)
  | [], segs => some segs
  | pat :: pats, s :: segs =>
    if pat.accepts s then acceptsPrefix pats segs else none
  | _ :: _, [] => none

theorem acceptsPrefix_append (p q : List SegPat) (segs : List String) :
    acceptsPrefix (p ++ q) segs = (acceptsPrefix p segs).bind (acceptsPrefix q) := by
  induction p generalizing segs with
  | nil => rfl
  | cons pat pats ih =>
    cases segs with
    | nil => rfl
    | cons s rest =>
      simp only [List.cons_append, acceptsPrefix]
      split
      · exact ih rest
      · rfl

/-- Computable sufficient check that two segment matchers accept no common segment. -/
def disjoint : SegPat → SegPat → Bool
  | .lit a, .lit b => a != b
  | .lit a, .nat | .nat, .lit a => !accepts .nat a
  | .lit a, .int64 | .int64, .lit a => !accepts .int64 a
  | _, _ => false

def listDisjointExact : List SegPat → List SegPat → Bool
  | [], [] => false
  | [], _ :: _ | _ :: _, [] => true
  | p :: ps, q :: qs => p.disjoint q || listDisjointExact ps qs

def prefixDisjointExact : List SegPat → List SegPat → Bool
  | [], _ => false
  | _ :: _, [] => true
  | w :: ws, e :: es => w.disjoint e || prefixDisjointExact ws es

def prefixDisjointPrefix : List SegPat → List SegPat → Bool
  | [], _ | _, [] => false
  | a :: as, b :: bs => a.disjoint b || prefixDisjointPrefix as bs

end SegPat

/-- Complete URL path shape for an endpoint (exact route, terminal catch-all route, or finite set
of static asset paths). -/
inductive PathPat where
  | exact (segs : List SegPat)
  | prefixWild (segs : List SegPat)
  | staticPaths (paths : List (List String))
  deriving DecidableEq, Repr

namespace PathPat

def accepts : PathPat → List String → Bool
  | .exact pats, segs => SegPat.acceptsPrefix pats segs == some []
  | .prefixWild pats, segs => (SegPat.acceptsPrefix pats segs).isSome
  | .staticPaths paths, segs => paths.contains segs

def prependSeg (name : String) : PathPat → PathPat
  | .exact pats => .exact (.lit name :: pats)
  | .prefixWild pats => .prefixWild (.lit name :: pats)
  | .staticPaths paths => .staticPaths (paths.map (name :: ·))

def prepend : List String → PathPat → PathPat
  | [], pat => pat
  | s :: rest, pat => prependSeg s (prepend rest pat)

theorem accepts_prependSeg (name : String) (pat : PathPat) (segs : List String) :
    (pat.prependSeg name).accepts segs =
      match segs with
      | [] => false
      | s :: rest => (s == name) && pat.accepts rest := by
  cases pat with
  | exact pats =>
    cases segs with
    | nil => rfl
    | cons s rest =>
      simp only [prependSeg, accepts, SegPat.acceptsPrefix, SegPat.accepts]
      by_cases h : (s == name) = true
      · simp [h]
      · simp [h]
  | prefixWild pats =>
    cases segs with
    | nil => rfl
    | cons s rest =>
      simp only [prependSeg, accepts, SegPat.acceptsPrefix, SegPat.accepts]
      by_cases h : (s == name) = true
      · simp [h]
      · simp [h]
  | staticPaths paths =>
    cases segs with
    | nil =>
      simp only [prependSeg, accepts, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map]
      rintro ⟨_, _, h⟩
      cases h
    | cons s rest =>
      simp only [prependSeg, accepts, List.contains_eq_mem]
      by_cases hs : s = name
      · subst hs
        simp [List.mem_map]
      · have hbeq : (s == name) = false := beq_eq_false_iff_ne.mpr hs
        simp only [hbeq, Bool.false_and, decide_eq_false_iff_not, List.mem_map]
        rintro ⟨_, _, h⟩
        cases h
        exact hs rfl

/-- Computable sufficient check that two `PathPat`s accept no common segment list. -/
def disjoint : PathPat → PathPat → Bool
  | .exact a, .exact b => SegPat.listDisjointExact a b
  | .prefixWild w, .exact e | .exact e, .prefixWild w => SegPat.prefixDisjointExact w e
  | .prefixWild a, .prefixWild b => SegPat.prefixDisjointPrefix a b
  | .staticPaths ps, q => ps.all fun segs => !q.accepts segs
  | p, .staticPaths qs => qs.all fun segs => !p.accepts segs

end PathPat

/-- A printer and a parser for a run of path segments that carry an `α`. `sound` is what makes
it a route and not two unrelated functions. `clean` is what makes its links safe to follow: no
segment is empty, so a link cannot begin with `//` and name another host. `fits` ties `parse` to
its structural `pattern` for decidable route-disjointness checks. -/
structure Path (α : Type) where
  print : α → List String
  parse : List String → Option (α × List String)
  pattern : List SegPat
  sound : ∀ a rest, parse (print a ++ rest) = some (a, rest)
  clean : ∀ a, ∀ s ∈ print a, Segment.Clean s
  fits : ∀ segs a rest, parse segs = some (a, rest) → SegPat.acceptsPrefix pattern segs = some rest

/-- A piece of text that can be a path segment. -/
structure Slug where
  text : String
  clean : Segment.Clean text

namespace Slug

def ofString? (s : String) : Option Slug :=
  if h : Segment.Clean s then some ⟨s, h⟩ else none

instance : ToString Slug := ⟨(·.text)⟩

instance : DecidableEq Slug := fun a b =>
  if h : a.text = b.text then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun heq => h (heq ▸ rfl))

instance : Inhabited Slug := ⟨⟨"_", by decide⟩⟩

instance : Repr Slug where
  reprPrec s p := reprPrec s.text p

end Slug

namespace Path

/-- A fixed segment, such as `accounts`. -/
def seg (name : String) (h : Segment.Clean name := by decide) : Path Unit where
  print _ := [name]
  parse
    | s :: rest => if s = name then some ((), rest) else none
    | [] => none
  pattern := [.lit name]
  sound _ rest := by simp
  clean _ s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ h
  fits segs _ rest hp := by
    cases segs with
    | nil => cases hp
    | cons s tail =>
      dsimp only at hp
      split at hp
      · rename_i heq; cases hp; subst heq; simp [SegPat.acceptsPrefix, SegPat.accepts]
      · cases hp

def slug : Path Slug where
  print s := [s.text]
  parse
    | s :: rest => (Slug.ofString? s).map (·, rest)
    | [] => none
  pattern := [.any]
  sound s rest := by simp [Slug.ofString?, s.clean]
  clean a s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ a.clean
  fits segs _ rest hp := by
    cases segs with
    | nil => cases hp
    | cons s tail =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, _, rfl⟩ := hp
      rfl

private theorem toString_nat_clean (n : Nat) : Segment.Clean (toString n) := by
  have hdigit : ∀ c ∈ (toString n).toList, c.isDigit = true := fun c hc => by
    rw [show toString n = n.repr from rfl, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  refine ⟨Nat.repr_ne_empty, ?_, ?_, ?_, ?_⟩
  · intro heq; rw [heq] at hdigit; exact absurd (hdigit '.' (by simp)) (by decide)
  · intro heq; rw [heq] at hdigit; exact absurd (hdigit '.' (by simp)) (by decide)
  · intro hc; exact absurd (hdigit '/' hc) (by decide)
  · intro hc; exact absurd (hdigit '\\' hc) (by decide)

/-- Only the canonical spelling is a number: `7`, not `007`, so one resource has one URL. -/
def nat : Path Nat where
  print n := [toString n]
  parse
    | s :: rest => (s.toNat?.filter fun n => toString n = s).map (·, rest)
    | [] => none
  pattern := [.nat]
  sound n rest := by simp
  clean n s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ toString_nat_clean n
  fits segs _ rest hp := by
    cases segs with
    | nil => cases hp
    | cons s tail =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨_, hflt, _, rfl⟩ := hp
      simp only [SegPat.acceptsPrefix, SegPat.accepts, hflt, Option.isSome_some, ↓reduceIte]

private theorem toString_nat_toList_head_ne_dash (n : Nat) :
    ∀ cs, (toString n).toList = '-' :: cs → False := by
  intro cs h
  have hdigit : ∀ c ∈ (toString n).toList, c.isDigit = true := fun c hc => by
    rw [show toString n = n.repr from rfl, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hd := hdigit '-' (by rw [h]; exact List.mem_cons_self)
  exact absurd hd (by decide)

/-- Every `Int64` printed by `printInt64` parses back to itself. -/
theorem parseInt64?_printInt64 (n : Int64) : parseInt64? (printInt64 n) = some n := by
  unfold parseInt64? printInt64
  by_cases h : 0 ≤ n.toInt
  · simp only [h, ↓reduceIte]
    have hnat : Int.ofNat n.toInt.toNat = n.toInt := Int.toNat_of_nonneg h
    have hn : Int64.ofInt (Int.ofNat n.toInt.toNat) = n := by
      rw [hnat, Int64.ofInt_toInt]
    have hparse : (toString n.toInt.toNat).toNat? = some n.toInt.toNat := by simp
    split
    · next cs heq => exact absurd heq (toString_nat_toList_head_ne_dash n.toInt.toNat cs)
    · rw [hparse]
      dsimp only
      rw [hn]
      simp [h]
  · simp only [h, ↓reduceIte]
    have hneg : n.toInt < 0 := Int.not_le.mp h
    have hstr : ("-" ++ toString (-n.toInt).toNat).toList =
        '-' :: (toString (-n.toInt).toNat).toList := by
      simp [String.toList_append]
    rw [hstr]
    have hof : String.ofList (toString (-n.toInt).toNat).toList = toString (-n.toInt).toNat :=
      String.ofList_toList
    have hnat : ((-n.toInt).toNat : Int) = -n.toInt := Int.toNat_of_nonneg (by omega)
    have hn : Int64.ofInt (-Int.ofNat (-n.toInt).toNat) = n := by
      have heq : (-Int.ofNat (-n.toInt).toNat) = n.toInt := by
        change -((-n.toInt).toNat : Int) = n.toInt
        omega
      rw [heq, Int64.ofInt_toInt]
    have hparse : (toString (-n.toInt).toNat).toNat? = some (-n.toInt).toNat := by simp
    simp only [hof, hparse, hn, h, ↓reduceIte]

/-- Any string accepted by `parseInt64?` is the canonical spelling of the parsed `Int64`. -/
theorem printInt64_of_parseInt64? {s : String} {n : Int64} (h : parseInt64? s = some n) :
    printInt64 n = s := by
  unfold parseInt64? at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h
    · cases h
  · split at h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h
    · cases h

theorem printInt64_clean (n : Int64) : Segment.Clean (printInt64 n) := by
  unfold printInt64
  by_cases h : 0 ≤ n.toInt
  · simp only [h, ↓reduceIte]
    exact toString_nat_clean n.toInt.toNat
  · simp only [h, ↓reduceIte]
    have hdigit : ∀ c ∈ (toString (-n.toInt).toNat).toList, c.isDigit = true := fun c hm => by
      rw [show toString (-n.toInt).toNat = (-n.toInt).toNat.repr from rfl, Nat.toList_repr] at hm
      exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro heq; have := congrArg String.toList heq; simp [String.toList_append] at this
    · intro heq; have := congrArg String.toList heq; simp [String.toList_append] at this
    · intro heq; have := congrArg String.toList heq; simp [String.toList_append] at this
    · intro hmem
      simp only [String.toList_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · rw [show "-".toList = ['-'] from rfl] at h1; simp at h1
      · exact absurd (hdigit '/' h2) (by decide)
    · intro hmem
      simp only [String.toList_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · rw [show "-".toList = ['-'] from rfl] at h1; simp at h1
      · exact absurd (hdigit '\\' h2) (by decide)

/-- Canonical decimal `Int64` primary-key path segment (`0`, `42`, `-7`). -/
def int64 : Path Int64 where
  print n := [printInt64 n]
  parse
    | s :: rest => (parseInt64? s).map (·, rest)
    | [] => none
  pattern := [.int64]
  sound n rest := by simp [parseInt64?_printInt64]
  clean n s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ printInt64_clean n
  fits segs _ rest hp := by
    cases segs with
    | nil => cases hp
    | cons s tail =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨n, hn, _, rfl⟩ := hp
      simp [SegPat.acceptsPrefix, SegPat.accepts, hn]

def root : Path Unit where
  print _ := []
  parse rest := some ((), rest)
  pattern := []
  sound _ _ := rfl
  clean _ _ hs := nomatch hs
  fits _ _ _ hp := by cases hp; rfl

/-- One path after another, its captures paired: `"users" /> .int64 </> "posts" /> .int64` is a
`Path (Int64 × Int64)`. `Path.map` names them. -/
protected def append {α β : Type} (p : Path α) (q : Path β) : Path (α × β) where
  print x := p.print x.1 ++ q.print x.2
  parse segments := do
    let (a, rest) ← p.parse segments
    let (b, rest) ← q.parse rest
    return ((a, b), rest)
  pattern := p.pattern ++ q.pattern
  sound x rest := by simp [List.append_assoc, p.sound, q.sound]
  clean x s hs := (List.mem_append.mp hs).elim (p.clean x.1 s) (q.clean x.2 s)
  fits segs _ rest hp := by
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hp
    obtain ⟨⟨a, mid⟩, hp1, ⟨b, rest'⟩, hp2, hpair⟩ := hp
    cases hpair
    rw [SegPat.acceptsPrefix_append, p.fits segs a mid hp1]
    exact q.fits mid b rest' hp2

@[inherit_doc] infixr:55 " </> " => Path.append

-- `forth` is a law on the caller, read by `refine_parse_eq_some`; no field of the path needs it.
set_option linter.unusedVariables false in
/-- A capture narrowed to the values `of?` accepts, such as a refined id:
`.int64.refine OrderId.of? (·.val) (fun _ => …) (fun _ _ h => …)` reads `/orders/7` as an
`OrderId`. A segment `of?` refuses (`-1`) matches no route, so it is answered `404` as any unknown
path is, before a handler runs. `of?` and `val` agree (`back`, `forth`): a link reads back as its
value (`Path.sound`), and a `β` has one URL (`refine_parse_eq_some`). Where every capture is a `β`,
`Path.map` is the one to use. Use it instead of a capture read as an `Int64` or text and checked in
the handler. -/
def refine {α β : Type} (of? : α → Option β) (val : β → α) (p : Path α)
    (back : ∀ b, of? (val b) = some b) (forth : ∀ a b, of? a = some b → val b = a) : Path β where
  print b := p.print (val b)
  parse segments := (p.parse segments).bind fun (a, rest) => (of? a).map (·, rest)
  pattern := p.pattern
  sound b rest := by simp [p.sound, back]
  clean b := p.clean (val b)
  fits segs b rest hp := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hp
    obtain ⟨⟨a, rest'⟩, hp, _, _, _, rfl⟩ := hp
    exact p.fits segs a rest' hp

/-- A path's captures read as a `β`, such as a structure that names them:
`("users" /> .int64 </> "posts" /> .int64).map (fun (user, post) => { user, post })
(fun r => (r.user, r.post))`, so a link takes `{ user := 7, post := 42 }` and a handler reads
`r.captures.post`. `toB` and `fromB` are inverse (`back`, `forth`): a link reads back as its value
(`Path.sound`), and a `β` has one URL, as each capture's value does, since no capture is dropped.
For a structure built from its own fields both hold by `rfl`. It is `Path.refine` whose
`of?` accepts every capture. Which capture is which field is
what the binder `fun (user, post)` says, in the URL's order: nothing checks that against the
field names, so captures of one type can still be swapped here. -/
def map {α β : Type} (toB : α → β) (fromB : β → α) (p : Path α)
    (back : ∀ b, toB (fromB b) = b := by intro; rfl)
    (forth : ∀ a, fromB (toB a) = a := by intro; rfl) : Path β :=
  p.refine (fun a => some (toB a)) fromB (fun b => congrArg some (back b))
    (fun a _ h => by cases h; exact forth a)

/-- A fixed prefix: `"accounts" /> nat`. -/
def pre {α : Type} (name : String) (p : Path α) (h : Segment.Clean name := by decide) :
    Path α where
  print a := name :: p.print a
  parse
    | s :: rest => if s = name then p.parse rest else none
    | [] => none
  pattern := .lit name :: p.pattern
  sound a rest := by simp [p.sound]
  clean a s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact p.clean a s hs
  fits segs a rest hp := by
    cases segs with
    | nil => cases hp
    | cons s tail =>
      dsimp only at hp
      split at hp
      · rename_i heq; subst heq; simp [SegPat.acceptsPrefix, SegPat.accepts, p.fits tail a rest hp]
      · cases hp

@[inherit_doc] infixr:60 " /> " => pre

/-- A fixed suffix: `"u" /> .slug </ "posts"`. -/
def post {α : Type} (p : Path α) (name : String) (h : Segment.Clean name := by decide) :
    Path α where
  print a := p.print a ++ [name]
  parse segments := do
    let (a, rest) ← p.parse segments
    match rest with
    | s :: tail => if s = name then some (a, tail) else none
    | [] => none
  pattern := p.pattern ++ [.lit name]
  sound a rest := by
    rw [List.append_assoc, p.sound]
    simp
  clean a s hs := by
    rcases List.mem_append.mp hs with hs | hs
    · exact p.clean a s hs
    · simp only [List.mem_singleton] at hs; exact hs ▸ h
  fits segs a rest hp := by
    simp only [Bind.bind, Option.bind_eq_some_iff] at hp
    obtain ⟨⟨a', mid⟩, hp1, hmid⟩ := hp
    cases mid with
    | nil => cases hmid
    | cons s tail =>
      dsimp only at hmid
      split at hmid
      · rename_i heq
        have h1 := p.fits segs a' (s :: tail) hp1
        cases hmid
        subst heq
        rw [SegPat.acceptsPrefix_append, h1]
        simp [SegPat.acceptsPrefix, SegPat.accepts]
      · cases hmid

@[inherit_doc] infixl:65 " </ " => post

@[simp] theorem append_print {α β : Type} (p : Path α) (q : Path β) (x : α × β) :
    (p </> q).print x = p.print x.1 ++ q.print x.2 := rfl

@[simp] theorem append_pattern {α β : Type} (p : Path α) (q : Path β) :
    (p </> q).pattern = p.pattern ++ q.pattern := rfl

@[simp] theorem append_parse {α β : Type} (p : Path α) (q : Path β) (segs : List String) :
    (p </> q).parse segs =
      (p.parse segs).bind fun (a, rest) => (q.parse rest).map fun (b, rest) => ((a, b), rest) := by
  simp only [Path.append, Bind.bind, Pure.pure]
  cases p.parse segs <;> simp only [Option.bind_none, Option.bind_some]
  cases q.parse _ <;> rfl

@[simp] theorem refine_print {α β : Type} (of? : α → Option β) (val : β → α) (p : Path α)
    (back : ∀ b, of? (val b) = some b) (forth : ∀ a b, of? a = some b → val b = a) (b : β) :
    (p.refine of? val back forth).print b = p.print (val b) := rfl

@[simp] theorem refine_pattern {α β : Type} (of? : α → Option β) (val : β → α) (p : Path α)
    (back : ∀ b, of? (val b) = some b) (forth : ∀ a b, of? a = some b → val b = a) :
    (p.refine of? val back forth).pattern = p.pattern := rfl

@[simp] theorem refine_parse {α β : Type} (of? : α → Option β) (val : β → α) (p : Path α)
    (back : ∀ b, of? (val b) = some b) (forth : ∀ a b, of? a = some b → val b = a)
    (segs : List String) :
    (p.refine of? val back forth).parse segs =
      (p.parse segs).bind fun (a, rest) => (of? a).map (·, rest) := rfl

/-- A refined path reads a `b` exactly where its path reads `val b`, so two URLs do not name one
`b`. -/
theorem refine_parse_eq_some {α β : Type} (of? : α → Option β) (val : β → α) (p : Path α)
    (back : ∀ b, of? (val b) = some b) (forth : ∀ a b, of? a = some b → val b = a)
    (segs : List String) (b : β) (rest : List String) :
    (p.refine of? val back forth).parse segs = some (b, rest) ↔
      p.parse segs = some (val b, rest) := by
  simp only [refine_parse, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨a, r, h, b', hb', rfl, rfl⟩
    rwa [forth a b' hb']
  · intro h
    exact ⟨val b, rest, h, b, back b, rfl, rfl⟩

/-- A capture `of?` refuses matches nothing: the request is answered as an unknown path is. -/
theorem refine_parse_eq_none {α β : Type} (of? : α → Option β) (val : β → α) (p : Path α)
    (back : ∀ b, of? (val b) = some b) (forth : ∀ a b, of? a = some b → val b = a)
    {segs : List String} {a : α} {rest : List String} (h : p.parse segs = some (a, rest))
    (hno : of? a = none) :
    (p.refine of? val back forth).parse segs = none := by
  simp [h, hno]

@[simp] theorem map_print {α β : Type} (toB : α → β) (fromB : β → α) (p : Path α)
    (back : ∀ b, toB (fromB b) = b) (forth : ∀ a, fromB (toB a) = a) (b : β) :
    (p.map toB fromB back forth).print b = p.print (fromB b) := rfl

@[simp] theorem map_pattern {α β : Type} (toB : α → β) (fromB : β → α) (p : Path α)
    (back : ∀ b, toB (fromB b) = b) (forth : ∀ a, fromB (toB a) = a) :
    (p.map toB fromB back forth).pattern = p.pattern := rfl

@[simp] theorem map_parse {α β : Type} (toB : α → β) (fromB : β → α) (p : Path α)
    (back : ∀ b, toB (fromB b) = b) (forth : ∀ a, fromB (toB a) = a) (segs : List String) :
    (p.map toB fromB back forth).parse segs = (p.parse segs).map fun (a, rest) => (toB a, rest) := by
  simp only [map, refine_parse]
  cases p.parse segs <;> rfl

/-- A mapped path reads a `b` exactly where its path reads `fromB b`: no segment goes unread
into a value, so two URLs do not name one `b`. -/
theorem map_parse_eq_some {α β : Type} (toB : α → β) (fromB : β → α) (p : Path α)
    (back : ∀ b, toB (fromB b) = b) (forth : ∀ a, fromB (toB a) = a) (segs : List String)
    (b : β) (rest : List String) :
    (p.map toB fromB back forth).parse segs = some (b, rest) ↔
      p.parse segs = some (fromB b, rest) :=
  refine_parse_eq_some _ _ p _ _ segs b rest

/-- Prepend a list of clean fixed segments to a `Path`. -/
private def prefixList {α : Type} : (segs : List String) → (∀ s ∈ segs, Segment.Clean s) → Path α → Path α
  | [], _, p => p
  | s :: rest, hc, p =>
    pre s (prefixList rest (fun x hx => hc x (List.mem_cons_of_mem s hx)) p)
      (hc s List.mem_cons_self)

private theorem prefixList_print {α : Type} (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
    (p : Path α) (a : α) :
    (prefixList segs hc p).print a = segs ++ p.print a := by
  induction segs with
  | nil => rfl
  | cons s rest ih => simp [prefixList, pre, ih]

end Path

/-- Complete route path: either an exact composable `Path α` or a terminal catch-all
`/prefix/*rest` returning `α × List Slug`. Separating `catchAll` here keeps `Path.sound`'s
append law intact while preserving `RoutePath.match?_link` across exact, catch-all, and mounted
routes. -/
structure RoutePath (α : Type) where
  print : α → List String
  parseExact : List String → Option α
  pattern : PathPat
  sound : ∀ a, parseExact (print a) = some a
  clean : ∀ a, ∀ s ∈ print a, Segment.Clean s
  fits : ∀ segs a, parseExact segs = some a → pattern.accepts segs = true

namespace RoutePath

private theorem mapM_slug_ofString? (slugs : List Slug) :
    (slugs.map (·.text)).mapM Slug.ofString? = some slugs := by
  induction slugs with
  | nil => rfl
  | cons s rest ih =>
    simp [Slug.ofString?, s.clean, ih]

/-- Lift an exact composable `Path α` into a `RoutePath α`. -/
def exact {α : Type} (p : Path α) : RoutePath α where
  print := p.print
  parseExact segs :=
    match p.parse segs with
    | some (a, []) => some a
    | _ => none
  pattern := .exact p.pattern
  sound a := by
    have h := p.sound a []
    simp only [List.append_nil] at h
    simp [h]
  clean := p.clean
  fits segs _ hp := by
    cases h : p.parse segs with
    | none => simp [h] at hp
    | some pair =>
      rcases pair with ⟨a', tail⟩
      cases tail with
      | nil =>
        simp only [h, Option.some.injEq] at hp
        subst hp
        simp [PathPat.accepts, p.fits segs a' [] h]
      | cons _ _ => simp [h] at hp

/-- Terminal catch-all wildcard path (`/files/*path`): parses `p` then captures every remaining
clean segment as `List Slug`. -/
def catchAll {α : Type} (p : Path α) : RoutePath (α × List Slug) where
  print x := p.print x.1 ++ x.2.map (·.text)
  parseExact segs := do
    let (a, rest) ← p.parse segs
    let slugs ← rest.mapM Slug.ofString?
    return (a, slugs)
  pattern := .prefixWild p.pattern
  sound x := by
    rcases x with ⟨a, tail⟩
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [p.sound]
    dsimp only
    rw [mapM_slug_ofString?]
  clean x s hs := by
    rcases List.mem_append.mp hs with h1 | h2
    · exact p.clean x.1 s h1
    · rcases List.mem_map.mp h2 with ⟨sl, _, rfl⟩
      exact sl.clean
  fits segs _ hp := by
    simp only [Bind.bind, Option.bind_eq_some_iff] at hp
    obtain ⟨⟨a, rest⟩, hp1, _⟩ := hp
    simp [PathPat.accepts, p.fits segs a rest hp1]

/-- Prepend a clean fixed segment to a `RoutePath`. -/
def pre {α : Type} (name : String) (rp : RoutePath α) (h : Segment.Clean name := by decide) :
    RoutePath α where
  print a := name :: rp.print a
  parseExact
    | s :: rest => if s = name then rp.parseExact rest else none
    | [] => none
  pattern := rp.pattern.prependSeg name
  sound a := by simp [rp.sound]
  clean a s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact rp.clean a s hs
  fits segs a hp := by
    cases segs with
    | nil => cases hp
    | cons s rest =>
      dsimp only at hp
      split at hp
      · rename_i heq
        subst heq
        rw [PathPat.accepts_prependSeg]
        simp [rp.fits rest a hp]
      · cases hp

/-- Prepend a list of clean fixed segments to a `RoutePath`. -/
def prefixList {α : Type} :
    (segs : List String) → (∀ s ∈ segs, Segment.Clean s) → RoutePath α → RoutePath α
  | [], _, rp => rp
  | s :: rest, hc, rp =>
    pre s (prefixList rest (fun x hx => hc x (List.mem_cons_of_mem s hx)) rp)
      (hc s List.mem_cons_self)

theorem prefixList_print {α : Type} (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
    (rp : RoutePath α) (a : α) :
    (prefixList segs hc rp).print a = segs ++ rp.print a := by
  induction segs with
  | nil => rfl
  | cons s rest ih => simp [prefixList, pre, ih]

/-- Percent-encoded URL path for `a`. -/
def link {α : Type} (rp : RoutePath α) (a : α) : String :=
  "/" ++ "/".intercalate ((rp.print a).map percentEncode)

/-- Any segments printed by a `RoutePath` (exact, catch-all, or prefixed) parse back to `a`. -/
theorem match?_link {α : Type} (rp : RoutePath α) (a : α) :
    rp.parseExact (rp.print a) = some a :=
  rp.sound a

end RoutePath

/-- Typed query parameter extractor and printer. -/
structure Query (β : Type) where
  parse : List (String × String) → Except String β
  print : β → List (String × String)

namespace Query

def unit : Query Unit where
  parse _ := .ok ()
  print _ := []

def optString (key : String) : Query (Option String) where
  parse qs := .ok ((qs.find? (·.1 == key)).map (·.2))
  print
    | none => []
    | some v => [(key, v)]

def reqString (key : String) : Query String where
  parse qs :=
    match qs.find? (·.1 == key) with
    | some (_, v) => .ok v
    | none => .error s!"missing query parameter `{key}`"
  print v := [(key, v)]

def optNat (key : String) : Query (Option Nat) where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .ok none
    | some (_, v) =>
      match v.toNat? with
      | some n => .ok (some n)
      | none => .error s!"invalid nat query parameter `{key}`"
  print
    | none => []
    | some n => [(key, toString n)]

def reqNat (key : String) : Query Nat where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .error s!"missing query parameter `{key}`"
    | some (_, v) =>
      match v.toNat? with
      | some n => .ok n
      | none => .error s!"invalid nat query parameter `{key}`"
  print n := [(key, toString n)]

def optInt64 (key : String) : Query (Option Int64) where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .ok none
    | some (_, v) =>
      match Path.parseInt64? v with
      | some n => .ok (some n)
      | none => .error s!"invalid int64 query parameter `{key}`"
  print
    | none => []
    | some n => [(key, Path.printInt64 n)]

def reqInt64 (key : String) : Query Int64 where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .error s!"missing query parameter `{key}`"
    | some (_, v) =>
      match Path.parseInt64? v with
      | some n => .ok n
      | none => .error s!"invalid int64 query parameter `{key}`"
  print n := [(key, Path.printInt64 n)]

private def parseBool? (s : String) : Option Bool :=
  match s.toLower with
  | "true" | "1" | "yes" => some true
  | "false" | "0" | "no" => some false
  | _ => none

@[no_expose] def optBool (key : String) : Query (Option Bool) where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .ok none
    | some (_, v) =>
      match parseBool? v with
      | some b => .ok (some b)
      | none => .error s!"invalid bool query parameter `{key}`"
  print
    | none => []
    | some b => [(key, if b then "true" else "false")]

@[no_expose] def reqBool (key : String) : Query Bool where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .error s!"missing query parameter `{key}`"
    | some (_, v) =>
      match parseBool? v with
      | some b => .ok b
      | none => .error s!"invalid bool query parameter `{key}`"
  print b := [(key, if b then "true" else "false")]

/-- Boolean query flag defaulting to `default` when absent. -/
@[no_expose] def flag (key : String) (default : Bool := false) : Query Bool where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .ok default
    | some (_, "") => .ok true
    | some (_, v) =>
      match parseBool? v with
      | some b => .ok b
      | none => .error s!"invalid bool query parameter `{key}`"
  print b := if b == default then [] else [(key, if b then "true" else "false")]

/-- Multi-valued string query parameter (`?tag=a&tag=b`). -/
def manyString (key : String) : Query (List String) where
  parse qs := .ok (qs.filterMap fun (k, v) => if k == key then some v else none)
  print vs := vs.map (key, ·)

/-- Multi-valued `Int64` query parameter (`?id=1&id=2`). -/
def manyInt64 (key : String) : Query (List Int64) where
  parse qs :=
    let vals := qs.filterMap fun (k, v) => if k == key then some v else none
    vals.mapM fun v =>
      match Path.parseInt64? v with
      | some n => .ok n
      | none => .error s!"invalid int64 query parameter `{key}`"
  print ns := ns.map fun n => (key, Path.printInt64 n)

/-- Combine two query specs into a pair. -/
def both {α β : Type} (a : Query α) (b : Query β) : Query (α × β) where
  parse qs := do
    let va ← a.parse qs
    let vb ← b.parse qs
    return (va, vb)
  print x := a.print x.1 ++ b.print x.2

/-- Transform a query spec via a bijection or parser/printer pair. -/
def map {α β : Type} (toB : α → β) (fromB : β → α) (q : Query α) : Query β where
  parse qs := (q.parse qs).map toB
  print b := q.print (fromB b)

/-- Percent-encoded query string suffix (empty or starting with `?`). -/
private def encodeQuery (pairs : List (String × String)) : String :=
  if pairs.isEmpty then ""
  else "?" ++ "&".intercalate (pairs.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v)

end Query

/-- How a router handles a trailing slash (decoded as a trailing `""` path segment). -/
inductive TrailingSlashPolicy where
  | strict
  | strip
  | redirect
  deriving DecidableEq, Repr

namespace TrailingSlashPolicy

/-- Whether `segs` ends with a trailing empty segment representing a trailing slash (e.g.
`/posts/` decoded as `["posts", ""]`). -/
def hasTrailingSlash (segs : List String) : Bool :=
  match segs.reverse with
  | "" :: _ :: _ => true
  | _ => false

/-- Normalize `segs` under `policy`. -/
def normalize (policy : TrailingSlashPolicy) (segs : List String) : List String :=
  match policy with
  | .strict => segs
  | .strip | .redirect =>
    match segs.reverse with
    | "" :: rest => rest.reverse
    | _ => segs

/-- Canonical redirect target (`Location` header) when `policy = .redirect` and `req.path` has a
trailing slash, preserving query parameters and stripping leading empty segments so `Location` is
never protocol-relative (`//…`). Returns `none` otherwise. -/
@[no_expose] def redirectTarget? (policy : TrailingSlashPolicy) (req : Request) : Option String :=
  match policy with
  | .redirect =>
    match req.path.reverse with
    | "" :: rest =>
      let clean := rest.reverse.dropWhile (· == "")
      some ("/" ++ "/".intercalate (clean.map percentEncode) ++ Query.encodeQuery req.query)
    | _ => none
  | .strict | .strip => none

end TrailingSlashPolicy

/-- A typed HTTP route combining method, `RoutePath` (exact or terminal catch-all), and typed
`Query` parameters. -/
structure Route (α : Type) (β : Type := Unit) where
  method : Method
  path : RoutePath α
  query : Query β

namespace Route

def get {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.get, .exact p, query⟩
def head {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.head, .exact p, query⟩
def post {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.post, .exact p, query⟩
def put {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.put, .exact p, query⟩
def patch {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.patch, .exact p, query⟩
def delete {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.delete, .exact p, query⟩
def options {α β : Type} (p : Path α) (query : Query β := by exact .unit) : Route α β :=
  ⟨.options, .exact p, query⟩

/-- Terminal catch-all `GET` route (`/files/*path`). -/
def catchAllGet {α β : Type} (p : Path α) (query : Query β := by exact .unit) :
    Route (α × List Slug) β :=
  ⟨.get, .catchAll p, query⟩

/-- Prefix a route under a mounted sub-router's clean path segments (preserving `link`). -/
def under {α β : Type} (segs : List String) (r : Route α β)
    (hc : ∀ s ∈ segs, Segment.Clean s := by decide) : Route α β :=
  { r with path := r.path.prefixList segs hc }

def matchPath? {α β : Type} (r : Route α β) (segs : List String) : Option α :=
  r.path.parseExact segs

def match? {α β : Type} (r : Route α β) (req : Request) : Option (α × Except String β) :=
  if req.method = r.method then
    (r.path.parseExact req.path).map fun a => (a, r.query.parse req.query)
  else none

theorem fits_match? {α β : Type} (r : Route α β) (req : Request)
    (hm : (r.match? req).isSome = true) :
    req.method = r.method ∧ r.path.pattern.accepts req.path = true := by
  unfold match? at hm
  split at hm
  · rename_i hmeth
    simp only [Option.isSome_map, Option.isSome_iff_exists] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨hmeth, r.path.fits req.path a ha⟩
  · cases hm

/-- A request the route matches has a path the route matches: the methods a router allows on a
path (`Router.allowedMethods`) include every method a request on it is matched under. -/
theorem matchPath?_of_match? {α β : Type} (r : Route α β) (req : Request)
    (hm : (r.match? req).isSome = true) : (r.matchPath? req.path).isSome = true := by
  unfold match? at hm
  split at hm
  · simpa [matchPath?] using hm
  · cases hm

def link {α β : Type} (r : Route α β) (a : α) : String :=
  r.path.link a

@[no_expose] def linkWithParams {α β : Type} (r : Route α β) (a : α) (b : β) : String :=
  r.link a ++ Query.encodeQuery (r.query.print b)

/-- **Any link printed by a `Route` (exact, `.catchAll`, or mounted `.under`) matches back
to the exact value it was printed from.** -/
theorem match?_link {α β : Type} (r : Route α β) (a : α) (req : Request)
    (hm : req.method = r.method) (hp : req.path = r.path.print a) :
    r.match? req = some (a, r.query.parse req.query) := by
  simp [match?, hm, hp, RoutePath.match?_link]

/-- `Route.under` prepends the mount prefix to `Route.link`. -/
theorem under_link {α β : Type} (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
    (r : Route α β) (a : α) :
    (r.under segs hc).link a =
      "/" ++ "/".intercalate ((segs ++ r.path.print a).map percentEncode) := by
  simp [under, link, RoutePath.link, RoutePath.prefixList_print]

/-- The segments of a link decode to the path the route printed, whatever characters it has. -/
theorem decode_link_segments {α β : Type} (r : Route α β) (a : α) :
    ((r.path.print a).map percentEncode).mapM (percentDecode ·) = some (r.path.print a) := by
  induction r.path.print a with
  | nil => rfl
  | cons s rest ih => simp [List.mapM_cons, percentDecode_percentEncode, ih]

end Route

end Lanes.Http
