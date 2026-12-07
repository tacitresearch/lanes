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

/-- A printer and a parser for a run of path segments that carry an `α`. `sound` is what makes
it a route and not two unrelated functions. `clean` is what makes its links safe to follow: no
segment is empty, so a link cannot begin with `//` and name another host. -/
structure Path (α : Type) where
  print : α → List String
  parse : List String → Option (α × List String)
  sound : ∀ a rest, parse (print a ++ rest) = some (a, rest)
  clean : ∀ a, ∀ s ∈ print a, Segment.Clean s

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
  sound _ rest := by simp
  clean _ s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ h

def slug : Path Slug where
  print s := [s.text]
  parse
    | s :: rest => (Slug.ofString? s).map (·, rest)
    | [] => none
  sound s rest := by simp [Slug.ofString?, s.clean]
  clean a s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ a.clean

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
  sound n rest := by simp
  clean n s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ toString_nat_clean n

/-- Canonical decimal spelling of an `Int64` (`0`, `42`, `-7`, `-9223372036854775808`). -/
def printInt64 (n : Int64) : String :=
  if 0 ≤ n.toInt then toString n.toInt.toNat
  else "-" ++ toString (-n.toInt).toNat

/-- Parse a canonical decimal `Int64` segment; rejects non-canonical forms (`007`, `+5`, `-0`)
and overflow/underflow without wraparound. -/
def parseInt64? (s : String) : Option Int64 :=
  match s.toList with
  | '-' :: rest =>
    match (String.ofList rest).toNat? with
    | some k =>
      let candidate := Int64.ofInt (-Int.ofNat k)
      if printInt64 candidate = s then some candidate else none
    | none => none
  | _ =>
    match s.toNat? with
    | some k =>
      let candidate := Int64.ofInt (Int.ofNat k)
      if printInt64 candidate = s then some candidate else none
    | none => none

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
  sound n rest := by simp [parseInt64?_printInt64]
  clean n s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ printInt64_clean n

def root : Path Unit where
  print _ := []
  parse rest := some ((), rest)
  sound _ _ := rfl
  clean _ _ hs := nomatch hs

/-- One path after another. -/
def append {α β : Type} (p : Path α) (q : Path β) : Path (α × β) where
  print x := p.print x.1 ++ q.print x.2
  parse segments := do
    let (a, rest) ← p.parse segments
    let (b, rest) ← q.parse rest
    return ((a, b), rest)
  sound x rest := by simp [List.append_assoc, p.sound, q.sound]
  clean x s hs := (List.mem_append.mp hs).elim (p.clean x.1 s) (q.clean x.2 s)

/-- A fixed prefix: `"accounts" /> nat`. -/
def pre {α : Type} (name : String) (p : Path α) (h : Segment.Clean name := by decide) :
    Path α where
  print a := name :: p.print a
  parse
    | s :: rest => if s = name then p.parse rest else none
    | [] => none
  sound a rest := by simp [p.sound]
  clean a s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact p.clean a s hs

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
  sound a rest := by
    rw [List.append_assoc, p.sound]
    simp
  clean a s hs := by
    rcases List.mem_append.mp hs with hs | hs
    · exact p.clean a s hs
    · simp only [List.mem_singleton] at hs; exact hs ▸ h

@[inherit_doc] infixl:65 " </ " => post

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
  sound : ∀ a, parseExact (print a) = some a
  clean : ∀ a, ∀ s ∈ print a, Segment.Clean s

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
  sound a := by
    have h := p.sound a []
    simp only [List.append_nil] at h
    simp [h]
  clean := p.clean

/-- Terminal catch-all wildcard path (`/files/*path`): parses `p` then captures every remaining
clean segment as `List Slug`. -/
private def catchAll {α : Type} (p : Path α) : RoutePath (α × List Slug) where
  print x := p.print x.1 ++ x.2.map (·.text)
  parseExact segs := do
    let (a, rest) ← p.parse segs
    let slugs ← rest.mapM Slug.ofString?
    return (a, slugs)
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

/-- Prepend a clean fixed segment to a `RoutePath`. -/
private def pre {α : Type} (name : String) (rp : RoutePath α) (h : Segment.Clean name := by decide) :
    RoutePath α where
  print a := name :: rp.print a
  parseExact
    | s :: rest => if s = name then rp.parseExact rest else none
    | [] => none
  sound a := by simp [rp.sound]
  clean a s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact rp.clean a s hs

/-- Prepend a list of clean fixed segments to a `RoutePath`. -/
private def prefixList {α : Type} :
    (segs : List String) → (∀ s ∈ segs, Segment.Clean s) → RoutePath α → RoutePath α
  | [], _, rp => rp
  | s :: rest, hc, rp =>
    pre s (prefixList rest (fun x hx => hc x (List.mem_cons_of_mem s hx)) rp)
      (hc s List.mem_cons_self)

private theorem prefixList_print {α : Type} (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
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
structure QuerySpec (β : Type) where
  parse : List (String × String) → Except String β
  print : β → List (String × String)

abbrev QueryParam := QuerySpec

namespace QuerySpec

def unit : QuerySpec Unit where
  parse _ := .ok ()
  print _ := []

def optString (key : String) : QuerySpec (Option String) where
  parse qs := .ok ((qs.find? (·.1 == key)).map (·.2))
  print
    | none => []
    | some v => [(key, v)]

def reqString (key : String) : QuerySpec String where
  parse qs :=
    match qs.find? (·.1 == key) with
    | some (_, v) => .ok v
    | none => .error s!"missing query parameter `{key}`"
  print v := [(key, v)]

def optNat (key : String) : QuerySpec (Option Nat) where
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

def reqNat (key : String) : QuerySpec Nat where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .error s!"missing query parameter `{key}`"
    | some (_, v) =>
      match v.toNat? with
      | some n => .ok n
      | none => .error s!"invalid nat query parameter `{key}`"
  print n := [(key, toString n)]

def optInt64 (key : String) : QuerySpec (Option Int64) where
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

def reqInt64 (key : String) : QuerySpec Int64 where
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

@[no_expose] def optBool (key : String) : QuerySpec (Option Bool) where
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

@[no_expose] def reqBool (key : String) : QuerySpec Bool where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .error s!"missing query parameter `{key}`"
    | some (_, v) =>
      match parseBool? v with
      | some b => .ok b
      | none => .error s!"invalid bool query parameter `{key}`"
  print b := [(key, if b then "true" else "false")]

/-- Boolean query flag defaulting to `default` when absent. -/
@[no_expose] def flag (key : String) (default : Bool := false) : QuerySpec Bool where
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
def manyString (key : String) : QuerySpec (List String) where
  parse qs := .ok (qs.filterMap fun (k, v) => if k == key then some v else none)
  print vs := vs.map (key, ·)

/-- Multi-valued `Int64` query parameter (`?id=1&id=2`). -/
def manyInt64 (key : String) : QuerySpec (List Int64) where
  parse qs :=
    let vals := qs.filterMap fun (k, v) => if k == key then some v else none
    vals.mapM fun v =>
      match Path.parseInt64? v with
      | some n => .ok n
      | none => .error s!"invalid int64 query parameter `{key}`"
  print ns := ns.map fun n => (key, Path.printInt64 n)

/-- Combine two query specs into a pair. -/
def both {α β : Type} (a : QuerySpec α) (b : QuerySpec β) : QuerySpec (α × β) where
  parse qs := do
    let va ← a.parse qs
    let vb ← b.parse qs
    return (va, vb)
  print x := a.print x.1 ++ b.print x.2

/-- Transform a query spec via a bijection or parser/printer pair. -/
def map {α β : Type} (toB : α → β) (fromB : β → α) (q : QuerySpec α) : QuerySpec β where
  parse qs := (q.parse qs).map toB
  print b := q.print (fromB b)

/-- Percent-encoded query string suffix (empty or starting with `?`). -/
private def encodeQuery (pairs : List (String × String)) : String :=
  if pairs.isEmpty then ""
  else "?" ++ "&".intercalate (pairs.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v)

end QuerySpec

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
trailing slash, preserving query parameters. Returns `none` otherwise. -/
@[no_expose] def redirectTarget? (policy : TrailingSlashPolicy) (req : Request) : Option String :=
  match policy with
  | .redirect =>
    match req.path.reverse with
    | "" :: rest =>
      let clean := rest.reverse
      some ("/" ++ "/".intercalate (clean.map percentEncode) ++ QuerySpec.encodeQuery req.query)
    | _ => none
  | .strict | .strip => none

end TrailingSlashPolicy

/-- A method and a path pattern, which reads a request's path as a value of `α` and writes
the path of a value (`link`). A link dispatches to its value (`Http.dispatch_link`). -/
structure Route (α : Type) where
  method : Method
  path : Path α

namespace Route

variable {α : Type}

def get (path : Path α) : Route α := ⟨.get, path⟩
def head (path : Path α) : Route α := ⟨.head, path⟩
def post (path : Path α) : Route α := ⟨.post, path⟩
def put (path : Path α) : Route α := ⟨.put, path⟩
def patch (path : Path α) : Route α := ⟨.patch, path⟩
def delete (path : Path α) : Route α := ⟨.delete, path⟩
def options (path : Path α) : Route α := ⟨.options, path⟩

/-- Prepend a fixed segment to a route so both matching and `link` carry the prefix. -/
def pre (name : String) (r : Route α) (h : Segment.Clean name := by decide) : Route α :=
  { r with path := Path.pre name r.path h }

/-- Prefix a route under a mounted sub-router's clean path segments so both matching and `link`
preserve the mount prefix. -/
@[no_expose] def under (segs : List String) (r : Route α) (hc : ∀ s ∈ segs, Segment.Clean s := by decide) :
    Route α :=
  { r with path := Path.prefixList segs hc r.path }

/-- Match the route's path against `segs`, ignoring HTTP method (used for `405` discovery). -/
def matchPath? (r : Route α) (segs : List String) : Option α :=
  match r.path.parse segs with
  | some (a, []) => some a
  | _ => none

/-- The value a request carries for this route, if the route matches it entirely. -/
def match? (r : Route α) (request : Request) : Option α :=
  if request.method = r.method then
    match r.path.parse request.path with
    | some (a, []) => some a
    | _ => none
  else none

/-- The path whose request this route reads as `a`, percent-encoded. -/
def link (r : Route α) (a : α) : String :=
  "/" ++ "/".intercalate ((r.path.print a).map percentEncode)

/-- What to do with a request this route matches. -/
def handle {β : Type} (r : Route α) (f : α → Request → β) (request : Request) : Option β :=
  (r.match? request).map (f · request)

/-- A request made from a route's link is matched by that route, with the same value. -/
theorem match?_link (r : Route α) (a : α) (request : Request)
    (hmethod : request.method = r.method) (hpath : request.path = r.path.print a) :
    r.match? request = some a := by
  have := r.path.sound a []
  simp only [List.append_nil] at this
  simp [match?, hmethod, hpath, this]

/-- `Route.under` prepends the mount prefix to `Route.link`. -/
theorem under_link (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s) (r : Route α) (a : α) :
    (r.under segs hc).link a =
      "/" ++ "/".intercalate ((segs ++ r.path.print a).map percentEncode) := by
  simp [under, link, Path.prefixList_print]

/-- The segments of a link decode to the path the route printed, whatever characters it has. -/
theorem decode_link_segments (r : Route α) (a : α) :
    ((r.path.print a).map percentEncode).mapM (percentDecode ·) = some (r.path.print a) := by
  induction r.path.print a with
  | nil => rfl
  | cons s rest ih => simp [List.mapM_cons, percentDecode_percentEncode, ih]

end Route

/-- A typed HTTP route combining method, `RoutePath` (exact or terminal catch-all), and typed
`QuerySpec` parameters. -/
structure TypedRoute (α : Type) (β : Type := Unit) where
  method : Method
  path : RoutePath α
  query : QuerySpec β

namespace TypedRoute

private def ofRoute {α : Type} (r : Route α) : TypedRoute α Unit :=
  ⟨r.method, .exact r.path, .unit⟩

def get {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.get, .exact p, .unit⟩
def head {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.head, .exact p, .unit⟩
def post {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.post, .exact p, .unit⟩
def put {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.put, .exact p, .unit⟩
def patch {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.patch, .exact p, .unit⟩
def delete {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.delete, .exact p, .unit⟩
def options {α : Type} (p : Path α) : TypedRoute α Unit := ⟨.options, .exact p, .unit⟩

/-- Terminal catch-all `GET` route (`/files/*path`). -/
@[no_expose] def catchAllGet {α : Type} (p : Path α) : TypedRoute (α × List Slug) Unit :=
  ⟨.get, .catchAll p, .unit⟩

/-- Attach typed query parameter extraction to a route. -/
def withQuery {α β : Type} (r : TypedRoute α Unit) (q : QuerySpec β) : TypedRoute α β :=
  { method := r.method, path := r.path, query := q }

/-- Prefix a route under a mounted sub-router's clean path segments (preserving `link`). -/
@[no_expose] def under {α β : Type} (segs : List String) (r : TypedRoute α β)
    (hc : ∀ s ∈ segs, Segment.Clean s := by decide) : TypedRoute α β :=
  { r with path := r.path.prefixList segs hc }

def matchPath? {α β : Type} (r : TypedRoute α β) (segs : List String) : Option α :=
  r.path.parseExact segs

def match? {α β : Type} (r : TypedRoute α β) (req : Request) : Option (α × Except String β) :=
  if req.method = r.method then
    (r.path.parseExact req.path).map fun a => (a, r.query.parse req.query)
  else none

def link {α β : Type} (r : TypedRoute α β) (a : α) : String :=
  r.path.link a

@[no_expose] def linkWithQuery {α β : Type} (r : TypedRoute α β) (a : α) (b : β) : String :=
  r.link a ++ QuerySpec.encodeQuery (r.query.print b)

/-- **Any link printed by a `TypedRoute` (exact, `.catchAll`, or mounted `.under`) matches back
to the exact value it was printed from.** -/
theorem match?_link {α β : Type} (r : TypedRoute α β) (a : α) (req : Request)
    (hm : req.method = r.method) (hp : req.path = r.path.print a) :
    r.match? req = some (a, r.query.parse req.query) := by
  simp [match?, hm, hp, RoutePath.match?_link]

/-- `TypedRoute.under` prepends the mount prefix to `TypedRoute.link`. -/
theorem under_link {α β : Type} (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
    (r : TypedRoute α β) (a : α) :
    (r.under segs hc).link a =
      "/" ++ "/".intercalate ((segs ++ r.path.print a).map percentEncode) := by
  simp [under, link, RoutePath.link, RoutePath.prefixList_print]

end TypedRoute

/-- Lift a `Route α` into a `TypedRoute α Unit`. -/
@[no_expose] def Route.toTyped {α : Type} (r : Route α) : TypedRoute α Unit := TypedRoute.ofRoute r

/-- The answer of the first handler that matches, as built with `Route.handle`. -/
def dispatch {β : Type} (handlers : List (Request → Option β)) (request : Request) : Option β :=
  handlers.findSome? (· request)

end Lanes.Http
