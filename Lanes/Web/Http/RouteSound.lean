/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Route
public import Lanes.Web.Http.ReadRequestSound
import all Lanes.Web.Http.Route

/-!
A link reaches the handler of its route. The server reads a link's target back to the segments
the route printed (`Route.link_target`), so a request for it with the route's method is matched by
the route with the value the link was printed from (`Route.match?_target`), structural path
patterns decide route disjointness (`PathPat.disjoint_sound`, `Route.disjoint_of_pattern`), and a
disjoint router dispatches every printed link to its mounted endpoint (`Router.decide_link` in
`Lanes.Web.Http.RouterSound`).
-/

@[expose] public section

namespace Lanes.Http

variable {α β : Type}

namespace SegPat

theorem disjoint_sound {p q : SegPat} (hd : p.disjoint q = true) (s : String) :
    p.accepts s = false ∨ q.accepts s = false := by
  match p, q with
  | .lit a, .lit b =>
    by_cases hsa : (s == a) = true
    · right
      have hab : a ≠ b := by simpa [disjoint, bne_iff_ne] using hd
      have hs : s = a := eq_of_beq hsa
      subst hs
      exact beq_eq_false_iff_ne.mpr hab
    · left; exact Bool.eq_false_iff.mpr hsa
  | .lit a, .nat | .lit a, .int64 =>
    by_cases hsa : (s == a) = true
    · right
      have hs : s = a := eq_of_beq hsa
      subst hs
      simpa [disjoint] using hd
    · left; exact Bool.eq_false_iff.mpr hsa
  | .nat, .lit a | .int64, .lit a =>
    by_cases hsa : (s == a) = true
    · left
      have hs : s = a := eq_of_beq hsa
      subst hs
      simpa [disjoint] using hd
    · right; exact Bool.eq_false_iff.mpr hsa
  | .lit _, .any | .any, _ | .nat, .nat | .nat, .int64 | .nat, .any
  | .int64, .nat | .int64, .int64 | .int64, .any =>
    cases hd

theorem listDisjointExact_sound :
    ∀ {ps qs : List SegPat} (segs : List String),
      listDisjointExact ps qs = true →
      (acceptsPrefix ps segs == some []) = false ∨ (acceptsPrefix qs segs == some []) = false
  | [], [], _, hd => by cases hd
  | [], _ :: _, segs, _ => by
    cases segs with
    | nil => right; rfl
    | cons _ _ => left; rfl
  | _ :: _, [], segs, _ => by
    cases segs with
    | nil => left; rfl
    | cons _ _ => right; rfl
  | p :: ps, q :: qs, segs, hd => by
    cases segs with
    | nil => left; rfl
    | cons s rest =>
      simp only [listDisjointExact, Bool.or_eq_true] at hd
      simp only [acceptsPrefix]
      rcases hd with hpq | htail
      · rcases disjoint_sound hpq s with hp | hq
        · left; simp [hp]
        · right; simp [hq]
      · by_cases hp : p.accepts s = true
        · by_cases hq : q.accepts s = true
          · simp only [hp, hq, ↓reduceIte]
            exact listDisjointExact_sound rest htail
          · right; simp [hq]
        · left; simp [hp]

theorem prefixDisjointExact_sound :
    ∀ {ws es : List SegPat} (segs : List String),
      prefixDisjointExact ws es = true →
      (acceptsPrefix ws segs).isSome = false ∨ (acceptsPrefix es segs == some []) = false
  | [], _, _, hd => by cases hd
  | _ :: _, [], segs, _ => by
    cases segs with
    | nil => left; rfl
    | cons _ _ => right; rfl
  | w :: ws, e :: es, segs, hd => by
    cases segs with
    | nil => left; rfl
    | cons s rest =>
      simp only [prefixDisjointExact, Bool.or_eq_true] at hd
      simp only [acceptsPrefix]
      rcases hd with hwe | htail
      · rcases disjoint_sound hwe s with hw | he
        · left; simp [hw]
        · right; simp [he]
      · by_cases hw : w.accepts s = true
        · by_cases he : e.accepts s = true
          · simp only [hw, he, ↓reduceIte]
            exact prefixDisjointExact_sound rest htail
          · right; simp [he]
        · left; simp [hw]

theorem prefixDisjointPrefix_sound :
    ∀ {as bs : List SegPat} (segs : List String),
      prefixDisjointPrefix as bs = true →
      (acceptsPrefix as segs).isSome = false ∨ (acceptsPrefix bs segs).isSome = false
  | [], _, _, hd => by cases hd
  | _ :: _, [], _, hd => by cases hd
  | a :: as, b :: bs, segs, hd => by
    cases segs with
    | nil => left; rfl
    | cons s rest =>
      simp only [prefixDisjointPrefix, Bool.or_eq_true] at hd
      simp only [acceptsPrefix]
      rcases hd with hab | htail
      · rcases disjoint_sound hab s with ha | hb
        · left; simp [ha]
        · right; simp [hb]
      · by_cases ha : a.accepts s = true
        · by_cases hb : b.accepts s = true
          · simp only [ha, hb, ↓reduceIte]
            exact prefixDisjointPrefix_sound rest htail
          · right; simp [hb]
        · left; simp [ha]

end SegPat

namespace PathPat

/-- **Soundness of `PathPat.disjoint`**: two disjoint path patterns never accept the same path. -/
theorem disjoint_sound {p q : PathPat} (hd : p.disjoint q = true) (segs : List String) :
    p.accepts segs = false ∨ q.accepts segs = false := by
  cases p with
  | exact a =>
    cases q with
    | exact b =>
      exact SegPat.listDisjointExact_sound segs hd
    | prefixWild w =>
      exact (SegPat.prefixDisjointExact_sound segs hd).symm
    | staticPaths qs =>
      simp only [disjoint, List.all_eq_true, Bool.not_eq_true'] at hd
      by_cases hm : segs ∈ qs
      · left; exact hd segs hm
      · right; simp [accepts, List.contains_eq_mem, hm]
  | prefixWild a =>
    cases q with
    | exact b =>
      exact SegPat.prefixDisjointExact_sound segs hd
    | prefixWild b =>
      exact SegPat.prefixDisjointPrefix_sound segs hd
    | staticPaths qs =>
      simp only [disjoint, List.all_eq_true, Bool.not_eq_true'] at hd
      by_cases hm : segs ∈ qs
      · left; exact hd segs hm
      · right; simp [accepts, List.contains_eq_mem, hm]
  | staticPaths ps =>
    simp only [disjoint, List.all_eq_true, Bool.not_eq_true'] at hd
    by_cases hm : segs ∈ ps
    · right; exact hd segs hm
    · left; simp [accepts, List.contains_eq_mem, hm]

end PathPat

theorem Slug.ofString?_text (s : Slug) : Slug.ofString? s.text = some s := by
  simp [Slug.ofString?, s.clean]

/-- A slug is any text that `Segment.Clean` admits, and reads back as that text. -/
theorem Slug.ofString?_eq_some {text : String} {s : Slug} :
    Slug.ofString? text = some s ↔ s.text = text := by
  constructor
  · intro h
    unfold Slug.ofString? at h
    split at h
    · cases h; rfl
    · simp at h
  · rintro rfl
    exact Slug.ofString?_text s

namespace RoutePath

/-- The server reads a `RoutePath`'s link (exact, catch-all, or prefixed) as the path it printed,
with no query. -/
theorem link_target (rp : RoutePath α) (a : α) :
    Request.target? (rp.link a).toList = .ok (rp.print a, []) := by
  have hpath : rp.print a ≠ [""] := fun h =>
    (rp.clean a "" (by simp [h])).1 rfl
  have := Request.target?_target { method := .get, path := rp.print a } hpath
  simpa [Request.target, link] using this

theorem prefixList_pattern (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
    (rp : RoutePath α) :
    (rp.prefixList segs hc).pattern = rp.pattern.prepend segs := by
  induction segs with
  | nil => rfl
  | cons s rest ih => simp [prefixList, pre, PathPat.prepend, ih]

/-- A route path prints two values as two segment lists. -/
theorem print_injective (rp : RoutePath α) {a b : α} (h : rp.print a = rp.print b) : a = b := by
  have ha := rp.sound a
  rw [h, rp.sound b] at ha
  exact (Option.some.inj ha).symm

end RoutePath

namespace Route

/-- The server reads a `Route`'s link (exact, catch-all, or mounted `.under`) as the path
it printed, with no query. -/
theorem link_target {α β : Type} (r : Route α β) (a : α) :
    Request.target? (r.link a).toList = .ok (r.path.print a, []) :=
  r.path.link_target a

/-- A route prints two values as two links. Captures given to a link swapped (`{ user := 42, post := 7 }`
for `{ user := 7, post := 42 }`) are another value, so another link; which capture a field is
for is the route's own `Path.map`, which this does not check. -/
theorem link_injective {α β : Type} (r : Route α β) {a b : α} (h : r.link a = r.link b) :
    a = b := by
  have ha := link_target r a
  rw [h, link_target] at ha
  simp only [Except.ok.injEq, Prod.mk.injEq] at ha
  exact r.path.print_injective ha.1.symm

/-- A request for a `Route`'s link, with the route's method, matches back to `a`. -/
theorem match?_target {α β : Type} (r : Route α β) (a : α) {request : Request}
    (hmethod : request.method = r.method)
    (htarget : Request.target? (r.link a).toList = .ok (request.path, request.query)) :
    r.match? request = some (a, r.query.parse request.query) := by
  rw [link_target] at htarget
  have hpath : request.path = r.path.print a := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at htarget
    exact htarget.1.symm
  exact match?_link r a request hmethod hpath

/-- Two typed routes never match the same request. -/
def Disjoint {α₁ β₁ α₂ β₂ : Type} (r₁ : Route α₁ β₁) (r₂ : Route α₂ β₂) : Prop :=
  ∀ request, r₁.match? request = none ∨ r₂.match? request = none

theorem Disjoint.symm {α₁ β₁ α₂ β₂ : Type} {r₁ : Route α₁ β₁} {r₂ : Route α₂ β₂}
    (h : r₁.Disjoint r₂) : r₂.Disjoint r₁ :=
  fun request => (h request).symm

/-- Typed routes with different HTTP methods never match the same request. -/
theorem disjoint_of_method {α₁ β₁ α₂ β₂ : Type} {r₁ : Route α₁ β₁} {r₂ : Route α₂ β₂}
    (h : r₁.method ≠ r₂.method) : r₁.Disjoint r₂ := by
  intro request
  by_cases hm : request.method = r₁.method
  · right; simp [Route.match?, hm, h]
  · left; simp [Route.match?, hm]

/-- Typed routes starting with distinct fixed prefix segments never match the same request. -/
theorem disjoint_of_pre {α₁ β₁ α₂ β₂ : Type} {m₁ m₂ : Method} {s₁ s₂ : String}
    {h₁ : Segment.Clean s₁} {h₂ : Segment.Clean s₂} {p₁ : Path α₁} {p₂ : Path α₂}
    {q₁ : Query β₁} {q₂ : Query β₂} (hne : s₁ ≠ s₂) :
    Disjoint (Route.mk m₁ (.exact (Path.pre s₁ p₁ h₁)) q₁)
             (Route.mk m₂ (.exact (Path.pre s₂ p₂ h₂)) q₂) := by
  intro request
  cases h : request.path with
  | nil => left; simp [Route.match?, RoutePath.exact, Path.pre, h]
  | cons s rest =>
    by_cases hs : s = s₁
    · right
      have hne' : s ≠ s₂ := hs ▸ hne
      simp [Route.match?, RoutePath.exact, Path.pre, h, hne']
    · left; simp [Route.match?, RoutePath.exact, Path.pre, h, hs]

/-- **Structural route disjointness**: two `Route`s whose HTTP methods differ or whose `PathPat`s
are `disjoint` never match the same request. -/
theorem disjoint_of_pattern {α₁ β₁ α₂ β₂ : Type} (r₁ : Route α₁ β₁) (r₂ : Route α₂ β₂)
    (hd : (r₁.method != r₂.method || r₁.path.pattern.disjoint r₂.path.pattern) = true) :
    r₁.Disjoint r₂ := by
  simp only [Bool.or_eq_true, bne_iff_ne] at hd
  rcases hd with hm | hp
  · exact disjoint_of_method hm
  · intro req
    cases h1 : r₁.match? req with
    | none => left; rfl
    | some _ =>
      cases h2 : r₂.match? req with
      | none => right; rfl
      | some _ =>
        have hf1 := (r₁.fits_match? req (by simp [h1])).2
        have hf2 := (r₂.fits_match? req (by simp [h2])).2
        rcases PathPat.disjoint_sound hp req.path with hno | hno
        · rw [hf1] at hno; cases hno
        · rw [hf2] at hno; cases hno

end Route

namespace TrailingSlashPolicy

private theorem head?_dropWhile_ne_empty :
    ∀ (xs : List String) {first : String} {more : List String},
      xs.dropWhile (· == "") = first :: more → first ≠ ""
  | [], _, _, h => by simp at h
  | x :: xs, first, more, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact head?_dropWhile_ne_empty xs h
    · rename_i hne
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun heq => hne (beq_iff_eq.mpr heq)

private theorem toList_intercalate_cons (sep a : String) (as : List String) :
    (sep.intercalate (a :: as)).toList =
      a.toList ++ (match as with | [] => [] | _ :: _ => sep.toList ++ (sep.intercalate as).toList) := by
  rw [String.toList_intercalate]
  cases as <;> simp [List.intercalate]

/-- Every redirect location produced by `TrailingSlashPolicy.redirectTarget?` is an origin-relative
path starting with `/` and never a protocol-relative authority target (`//…` or `/\…`). -/
theorem redirectTarget?_not_protocolRelative (policy : TrailingSlashPolicy) (req : Request)
    {loc : String} (h : policy.redirectTarget? req = some loc) :
    loc.toList.head? = some '/' ∧ ¬(['/', '/'] <+: loc.toList) ∧
      ¬(['/', '\\'] <+: loc.toList) := by
  unfold redirectTarget? at h
  cases policy with
  | strict | strip => simp at h
  | redirect =>
    dsimp only at h
    split at h
    · rename_i rest _
      simp only [Option.some.injEq] at h
      subst h
      cases hclean : rest.reverse.dropWhile (· == "") with
      | nil =>
        have hempty : "/".intercalate ([] : List String) = "" :=
          String.ext (by rw [String.toList_intercalate]; rfl)
        simp only [List.map_nil, hempty, Query.encodeQuery]
        cases req.query.isEmpty <;>
          simp [String.toList_append, show "/".toList = ['/'] from rfl,
            show "?".toList = ['?'] from rfl]
      | cons first more =>
        have hfirst : first ≠ "" := head?_dropWhile_ne_empty rest.reverse hclean
        have hne_nil : (percentEncode first).toList ≠ [] := percentEncode_toList_ne_nil hfirst
        cases hpe : (percentEncode first).toList with
        | nil => exact absurd hpe hne_nil
        | cons c cs =>
          have hnoslash := percentEncode_no_slash first c (by simp [hpe])
          have hinter : ("/".intercalate ((first :: more).map percentEncode)).toList =
              c :: (cs ++ (match more.map percentEncode with | [] => [] | _ :: _ => '/' :: ("/".intercalate (more.map percentEncode)).toList)) := by
            rw [List.map_cons, toList_intercalate_cons, hpe, List.cons_append]
            rfl
          simp only [String.toList_append, hinter, show "/".toList = ['/'] from rfl,
            List.cons_append, List.nil_append, List.head?_cons, true_and]
          constructor <;> rintro ⟨suf, hsuf⟩ <;> simp only [List.cons_append, List.cons.injEq] at hsuf
          · exact hnoslash.1 hsuf.2.1.symm
          · exact hnoslash.2 hsuf.2.1.symm
    · simp at h

theorem normalize_of_clean (policy : TrailingSlashPolicy) (segs : List String)
    (hc : ∀ s ∈ segs, Segment.Clean s) : policy.normalize segs = segs := by
  cases policy with
  | strict => rfl
  | strip | redirect =>
    unfold normalize
    dsimp only
    cases hr : segs.reverse with
    | nil => rfl
    | cons last rest =>
      by_cases hlast : last = ""
      · subst hlast
        have hmem : "" ∈ segs := List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
        exact absurd rfl (hc "" hmem).1
      · split
        · rename_i heq; cases heq; exact absurd rfl hlast
        · rfl

/-- The strict trailing-slash policy, the default, redirects nothing. -/
@[simp] theorem redirectTarget?_strict (req : Request) :
    TrailingSlashPolicy.strict.redirectTarget? req = none := by
  unfold redirectTarget?
  rfl

theorem redirectTarget?_of_clean (policy : TrailingSlashPolicy) (req : Request)
    (hc : ∀ s ∈ req.path, Segment.Clean s) : policy.redirectTarget? req = none := by
  cases policy with
  | strict | strip => rfl
  | redirect =>
    unfold redirectTarget?
    dsimp only
    cases hr : req.path.reverse with
    | nil => rfl
    | cons last rest =>
      by_cases hlast : last = ""
      · subst hlast
        have hmem : "" ∈ req.path := List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
        exact absurd rfl (hc "" hmem).1
      · split
        · rename_i heq; cases heq; exact absurd rfl hlast
        · rfl

end TrailingSlashPolicy

end Lanes.Http
