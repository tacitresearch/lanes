/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Route
public import Lanes.Web.Http.ReadRequestSound

/-!
A link reaches the handler of its route. The server reads a link's target back to the segments
the route printed (`Route.link_target`), so a request for it with the route's method is matched by
the route with the value the link was printed from (`Route.match?_target`), and `dispatch` hands it
to that route's handler unless a handler before it answers (`dispatch_link`).
-/

@[expose] public section

namespace Lanes.Http

variable {α β : Type}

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

namespace Route

/-- The server reads a route's link as the path the route printed, with no query. -/
theorem link_target (r : Route α) (a : α) :
    Request.target? (r.link a).toList = .ok (r.path.print a, []) := by
  have hpath : r.path.print a ≠ [""] := fun h =>
    (r.path.clean a "" (by simp [h])).1 rfl
  have := Request.target?_target { method := r.method, path := r.path.print a } hpath
  simpa [Request.target, link] using this

/-- A request for a route's link, with the route's method, is matched by the route, with the
value the link was printed from. -/
theorem match?_target (r : Route α) (a : α) {request : Request} (hmethod : request.method = r.method)
    (htarget : Request.target? (r.link a).toList = .ok (request.path, request.query)) :
    r.match? request = some a := by
  rw [link_target] at htarget
  have hpath : request.path = r.path.print a := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at htarget
    exact htarget.1.symm
  exact match?_link r a request hmethod hpath

end Route

/-- `dispatch` answers with the first handler that answers. -/
theorem dispatch_eq_some {handlers : List (Request → Option β)} {request : Request} {b : β} :
    dispatch handlers request = some b
      ↔ ∃ pre handler post, handlers = pre ++ handler :: post ∧ handler request = some b
        ∧ ∀ g ∈ pre, g request = none :=
  List.findSome?_eq_some_iff

theorem dispatch_eq_none {handlers : List (Request → Option β)} {request : Request} :
    dispatch handlers request = none ↔ ∀ g ∈ handlers, g request = none :=
  List.findSome?_eq_none_iff

/-- A request made from a route's link reaches that route's handler, with the value the link was
printed from, unless a handler before it answers. -/
theorem dispatch_link (r : Route α) (f : α → Request → β) (a : α)
    {pre post : List (Request → Option β)} {request : Request} (hmethod : request.method = r.method)
    (htarget : Request.target? (r.link a).toList = .ok (request.path, request.query))
    (hpre : ∀ g ∈ pre, g request = none) :
    dispatch (pre ++ r.handle f :: post) request = some (f a request) :=
  dispatch_eq_some.mpr ⟨pre, r.handle f, post, rfl,
    by simp [Route.handle, r.match?_target a hmethod htarget], hpre⟩

/-! ## Non-shadowing -/

namespace Route

/-- Two routes never match the same request: neither can shadow the other in `dispatch`. -/
def Disjoint {α γ : Type} (r₁ : Route α) (r₂ : Route γ) : Prop :=
  ∀ request, r₁.match? request = none ∨ r₂.match? request = none

theorem Disjoint.symm {α γ : Type} {r₁ : Route α} {r₂ : Route γ} (h : r₁.Disjoint r₂) :
    r₂.Disjoint r₁ :=
  fun request => (h request).symm

/-- Routes with different HTTP methods never match the same request. -/
theorem disjoint_of_method {α γ : Type} {r₁ : Route α} {r₂ : Route γ}
    (h : r₁.method ≠ r₂.method) : r₁.Disjoint r₂ := by
  intro request
  by_cases hm : request.method = r₁.method
  · right; simp [Route.match?, hm, h]
  · left; simp [Route.match?, hm]

/-- Routes whose path parsers never both accept the entire path of the same request are disjoint. -/
theorem disjoint_of_parse {α γ : Type} {r₁ : Route α} {r₂ : Route γ}
    (h : ∀ segs, (∀ a, r₁.path.parse segs ≠ some (a, [])) ∨ (∀ c, r₂.path.parse segs ≠ some (c, []))) :
    r₁.Disjoint r₂ := by
  intro request
  rcases h request.path with h1 | h2
  · left
    simp only [Route.match?]
    split
    · cases hp : r₁.path.parse request.path with
      | none => rfl
      | some p =>
        cases p with
        | mk a rest =>
          cases rest with
          | nil => exact absurd hp (h1 a)
          | cons _ _ => rfl
    · rfl
  · right
    simp only [Route.match?]
    split
    · cases hp : r₂.path.parse request.path with
      | none => rfl
      | some p =>
        cases p with
        | mk c rest =>
          cases rest with
          | nil => exact absurd hp (h2 c)
          | cons _ _ => rfl
    · rfl

/-- Two routes starting with distinct fixed prefix segments never match the same request. -/
theorem disjoint_of_pre {α γ : Type} {m₁ m₂ : Method} {s₁ s₂ : String}
    {h₁ : Segment.Clean s₁} {h₂ : Segment.Clean s₂} {p₁ : Path α} {p₂ : Path γ}
    (hne : s₁ ≠ s₂) :
    Disjoint (Route.mk m₁ (Path.pre s₁ p₁ h₁)) (Route.mk m₂ (Path.pre s₂ p₂ h₂)) := by
  apply disjoint_of_parse
  intro segs
  cases segs with
  | nil => left; intro a; simp [Path.pre]
  | cons s rest =>
    by_cases hs : s = s₁
    · right; intro c; simp [Path.pre, hs, hne]
    · left; intro a; simp [Path.pre, hs]

/-- A fixed segment route and a prefixed route with distinct first segments are disjoint. -/
theorem disjoint_seg_pre {γ : Type} {m₁ m₂ : Method} {s₁ s₂ : String}
    {h₁ : Segment.Clean s₁} {h₂ : Segment.Clean s₂} {p₂ : Path γ}
    (hne : s₁ ≠ s₂) :
    Disjoint (Route.mk m₁ (Path.seg s₁ h₁)) (Route.mk m₂ (Path.pre s₂ p₂ h₂)) := by
  apply disjoint_of_parse
  intro segs
  cases segs with
  | nil => left; intro a; simp [Path.seg]
  | cons s rest =>
    by_cases hs : s = s₁
    · right; intro c; simp [Path.pre, hs, hne]
    · left; intro a; simp [Path.seg, hs]

/-- Two fixed single-segment routes with distinct names are disjoint. -/
theorem disjoint_seg {m₁ m₂ : Method} {s₁ s₂ : String}
    {h₁ : Segment.Clean s₁} {h₂ : Segment.Clean s₂}
    (hne : s₁ ≠ s₂) :
    Disjoint (Route.mk m₁ (Path.seg s₁ h₁)) (Route.mk m₂ (Path.seg s₂ h₂)) := by
  apply disjoint_of_parse
  intro segs
  cases segs with
  | nil => left; intro a; simp [Path.seg]
  | cons s rest =>
    by_cases hs : s = s₁
    · right; intro c; simp [Path.seg, hs, hne]
    · left; intro a; simp [Path.seg, hs]

/-- If `r₁` and `r₂` are disjoint and `r₂` matches `request`, then `r₁.handle f` returns `none`. -/
theorem handle_none_of_disjoint {α γ β : Type} {r₁ : Route α} {r₂ : Route γ} {f : α → Request → β}
    {request : Request} {c : γ} (hd : r₁.Disjoint r₂) (hm : r₂.match? request = some c) :
    r₁.handle f request = none := by
  rcases hd request with h1 | h2
  · simp [Route.handle, h1]
  · rw [hm] at h2; cases h2

end Route

namespace RoutePath

/-- The server reads a `RoutePath`'s link (exact, catch-all, or prefixed) as the path it printed,
with no query. -/
theorem link_target (rp : RoutePath α) (a : α) :
    Request.target? (rp.link a).toList = .ok (rp.print a, []) := by
  have hpath : rp.print a ≠ [""] := fun h =>
    (rp.clean a "" (by simp [h])).1 rfl
  have := Request.target?_target { method := .get, path := rp.print a } hpath
  simpa [Request.target, link] using this

end RoutePath

namespace TypedRoute

/-- The server reads a `TypedRoute`'s link (exact, catch-all, or mounted `.under`) as the path
it printed, with no query. -/
theorem link_target {α β : Type} (r : TypedRoute α β) (a : α) :
    Request.target? (r.link a).toList = .ok (r.path.print a, []) :=
  r.path.link_target a

/-- A request for a `TypedRoute`'s link, with the route's method, matches back to `a`. -/
theorem match?_target {α β : Type} (r : TypedRoute α β) (a : α) {request : Request}
    (hmethod : request.method = r.method)
    (htarget : Request.target? (r.link a).toList = .ok (request.path, request.query)) :
    r.match? request = some (a, r.query.parse request.query) := by
  rw [link_target] at htarget
  have hpath : request.path = r.path.print a := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at htarget
    exact htarget.1.symm
  exact match?_link r a request hmethod hpath

end TypedRoute

end Lanes.Http
