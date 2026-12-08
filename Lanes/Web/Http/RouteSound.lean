/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Route
public import Lanes.Web.Http.ReadRequestSound

/-!
A link reaches the handler of its route. The server reads a link's target back to the segments
the route printed (`TypedRoute.link_target`), so a request for it with the route's method is matched by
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

/-- Two typed routes never match the same request. -/
def Disjoint {α₁ β₁ α₂ β₂ : Type} (r₁ : TypedRoute α₁ β₁) (r₂ : TypedRoute α₂ β₂) : Prop :=
  ∀ request, r₁.match? request = none ∨ r₂.match? request = none

theorem Disjoint.symm {α₁ β₁ α₂ β₂ : Type} {r₁ : TypedRoute α₁ β₁} {r₂ : TypedRoute α₂ β₂}
    (h : r₁.Disjoint r₂) : r₂.Disjoint r₁ :=
  fun request => (h request).symm

/-- Typed routes with different HTTP methods never match the same request. -/
theorem disjoint_of_method {α₁ β₁ α₂ β₂ : Type} {r₁ : TypedRoute α₁ β₁} {r₂ : TypedRoute α₂ β₂}
    (h : r₁.method ≠ r₂.method) : r₁.Disjoint r₂ := by
  intro request
  by_cases hm : request.method = r₁.method
  · right; simp [TypedRoute.match?, hm, h]
  · left; simp [TypedRoute.match?, hm]

/-- Typed routes starting with distinct fixed prefix segments never match the same request. -/
theorem disjoint_of_pre {α₁ β₁ α₂ β₂ : Type} {m₁ m₂ : Method} {s₁ s₂ : String}
    {h₁ : Segment.Clean s₁} {h₂ : Segment.Clean s₂} {p₁ : Path α₁} {p₂ : Path α₂}
    {q₁ : QuerySpec β₁} {q₂ : QuerySpec β₂} (hne : s₁ ≠ s₂) :
    Disjoint (TypedRoute.mk m₁ (.exact (Path.pre s₁ p₁ h₁)) q₁)
             (TypedRoute.mk m₂ (.exact (Path.pre s₂ p₂ h₂)) q₂) := by
  intro request
  cases h : request.path with
  | nil => left; simp [TypedRoute.match?, RoutePath.exact, Path.pre, h]
  | cons s rest =>
    by_cases hs : s = s₁
    · right
      have hne' : s ≠ s₂ := hs ▸ hne
      simp [TypedRoute.match?, RoutePath.exact, Path.pre, h, hne']
    · left; simp [TypedRoute.match?, RoutePath.exact, Path.pre, h, hs]

end TypedRoute

end Lanes.Http
