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
        simp only [List.map_nil, hempty, QuerySpec.encodeQuery]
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

end TrailingSlashPolicy

end Lanes.Http
