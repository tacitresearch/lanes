/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Static

/-!
What a cache may keep of a route's answer (RFC 9111), as data: a `Freshness`, rendered to
`Cache-Control` in one place (`Freshness.render`), and the validator of an answer a cache may keep,
the strong ETag of its body (`Static.etagOf`), with the `304` and no body a matching
`If-None-Match` gets (`Cache.revalidate`). Which freshness an answer is sent with, from what its
endpoint declares, who may read it and what the request carries, is `Cache.effective`
(`Lanes/Web/Http/Router/Cache.lean`).
-/

@[expose] public section

namespace Lanes.Http

/-- What a cache may keep of an answer: an endpoint declares it in `RoutePolicy.cache`. -/
inductive Freshness where
  /-- No cache keeps it (`no-store`). -/
  | noStore
  /-- The browser's own cache keeps it for `maxAge_s` seconds, and no shared cache does
  (`private, max-age`). -/
  | privateFor (maxAge_s : Nat)
  /-- Any cache keeps it, a CDN's too, for `maxAge_s` seconds, or a shared cache for
  `sharedMaxAge_s` when given (`public, max-age, s-maxage`). -/
  | publicFor (maxAge_s : Nat) (sharedMaxAge_s : Option Nat := none)
  deriving DecidableEq, Repr, Inhabited

namespace Freshness

/-- The `Cache-Control` value: the one place a freshness is written as a header. -/
def render : Freshness → String
  | .noStore => "no-store"
  | .privateFor maxAge_s => s!"private, max-age={maxAge_s}"
  | .publicFor maxAge_s none => s!"public, max-age={maxAge_s}"
  | .publicFor maxAge_s (some shared_s) => s!"public, max-age={maxAge_s}, s-maxage={shared_s}"

/-- Whether any cache keeps it: only such an answer is given a validator (`ETag`). -/
def stores : Freshness → Bool
  | .noStore => false
  | .privateFor _ | .publicFor .. => true

/-- Whether a shared cache (a CDN, a proxy) keeps it. -/
def isPublic : Freshness → Bool
  | .publicFor .. => true
  | .noStore | .privateFor _ => false

@[simp] theorem stores_noStore : Freshness.noStore.stores = false := rfl
@[simp] theorem stores_privateFor (a : Nat) : (Freshness.privateFor a).stores = true := rfl
@[simp] theorem stores_publicFor (a : Nat) (s : Option Nat) : (Freshness.publicFor a s).stores = true := rfl
@[simp] theorem isPublic_noStore : Freshness.noStore.isPublic = false := rfl
@[simp] theorem isPublic_privateFor (a : Nat) : (Freshness.privateFor a).isPublic = false := rfl
@[simp] theorem isPublic_publicFor (a : Nat) (s : Option Nat) : (Freshness.publicFor a s).isPublic = true := rfl

/-- A freshness a shared cache keeps is one a cache keeps. -/
theorem stores_of_isPublic {f : Freshness} (h : f.isPublic = true) : f.stores = true := by
  cases f <;> simp_all

end Freshness

namespace Cache

/-- Whether `req` carries a credential (`Cookie` or `Authorization`): a cache shares no answer to it. -/
def credentialed (req : Request) : Bool :=
  (req.header? "cookie").isSome || (req.header? "authorization").isSome

/-- Whether `r` sets a cookie: no cache keeps it. -/
def setsCookie (r : Response) : Bool :=
  (r.header? "set-cookie").isSome

/-- Whether a header is one `stamp` writes in place of the handler's: `Cache-Control` or `ETag`. -/
def stamped (header : String × String) : Bool :=
  header.1.toLower == "cache-control" || header.1.toLower == "etag"

/-- What a kept answer varies by: a cache gives it only to a request carrying the cookie and the
authorization the one it answered carried, so a reader whose cookie changes a page (a theme, a
language) is never given another's from a CDN, and a browser does not show the last account's
private page after a log-out or a switch of account. -/
def credentialVary : String × String := ("vary", "Cookie, Authorization")

/-- `r` with `Cache-Control` saying `f`, in place of any the handler wrote, and no `ETag` but the one
`revalidate` gives; an `f` a cache keeps adds `credentialVary`. -/
def stamp (f : Freshness) (r : Response) : Response :=
  { r with headers := r.headers.filter (!stamped ·) ++ [("cache-control", f.render)] ++
      (if f.stores then [credentialVary] else []) }

/-- The `If-None-Match` of `req`, its lines joined into one list (RFC 9110 §5.3), if it has one. -/
def ifNoneMatch? (req : Request) : Option String :=
  match req.headerValues "if-none-match" with
  | [] => none
  | values => some (", ".intercalate values)

/-- The answer to `req` of an answer `r` a cache may keep: with the strong ETag of its body
(`Static.etagOf`), and `304` with no body when `If-None-Match` names it (`Static.matchesEtag`), its
headers kept, so a cache refreshes what it holds. -/
def revalidate (req : Request) (r : Response) : Response :=
  let tag := Static.etagOf r.body
  let tagged := r.withHeader "etag" tag
  match ifNoneMatch? req with
  | some given => if Static.matchesEtag given tag then { tagged with status := 304, body := .empty } else tagged
  | none => tagged

@[simp] theorem stamp_status (f : Freshness) (r : Response) : (stamp f r).status = r.status := rfl
@[simp] theorem stamp_body (f : Freshness) (r : Response) : (stamp f r).body = r.body := rfl

private theorem toLower_list (s : String) : s.toLower = String.ofList (s.toList.map Char.toLower) := by
  apply String.toList_inj.mp
  simp [String.toLower, String.toList_map]

private theorem lower_cc : "cache-control".toLower = "cache-control" := by rw [toLower_list]; decide
private theorem lower_etag : "etag".toLower = "etag" := by rw [toLower_list]; decide
private theorem lower_vary : "vary".toLower = "vary" := by rw [toLower_list]; decide
private theorem lower_cookie : "set-cookie".toLower = "set-cookie" := by rw [toLower_list]; decide

private theorem headerValues_append (xs ys : List (String × String)) (name : String) :
    headerValues (xs ++ ys) name = headerValues xs name ++ headerValues ys name := by
  simp [headerValues, List.filter_append]

/-- `stamp f` leaves one `Cache-Control`, `f.render`, whatever the handler wrote. -/
@[simp] theorem stamp_cacheControl (f : Freshness) (r : Response) :
    headerValues (stamp f r).headers "cache-control" = [f.render] := by
  cases hp : f.stores <;>
    simp +contextual [stamp, hp, credentialVary, headerValues, stamped, lower_cc, lower_vary]

/-- `stamp f` leaves no `ETag`, whatever the handler wrote. -/
@[simp] theorem stamp_etag (f : Freshness) (r : Response) :
    headerValues (stamp f r).headers "etag" = [] := by
  cases hp : f.stores <;>
    simp +contextual [stamp, hp, credentialVary, headerValues, stamped, lower_cc, lower_vary,
      lower_etag]

private theorem setsCookie_iff (r : Response) :
    setsCookie r = !(headerValues r.headers "set-cookie").isEmpty := by
  simp only [setsCookie, Response.header?, headerValue?, headerValues, Option.isSome_map,
    List.isEmpty_map]
  rw [Bool.eq_iff_iff]
  simp [List.find?_isSome, List.filter_eq_nil_iff]

/-- `stamp f` sets no cookie the handler's answer did not. -/
@[simp] theorem stamp_setsCookie (f : Freshness) (r : Response) :
    setsCookie (stamp f r) = setsCookie r := by
  have hkept : headerValues (r.headers.filter (!stamped ·)) "set-cookie" =
      headerValues r.headers "set-cookie" := by
    simp only [headerValues, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro h _
    by_cases hk : h.1.toLower = "set-cookie"
    · simp [hk, stamped, lower_cookie]
    · simp [hk, lower_cookie]
  have hc : headerValues [("cache-control", f.render)] "set-cookie" = [] := by
    simp [headerValues, lower_cc, lower_cookie]
  have hv : headerValues [("cache-control", f.render), credentialVary] "set-cookie" = [] := by
    simp [headerValues, credentialVary, lower_cc, lower_vary, lower_cookie]
  rw [setsCookie_iff, setsCookie_iff]
  cases hp : f.stores <;> simp [stamp, hp, headerValues_append, hkept, hc, hv]

/-- A `stamp` a cache keeps varies by `Cookie` and `Authorization` (`credentialVary`). -/
theorem stamp_vary (f : Freshness) (r : Response) (h : f.stores = true) :
    credentialVary ∈ (stamp f r).headers := by
  simp [stamp, h]

/-- **A matching `If-None-Match` is answered `304`, with the same ETag and no body.** -/
theorem revalidate_match (req : Request) (r : Response) {given : String}
    (hinm : ifNoneMatch? req = some given)
    (hmatch : Static.matchesEtag given (Static.etagOf r.body) = true) :
    (revalidate req r).status = 304 ∧ (revalidate req r).body = .empty ∧
      (revalidate req r).headers = r.headers ++ [("etag", Static.etagOf r.body)] := by
  simp [revalidate, hinm, hmatch, Response.withHeader]

/-- **A request whose `If-None-Match` names another ETag, or that has none, gets the full answer**,
with its ETag. -/
theorem revalidate_full (req : Request) (r : Response)
    (hno : ∀ given, ifNoneMatch? req = some given →
      Static.matchesEtag given (Static.etagOf r.body) = false) :
    revalidate req r = r.withHeader "etag" (Static.etagOf r.body) := by
  cases hinm : ifNoneMatch? req with
  | none => simp [revalidate, hinm]
  | some given => simp [revalidate, hinm, hno given hinm]

/-- `revalidate` adds the ETag only: no `Cache-Control` and no cookie. -/
@[simp] theorem revalidate_cacheControl (req : Request) (r : Response) :
    headerValues (revalidate req r).headers "cache-control" = headerValues r.headers "cache-control" := by
  have he : headerValues [("etag", Static.etagOf r.body)] "cache-control" = [] := by
    simp [headerValues, lower_cc, lower_etag]
  unfold revalidate
  dsimp only
  split
  · split <;> simp [Response.withHeader, headerValues_append, he]
  · simp [Response.withHeader, headerValues_append, he]

@[simp] theorem revalidate_setsCookie (req : Request) (r : Response) :
    setsCookie (revalidate req r) = setsCookie r := by
  have h : setsCookie (r.withHeader "etag" (Static.etagOf r.body)) = setsCookie r := by
    have he : headerValues [("etag", Static.etagOf r.body)] "set-cookie" = [] := by
      simp [headerValues, lower_etag, lower_cookie]
    rw [setsCookie_iff, setsCookie_iff]
    simp [Response.withHeader, headerValues_append, he]
  unfold revalidate
  dsimp only
  split
  · split
    · rw [setsCookie_iff, setsCookie_iff] at h ⊢; simpa using h
    · exact h
  · exact h

end Cache

end Lanes.Http
