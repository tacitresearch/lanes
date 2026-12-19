/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy

/-!
What a route that declares a `Freshness` (`RoutePolicy.cache`) answers, decided in pure code that
`Http.Loopback` and the server both run: `SubRouter.mountEndpoint` gives every answer and stream
head of the endpoint to `Cache.respond`, after the sub-router's middleware and `Cors`.
- `Cache.effective`: the freshness an answer is sent with. Only a `200` that sets no cookie is
  kept; a public one is sent as private from an endpoint that is not anonymous, or to a request with
  a cookie or authorization.
- `Cache.answer`: `Cache-Control` from it, and for an answer a cache keeps, with a body, on `GET` or
  `HEAD`, the strong ETag of its body and `304` with no body on a matching `If-None-Match`
  (`Cache.revalidate`). A stream's head has no body yet, so it gets `Cache-Control` and no ETag.

Theorems: `Cache.effective_isPublic` (what a public answer must be), `Cache.answer_safe` and
`Cache.mapResponse_safe` (every answer's `Cache-Control` is one freshness, public only from an
anonymous endpoint, to a request with no credential, setting no cookie), `Cache.answer_notModified`
and `Cache.answer_full` (the `304` and the full answer), `Cache.answer_private` (the downgrade) and
`Cache.answer_noStore` (an answer that sets a cookie).
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v

namespace Cache

/-- The freshness an answer `r` of an endpoint whose callers are `auth`, declaring `declared`, is
sent to `req` with: `no-store` unless `r` is a `200` that sets no cookie; a public freshness as
private (with its `max-age`) unless the endpoint is anonymous and `req` carries no cookie and no
authorization. -/
def effective (auth : AuthMode) (declared : Freshness) (req : Request) (r : Response) : Freshness :=
  if r.status != 200 || setsCookie r then .noStore
  else
    match declared with
    | .noStore => .noStore
    | .privateFor maxAge_s => .privateFor maxAge_s
    | .publicFor maxAge_s shared_s =>
      if auth == .anon && !credentialed req then .publicFor maxAge_s shared_s
      else .privateFor maxAge_s

/-- Whether `answer` gives `r` an ETag: a cache keeps it as `f`, `req` reads (`GET` or `HEAD`), and
`r` has a body, which a stream's head has not. -/
def validated (f : Freshness) (req : Request) (r : Response) : Bool :=
  f.stores && (req.method == .get || req.method == .head) && !r.body.isEmpty

/-- The answer to `req` of an endpoint whose callers are `auth`, declaring `declared`, for its
handler's `r`: `Cache-Control` saying `effective` (`stamp`), and when `validated`, its ETag and
`304` on a matching `If-None-Match` (`revalidate`). -/
def answer (auth : AuthMode) (declared : Freshness) (req : Request) (r : Response) : Response :=
  let f := effective auth declared req r
  if validated f req r then revalidate req (stamp f r) else stamp f r

/-- `answer` for an endpoint that may declare nothing: then the handler's `r` as it is. -/
def respond (auth : AuthMode) (declared : Option Freshness) (req : Request) (r : Response) : Response :=
  match declared with
  | none => r
  | some f => answer auth f req r

/-! ### Simp lemmas -/

@[simp] theorem respond_none (auth : AuthMode) (req : Request) (r : Response) :
    respond auth none req r = r := rfl

@[simp] theorem respond_some (auth : AuthMode) (f : Freshness) (req : Request) (r : Response) :
    respond auth (some f) req r = answer auth f req r := rfl

/-- `answer` changes the status only to `304`. -/
theorem answer_status (auth : AuthMode) (declared : Freshness) (req : Request) (r : Response) :
    (answer auth declared req r).status = r.status ∨ (answer auth declared req r).status = 304 := by
  unfold answer revalidate
  dsimp only
  split
  · split
    · split <;> simp [Response.withHeader]
    · simp [Response.withHeader]
  · simp

/-- `answer` keeps the body, or empties it for a `304`. -/
theorem answer_body (auth : AuthMode) (declared : Freshness) (req : Request) (r : Response) :
    (answer auth declared req r).body = r.body ∨ (answer auth declared req r).body = .empty := by
  unfold answer revalidate
  dsimp only
  split
  · split
    · split <;> simp [Response.withHeader]
    · simp [Response.withHeader]
  · simp

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

/-! ### What a cache is told -/

/-- **What a public answer must be**: from an anonymous endpoint, to a request with no cookie and
no authorization, a `200`, setting no cookie, and declared public. -/
theorem effective_isPublic {auth : AuthMode} {declared : Freshness} {req : Request} {r : Response}
    (h : (effective auth declared req r).isPublic = true) :
    auth = .anon ∧ credentialed req = false ∧ setsCookie r = false ∧ r.status = 200 ∧
      declared.isPublic = true := by
  unfold effective at h
  by_cases hs : r.status = 200 <;> cases hc : setsCookie r <;> simp_all
  cases declared <;> simp_all
  split at h <;> simp_all

/-- An answer that sets a cookie, or is not a `200`, is not stored. -/
theorem effective_noStore {auth : AuthMode} {declared : Freshness} {req : Request} {r : Response}
    (h : r.status ≠ 200 ∨ setsCookie r = true) : effective auth declared req r = .noStore := by
  rcases h with h | h <;> simp [effective, h]

/-- What a cache is told of an answer `r` to `req` from an endpoint whose callers are `auth`: one
`Cache-Control`, the rendering of a freshness that is public only if the endpoint is anonymous,
`req` carries no cookie and no authorization, and `r` sets no cookie. -/
def Safe (auth : AuthMode) (req : Request) (r : Response) : Prop :=
  ∃ f : Freshness, headerValues r.headers "cache-control" = [f.render] ∧
    (f.isPublic = true → auth = .anon ∧ credentialed req = false ∧ setsCookie r = false)

/-- `Safe` of each result: of an answer, and of a stream's head. -/
def SafeResult (auth : AuthMode) (req : Request) : RouteResult S E Cmd C A L → Prop
  | .response r => Safe auth req r
  | .stream status headers _ | .streamPull status headers _ => Safe auth req { status, headers }
  | .ws _ => True

/-- Every result `p` can end with satisfies `P`, whatever each of its steps is answered. -/
def Ends (P : RouteResult S E Cmd C A L → Prop) :
    RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop
  | .done res => P res
  | .query _ k => ∀ o, Ends P (k o)
  | .watch _ k => ∀ o, Ends P (k o)
  | .txn _ k => ∀ o, Ends P (k o)
  | .call _ _ k => ∀ r, Ends P (k r)
  | .offload _ k => ∀ b, Ends P (k b)

theorem Ends.mapResponse {P : RouteResult S E Cmd C A L → Prop} (f : Response → Response)
    (hf : ∀ res : RouteResult S E Cmd C A L, P (res.mapResponse f)) :
    ∀ (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)), Ends P (p.mapResponse f)
  | .done _ => hf _
  | .query _ k => fun o => Ends.mapResponse f hf (k o)
  | .watch _ k => fun o => Ends.mapResponse f hf (k o)
  | .txn _ k => fun o => Ends.mapResponse f hf (k o)
  | .call _ _ k => fun r => Ends.mapResponse f hf (k r)
  | .offload _ k => fun b => Ends.mapResponse f hf (k b)

/-- `stamp` with `effective` is `Safe`. -/
private theorem stamp_safe (auth : AuthMode) (declared : Freshness) (req : Request) (r : Response) :
    Safe auth req (stamp (effective auth declared req r) r) := by
  refine ⟨effective auth declared req r, stamp_cacheControl .., fun h => ?_⟩
  obtain ⟨ha, hc, hs, -⟩ := effective_isPublic h
  exact ⟨ha, hc, by simpa using hs⟩

/-- **No answer is marked public that comes from an endpoint that is not anonymous, answers a
request with a cookie or authorization, or sets a cookie**: whatever the handler wrote, an answer
of a route declaring a freshness has one `Cache-Control`, rendered from a freshness public only
then. -/
theorem answer_safe (auth : AuthMode) (declared : Freshness) (req : Request) (r : Response) :
    Safe auth req (answer auth declared req r) := by
  obtain ⟨f, hcc, hpub⟩ := stamp_safe auth declared req r
  unfold answer
  dsimp only
  split
  · exact ⟨f, by rw [revalidate_cacheControl]; exact hcc,
      fun h => by rw [revalidate_setsCookie]; exact hpub h⟩
  · exact ⟨f, hcc, hpub⟩

/-- **Every result a route declaring a freshness can end with is `Safe`**: whatever the handler and
its middleware (`g`) answer, an answer or a stream's head, past every answer its steps are given. -/
theorem mapResponse_safe (auth : AuthMode) (declared : Freshness) (req : Request)
    (g : Response → Response) (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    Ends (SafeResult auth req) (p.mapResponse fun r => answer auth declared req (g r)) :=
  Ends.mapResponse _ (fun res => by
    cases res with
    | response r => exact answer_safe auth declared req (g r)
    | stream status headers _ => exact answer_safe auth declared req (g { status, headers })
    | streamPull status headers _ => exact answer_safe auth declared req (g { status, headers })
    | ws _ => trivial) p

/-! ### What each rule does -/

/-- The freshness of a `200` that sets no cookie, to a request with no credential, from an
anonymous endpoint, is the one declared. -/
theorem effective_declared {auth : AuthMode} {declared : Freshness} {req : Request} {r : Response}
    (hs : r.status = 200) (hc : setsCookie r = false) (ha : auth = .anon)
    (hcred : credentialed req = false) : effective auth declared req r = declared := by
  cases declared <;> simp [effective, hs, hc, ha, hcred]

/-- **A matching `If-None-Match` gets `304`, with the same ETag and no body**: on a `GET` or `HEAD`
of a route whose answer, which has a body, a cache keeps. -/
theorem answer_notModified {auth : AuthMode} {declared : Freshness} {req : Request} {r : Response}
    (hkeep : (effective auth declared req r).stores = true)
    (hm : req.method = .get ∨ req.method = .head) (hbody : r.body.isEmpty = false) {given : String}
    (hinm : req.header? "if-none-match" = some given)
    (hmatch : Static.matchesEtag given (Static.etagOf r.body) = true) :
    (answer auth declared req r).status = 304 ∧ (answer auth declared req r).body = .empty ∧
      (answer auth declared req r).header? "etag" = some (Static.etagOf r.body) := by
  have hgo : validated (effective auth declared req r) req r := by
    rcases hm with hm | hm <;> simp [validated, hkeep, hm, hbody]
  obtain ⟨hs, hb, hh⟩ := revalidate_match req (stamp (effective auth declared req r) r) hinm
    (by simpa using hmatch)
  refine ⟨by simp [answer, hgo, hs], by simp [answer, hgo, hb], ?_⟩
  simp only [answer, hgo, ite_true, Response.header?, hh]
  dsimp only [headerValue?]
  rw [List.find?_append]
  have hnone : (stamp (effective auth declared req r) r).headers.find?
      (·.1.toLower == "etag".toLower) = none := by
    have := stamp_etag (effective auth declared req r) r
    simp only [headerValues, List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
    rw [List.find?_eq_none]
    exact this
  simp [hnone]

/-- **A request whose `If-None-Match` names another ETag, or that has none, gets the full answer**:
the handler's status and body, with the ETag. -/
theorem answer_full {auth : AuthMode} {declared : Freshness} {req : Request} {r : Response}
    (hkeep : (effective auth declared req r).stores = true)
    (hm : req.method = .get ∨ req.method = .head) (hbody : r.body.isEmpty = false)
    (hno : ∀ given, req.header? "if-none-match" = some given →
      Static.matchesEtag given (Static.etagOf r.body) = false) :
    (answer auth declared req r).status = r.status ∧ (answer auth declared req r).body = r.body ∧
      (answer auth declared req r).header? "etag" = some (Static.etagOf r.body) := by
  have hgo : validated (effective auth declared req r) req r := by
    rcases hm with hm | hm <;> simp [validated, hkeep, hm, hbody]
  have hfull := revalidate_full req (stamp (effective auth declared req r) r) (by simpa using hno)
  have hnone : (stamp (effective auth declared req r) r).headers.find?
      (·.1.toLower == "etag".toLower) = none := by
    have := stamp_etag (effective auth declared req r) r
    simp only [headerValues, List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
    rw [List.find?_eq_none]
    exact this
  simp only [answer, hgo, ite_true, hfull]
  refine ⟨rfl, rfl, ?_⟩
  simp only [Response.header?, Response.withHeader, headerValue?, List.find?_append, hnone,
    Option.none_or, stamp_body]
  simp

/-- **A public freshness is sent as private** to a request with a cookie or authorization, or from
an endpoint that is not anonymous, keeping its `max-age`. -/
theorem answer_private {auth : AuthMode} {maxAge_s : Nat} {shared_s : Option Nat} {req : Request}
    {r : Response} (hs : r.status = 200) (hc : setsCookie r = false)
    (hdown : auth ≠ .anon ∨ credentialed req = true) :
    headerValues (answer auth (.publicFor maxAge_s shared_s) req r).headers "cache-control" =
      [(Freshness.privateFor maxAge_s).render] := by
  have he : effective auth (.publicFor maxAge_s shared_s) req r = .privateFor maxAge_s := by
    rcases hdown with h | h <;> simp [effective, hs, hc, h]
  unfold answer
  dsimp only
  split <;> simp [he]

/-- **An answer that sets a cookie is never stored**: whatever is declared, it is sent `no-store`,
with no ETag. -/
theorem answer_noStore {auth : AuthMode} {declared : Freshness} {req : Request} {r : Response}
    (hc : setsCookie r = true) :
    answer auth declared req r = stamp .noStore r := by
  simp [answer, effective_noStore (Or.inr hc), validated]

end Cache

end Lanes.Http
