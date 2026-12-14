/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Route
public import Lanes.Web.Http.Static
public import Lanes.Web.Html.Htmx

/-! Requests made from a router's typed routes and small domains of their values, for model checks and front-end tests in place of requests written by hand. -/

@[expose] public section

namespace Lanes.Http.Route

/-- The request of the route with path values `a` and query values `b`. -/
def request {α β : Type} (r : Route α β) (a : α) (b : β) (headers : List (String × String) := [])
    (body : ByteArray := .empty) : Request :=
  { method := r.method, path := r.path.print a, query := r.query.print b, headers, body }

/-- The route matches its request, with the values the request was made of. -/
theorem match?_request {α β : Type} (r : Route α β) (a : α) (b : β)
    (headers : List (String × String)) (body : ByteArray) :
    r.match? (r.request a b headers body) = some (a, r.query.parse (r.query.print b)) :=
  r.match?_link a _ rfl rfl

/-- Every request of the route over the domains given: each path value, query value, header list
and body, in that order. -/
def requests {α β : Type} (r : Route α β) (as : List α) (bs : List β)
    (headers : List (List (String × String)) := [[]]) (bodies : List ByteArray := [.empty]) :
    List Request :=
  as.flatMap fun a => bs.flatMap fun b => headers.flatMap fun h =>
    bodies.map fun body => r.request a b h body

/-- The form post of the route with path values `a` and query values `b`: `fields` encoded as
`application/x-www-form-urlencoded`, with `headers`, and that content type unless `headers`
give one. -/
def formRequest {α β : Type} (r : Route α β) (a : α) (b : β) (fields : List (String × String))
    (headers : List (String × String) := []) : Request :=
  let typed := (headerValue? headers "content-type").isSome
  r.request a b ((if typed then [] else [("content-type", "application/x-www-form-urlencoded")]) ++ headers)
    (encodeForm fields).toUTF8

theorem mem_requests {α β : Type} {r : Route α β} {as : List α} {bs : List β}
    {headers : List (List (String × String))} {bodies : List ByteArray} {req : Request} :
    req ∈ r.requests as bs headers bodies ↔
      ∃ a ∈ as, ∃ b ∈ bs, ∃ h ∈ headers, ∃ body ∈ bodies, r.request a b h body = req := by
  simp [requests]

end Lanes.Http.Route

namespace Lanes.Http.Request

/-- The request as htmx sends it, with `HX-Request: true`, so the router answers a fragment. -/
def fromHtmx (r : Request) : Request := { r with headers := ("hx-request", "true") :: r.headers }

theorem isHtmx_fromHtmx (r : Request) : r.fromHtmx.isHtmx = true := by
  simp [fromHtmx, isHtmx, header?, headerValue?]

end Lanes.Http.Request

namespace Lanes.Http.Static.Asset

/-- The `GET` of the asset at its own path, with `headers`: the path it is served at in a
sub-router with no prefix. -/
def request (asset : Asset) (headers : List (String × String) := []) : Request :=
  { method := .get, path := asset.path, headers }

end Lanes.Http.Static.Asset

namespace Lanes.Http.Ops

/-- The `GET` of the ops endpoint at `path`, as `OpsConfig` names it (`"/readyz"`): a request
the server answers before any route (`Ops.route?`). Its segments are the path's between slashes,
none empty. -/
def get (path : String) : Request :=
  { method := .get, path := (path.splitOn "/").filter (!·.isEmpty) }

end Lanes.Http.Ops
