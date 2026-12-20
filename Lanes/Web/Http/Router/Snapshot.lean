/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router

/-! Public GET snapshots. A site admits one entry for each opted-in mounted endpoint.
Only the adapter reads time or holds a lock. -/

@[expose] public section

namespace Lanes.Http

/-- One literal, public GET representation whose body and headers do not depend on
request data, of an anonymous endpoint whose policy declares a public freshness
(`RoutePolicy.cache`). Extra response headers are opt-in (for example a snapshot cursor). -/
structure PublicSnapshot where
  endpoint : String
  metadata : List String := []
  /-- Server reuse window from query start, clamped to 1–5000 ms. -/
  windowMs : Nat := 1000

namespace PublicSnapshot

/-- Only a literal path selects exactly one representation. Mounting already prepended its prefix. -/
def fixed : PathPat → Bool
  | .exact parts => parts.all fun part => match part with | .lit _ => true | _ => false
  | _ => false

/-- The same mounted endpoint constraints apply at startup and on each lookup. -/
def eligible {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (ep : MountedEndpoint S E Cmd C A L) : Bool :=
  ep.method == .get && fixed ep.pathPattern && ep.auth == .anon && ep.allowHead &&
    ep.cors.isNone && ep.policy.cache.any (·.isPublic)

/-- Require an explicit opt-in and a uniquely named, fixed, anonymous public GET.
A handler's independence from caller data is still a promise made by the application. -/
def validate {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (specs : List PublicSnapshot) : Except String Unit := do
  let mut seen : List String := []
  for spec in specs do
    if seen.contains spec.endpoint then throw s!"duplicate public snapshot: {spec.endpoint}"
    let [ep] := router.endpoints.filter (·.name == spec.endpoint)
      | throw s!"unknown or ambiguous public snapshot endpoint: {spec.endpoint}"
    unless eligible ep do
      throw s!"public snapshot requires a fixed anonymous public GET without CORS: {spec.endpoint}"
    seen := spec.endpoint :: seen

/-- Select only a request for the mounted public representation. In particular, a conditional
request must run its own revalidation, whether or not another request is in flight. -/
def select? {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (specs : List PublicSnapshot) (kind : String)
    (request : Request) : Option PublicSnapshot :=
  (specs.find? (·.endpoint == kind)).filter fun _ =>
    request.method == .get && request.query.isEmpty && request.body.isEmpty &&
    !request.headers.any (fun (name, _) =>
      ["cookie", "authorization", "cache-control", "if-none-match"].contains name.toLower) &&
    (router.route request).endpoint.any (fun ep => ep.name == kind && eligible ep)

abbrev Key := String × List String

structure Entry where
  generation : Nat
  expires : Nat
  response : Option Response := none

structure Cache where
  next : Nat := 0
  entries : Std.HashMap Key Entry := {}

inductive Lookup where
  | refresh (generation : Nat)
  | wait (generation : Nat)
  | hit (response : Response)

inductive Poll where
  | pending
  | lost
  | ready (response : Response)

/-- A generation is unique even when two refreshes start in the same millisecond.
The only keys admitted by the server are the fixed paths checked at startup. -/
def Cache.acquire (state : Cache) (key : Key) (now windowMs : Nat) : Lookup × Cache := Id.run do
  if let some entry := state.entries[key]? then
    if now < entry.expires then
      return (match entry.response with
        | none => .wait entry.generation
        | some r => .hit r, state)
  let generation := state.next
  let expires := now + min 5000 (max 1 windowMs)
  let entries := state.entries.insert key { generation, expires }
  return (.refresh generation, { next := generation + 1, entries })

/-- A late or duplicate completion cannot replace a newer generation. -/
def Cache.complete (state : Cache) (key : Key) (generation : Nat) (result : Option Response) : Cache :=
  match state.entries[key]? with
  | some entry =>
    if entry.generation == generation && entry.response.isNone then
      let entries := match result with
        | some r => state.entries.insert key { entry with response := some r }
        | none => state.entries.erase key
      { state with entries }
    else state
  | none => state

/-- Each waiter observes only its own generation, strictly before its deadline. -/
def Cache.poll (state : Cache) (key : Key) (generation now : Nat) : Poll :=
  match state.entries[key]? with
  | none => .lost
  | some entry =>
    if entry.generation != generation || now ≥ entry.expires then .lost
    else match entry.response with
      | some r => .ready r
      | none => .pending

/-- Whether the answer of an endpoint that declares a public freshness (checked where the snapshot
is looked up) may be shared: a `200` of at most 1 MiB whose headers are only those `Cache.answer`
writes and the listed metadata, so it sets no cookie. -/
def shareable (spec : PublicSnapshot) (r : Response) : Bool :=
  r.status == 200 && r.body.size ≤ 1048576 &&
    r.headers.all (fun (k, _) => k == "content-type" || k == "cache-control" || k == "etag" ||
      k == "vary" || (k.startsWith "x-" && spec.metadata.contains k))

/-- Keep the leader's response unchanged. A waiter cannot renew its freshness window. -/
def sample? (spec : PublicSnapshot) (r : Response) : Option Response :=
  if spec.shareable r then
    some { r with headers := r.headers.map fun (name, value) =>
      (name, if name == "cache-control" then "no-store" else value) }
  else none

end PublicSnapshot

end Lanes.Http
