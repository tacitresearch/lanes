/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy
public import Lanes.Web.Http.Router.Cache
public import Lanes.Web.Http.Router.WebSocket

/-!
Typed `Endpoint` constructors (`read`, `write`, `writeGet`, `static`, `ws`), named `SubRouter`s (`mapCmd`, `mapCall`), and the unified `Router` built from them by `Router.of`, with `route`, `decide`, and decidable `routesDisjoint`.

Use it for a router's endpoints: `Endpoint.read` for a `GET` page, `Endpoint.write` for a form or an
API write, `Endpoint.writeGet` for a sign-in callback, `Endpoint.static` for assets and
`Endpoint.ws` for a WebSocket, grouped in a `SubRouter` that owns their auth scheme, policy and
error formatter, and the whole router as `Router.of [sub.mount, …]` (`Lanes.Web.Http.Router`).
Instead of: dispatching on method and path by hand, or a `GET` that writes.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v v' r

/-! ## Typed endpoints, mounted sub-routers, and unified `Router` -/

/-- What an endpoint is: one kind for each of the constructors `Endpoint.read`, `write`,
`writeGet`, `static` and `ws`, which set it. A theorem about the endpoints those constructors build
is one about every kind (`Endpoint.Kind.AnswersFaults`), whose statement matches on the kind, so a
new kind does not build until it is covered. An endpoint written as a structure literal names a
kind of its own choosing, which nothing ties to its program. -/
inductive Endpoint.Kind where
  /-- `Endpoint.read`: a read-only handler on `GET` or `HEAD`. -/
  | read
  /-- `Endpoint.write`: a handler that may issue commands, on a method that is not `GET` or `HEAD`. -/
  | write
  /-- `Endpoint.writeGet`: a handler that may issue commands, on `GET`. -/
  | writeGet
  /-- `Endpoint.static`: files, with no handler and no store. -/
  | static
  /-- `Endpoint.ws`: a WebSocket upgrade, whose `onConnect` is a read-only handler. -/
  | ws
  deriving DecidableEq, Repr

/-- Whether `HEAD` falls back to an endpoint of the kind's `GET`: a read's and a static file's,
which change nothing. -/
def Endpoint.Kind.allowsHead : Endpoint.Kind → Bool
  | .read | .static => true
  | .write | .writeGet | .ws => false

/-- One typed route inside a `SubRouter S E Cmd U Env C A Cred L`. -/
structure Endpoint (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (U : Type := Unit) (Env : Type := Unit) (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) :
    Type (max 1 v) where
  name : String
  method : Method
  /-- Which constructor made it: whether `HEAD` falls back to it (`Kind.allowsHead`) and whether
  it is a WebSocket upgrade (`.ws`, which `checkWsOrigin` guards) follow. -/
  kind : Endpoint.Kind
  auth : AuthMode := .required
  /-- Optional per-endpoint policy override (`none` inherits `SubRouter.defaultPolicy`, or `{}`). -/
  policy : Option RoutePolicy := none
  /-- Authorization predicate enforced after authentication (and after DB session resolution when set). -/
  authz : U → Bool := fun _ => true
  pathPattern : PathPat
  matchPath : List String → Bool
  match? : Request → Option ((Request → Nat → String → Response) → Ctx Env →
    Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
  fitsPattern : ∀ req, (match? req).isSome = true →
    req.method = method ∧ pathPattern.accepts req.path = true
  /-- A request it matches has a path `matchPath` accepts, so the methods `Router.allowedMethods`
  lists for a path include each method a request on it is matched under. -/
  matchPath_of_match : ∀ req, (match? req).isSome = true → matchPath req.path = true

namespace Endpoint

/-- Read-only route (`GET` or `HEAD`): its handler takes one record (`In`: `r.me`, `r.params`,
`r.captures`, `r.env`, …) and runs in `ReadHandlerM` (`Cmd = Db.NoCmd`, so a database write is
impossible by type). `access` comes before the handler (`.required`, `.optional`, or `.anon`), and
`policy`, when given, after it. A store call's fault ends the handler, and the endpoint answers it
with the enclosing `SubRouter.formatError` (`503`/`504`, `StoreFault.response`); malformed typed
query parameters are answered `400` by the same formatter. -/
def read {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → ReadHandlerM.Of S E C A L R)
    (policy : Option RoutePolicy := none)
    (_hmethod : route.method = .get ∨ route.method = .head := by decide) :
    Endpoint S E Cmd U Env C A L where
  name := name
  method := route.method
  kind := .read
  auth := access.readMode
  policy := policy
  authz := access.authz
  pathPattern := route.path.pattern
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) formatErr ctx auth =>
    match access.resolve auth, eb with
    | .ok cap, .ok b =>
      (HandlerM.answer (Cmd := Cmd) formatErr ctx.request
        (handle { ctx with captures := a, params := b, me := cap })).mapCmd (fun c => nomatch c)
    | .ok _, .error msg => .done (.response (formatErr ctx.request 400 msg))
    | .error (st, msg), _ => .done (.response (formatErr ctx.request st msg))
  fitsPattern req hm := route.fits_match? req (by simpa using hm)
  matchPath_of_match req hm := route.matchPath?_of_match? req (by simpa using hm)

/-- Command-issuing mutating route (`POST`, `PUT`, `PATCH`, `DELETE`; never `GET` or `HEAD`): as
`Endpoint.read`, with a handler in `HandlerM`, which may issue the application's commands. For a
state-changing `GET` callback (such as an OAuth redirect callback), use `Endpoint.writeGet`. -/
def write {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → HandlerM.Of S E Cmd C A L R)
    (policy : Option RoutePolicy := none)
    (_hmethod : route.method ≠ .get ∧ route.method ≠ .head := by decide) :
    Endpoint S E Cmd U Env C A L where
  name := name
  method := route.method
  kind := .write
  auth := access.authMode
  policy := policy
  authz := access.authz
  pathPattern := route.path.pattern
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) formatErr ctx auth =>
    match access.resolve auth, eb with
    | .ok cap, .ok b =>
      HandlerM.answer formatErr ctx.request (handle { ctx with captures := a, params := b, me := cap })
    | .ok _, .error msg => .done (.response (formatErr ctx.request 400 msg))
    | .error (st, msg), _ => .done (.response (formatErr ctx.request st msg))
  fitsPattern req hm := route.fits_match? req (by simpa using hm)
  matchPath_of_match req hm := route.matchPath?_of_match? req (by simpa using hm)

/-- Explicit state-changing `GET` callback route (such as OAuth 2.0 / OIDC redirect callbacks or
signed single-use verification links; never matched by `HEAD` fallback): as `Endpoint.write`, on
`GET`. Because `Method.get.isMutating = false`, the handler verifies its own anti-CSRF state or
signed link token. -/
def writeGet {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → HandlerM.Of S E Cmd C A L R)
    (policy : Option RoutePolicy := none)
    (_hmethod : route.method = .get := by decide) :
    Endpoint S E Cmd U Env C A L where
  name := name
  method := route.method
  kind := .writeGet
  auth := access.authMode
  policy := policy
  authz := access.authz
  pathPattern := route.path.pattern
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) formatErr ctx auth =>
    match access.resolve auth, eb with
    | .ok cap, .ok b =>
      HandlerM.answer formatErr ctx.request (handle { ctx with captures := a, params := b, me := cap })
    | .ok _, .error msg => .done (.response (formatErr ctx.request 400 msg))
    | .error (st, msg), _ => .done (.response (formatErr ctx.request st msg))
  fitsPattern req hm := route.fits_match? req (by simpa using hm)
  matchPath_of_match req hm := route.matchPath?_of_match? req (by simpa using hm)

/-- Static assets route inside `Router` (supporting ETag, `Range`/`206`/`416`,
`Last-Modified`, `Accept-Encoding`, and `405` on non-`GET`/`HEAD` requests to asset paths). -/
def static {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A : Type} {L : Type → Type}
    (name : String) (assets : List Static.Asset) : Endpoint S E Cmd U Env C A L where
  name := name
  method := .get
  kind := .static
  auth := .anon
  policy := some { csrf := false, securityHeaders := false, flash := false }
  pathPattern := .staticPaths (assets.map (·.path))
  matchPath segs := assets.any (·.path == segs)
  match? req := (Static.serve assets req).map fun resp _ _ _ => .done (.response resp)
  fitsPattern req hm := by
    simp only [Option.isSome_map, Static.serve] at hm
    by_cases hget : req.method = .get
    · simp only [hget, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_map, Option.isSome_iff_exists] at hm
      obtain ⟨asset, hfind⟩ := hm
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      have hpath : asset.path = req.path := eq_of_beq hbeq
      refine ⟨hget, ?_⟩
      simp only [PathPat.accepts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
      exact ⟨asset, hmem, hpath⟩
    · have hne : (req.method != .get) = true := bne_iff_ne.mpr hget
      simp [hne] at hm
  matchPath_of_match req hm := by
    simp only [Option.isSome_map, Static.serve] at hm
    by_cases hget : req.method = .get
    · simp only [hget, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_map, Option.isSome_iff_exists] at hm
      obtain ⟨asset, hfind⟩ := hm
      have hbeq := List.find?_some hfind
      exact List.any_eq_true.mpr ⟨asset, List.mem_of_find?_eq_some hfind, hbeq⟩
    · have hne : (req.method != .get) = true := bne_iff_ne.mpr hget
      simp [hne] at hm

/-- Stateless, actor-free WebSocket endpoint (`GET` upgrade, never matched by `HEAD` fallback):
dispatches through the unified `Router.decide` / `Policy.guard` / `Serving.enter` pipeline
(enforcing rate limits, `body_max`, `access`, `AuthResolver.db`, `authz`, fail-closed CSWSH
`checkWsOrigin`, and RFC 6455 `WebSocket.check`). Each of its handlers takes the one record `In`
of the upgrade request: `onConnect` (`ReadHandlerM`, whose store fault is answered by
`SubRouter.formatError` in place of the upgrade) seeds a losable per-connection cursor `σ`,
`onMessage` handles incoming frames (`RouteM.Of`, issuing writes only through `Cmd` in `App.Writes`;
there is no HTTP answer to a fault mid-socket, so it sees the store's outcome itself), and an
optional read-only `watch` query pushes updates. -/
def ws {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β σ C A : Type} {L : Type → Type}
    (name : String) (route : Route α β) (access : Access U)
    (onConnect : In U Env α β access → ReadHandlerM.Of S E C A L (WsConnect σ))
    (onMessage : In U Env α β access → σ → WebSocket.Message → RouteM.Of S E Cmd C A L (WsStep σ))
    (watch : WsWatch S E U Env α β access σ := .none)
    (policy : Option RoutePolicy := none)
    (config : WebSocket.Session.Config := {})
    (_hmethod : route.method = .get := by decide) :
    Endpoint S E Cmd U Env C A L where
  name := name
  method := route.method
  kind := .ws
  auth := access.authMode
  policy := policy
  authz := access.authz
  pathPattern := route.path.pattern
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) formatErr ctx auth =>
    match access.resolve auth, eb with
    | .ok cap, .ok b =>
      match WebSocket.check ctx.request with
      | .error e => .done (.response e.response)
      | .ok _ =>
        let r : In U Env α β access := { ctx with captures := a, params := b, me := cap }
        -- A fault is answered as of the request, as `HandlerM.answerAfter` answers one: after a
        -- step that took effect (an outside call), `504`.
        HandlerM.bindFrom .clean ((HandlerM.run (onConnect r)).mapCmd (fun c => nomatch c)) fun e x =>
          .done <| match x with
          | .ok (.reject resp) => .response resp
          | .ok (.accept init initialSend protocol) =>
            .ws {
              name
              State := σ
              init
              initialSend
              protocol
              config
              onMessage := onMessage r
              watch := match watch with
                | .none => .none
                | .perSocket w => .perSocket (w r)
                | .topic subscribe poll advance cursorOf =>
                  let sub := subscribe r init
                  .topic {
                    topic := sub.topic
                    initCursor := sub.initCursor
                    poll := poll r.env sub.topic
                    advance
                    cursorOf }
                | .changes topicFn onChanges onLost =>
                  let t := topicFn r init
                  .changes {
                    topic := t
                    onChanges := onChanges r.env t
                    onLost := onLost r.env t } }
          | .error fault => .response ((fault.after e).response formatErr ctx.request)
    | .ok _, .error msg => .done (.response (formatErr ctx.request 400 msg))
    | .error (st, msg), _ => .done (.response (formatErr ctx.request st msg))
  fitsPattern req hm := route.fits_match? req (by simpa using hm)
  matchPath_of_match req hm := route.matchPath?_of_match? req (by simpa using hm)

/-- Map every command issued by `ep` through `f`. -/
def mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {U Env C A : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β)
    (ep : Endpoint S E Cmd U Env C A L) : Endpoint S E Cmd' U Env C A L :=
  { ep with
    match? := fun req => (ep.match? req).map fun fn fmt ctx auth =>
      ((fn fmt ctx auth).mapCmd f).map (·.mapCmd f)
    fitsPattern := fun req hm => ep.fitsPattern req (by simpa using hm)
    matchPath_of_match := fun req hm => ep.matchPath_of_match req (by simpa using hm) }

/-- Map every outside call and reply in `ep` through `toCall` and `fromReply`. -/
def mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (ep : Endpoint S E Cmd U Env C A L) : Endpoint S E Cmd U Env C' A' L :=
  { ep with
    match? := fun req => (ep.match? req).map fun fn fmt ctx auth =>
      ((fn fmt ctx auth).mapCall toCall fromReply).map (·.mapCall toCall fromReply)
    fitsPattern := fun req hm => ep.fitsPattern req (by simpa using hm)
    matchPath_of_match := fun req hm => ep.matchPath_of_match req (by simpa using hm) }

@[simp] theorem mapCall_match? {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (ep : Endpoint S E Cmd U Env C A L) (req : Request) :
    (ep.mapCall toCall fromReply).match? req =
      (ep.match? req).map fun fn fmt ctx auth =>
        ((fn fmt ctx auth).mapCall toCall fromReply).map (·.mapCall toCall fromReply) := rfl

/-- `ep` in an application whose memory's operations are `L'`: each memory operation its handler,
or a WebSocket program it upgrades to, takes, mapped by `g`. `ep.mapMem (fun op => nomatch op)`
lifts an endpoint that keeps no memory (`Mem.None`) into any application. -/
def mapMem {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A : Type} {L L' : Type → Type}
    (g : ∀ {β : Type}, L β → L' β) (ep : Endpoint S E Cmd U Env C A L) :
    Endpoint S E Cmd U Env C A L' :=
  { ep with
    match? := fun req => (ep.match? req).map fun fn fmt ctx auth =>
      (RouteM.mapMem g (fn fmt ctx auth)).map (·.mapMem g)
    fitsPattern := fun req hm => ep.fitsPattern req (by simpa using hm)
    matchPath_of_match := fun req hm => ep.matchPath_of_match req (by simpa using hm) }

section MapMem
variable {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A : Type} {L L' : Type → Type}
  (g : ∀ {β : Type}, L β → L' β) (ep : Endpoint S E Cmd U Env C A L)

@[simp] theorem mapMem_match? (req : Request) :
    (ep.mapMem g).match? req =
      (ep.match? req).map fun fn fmt ctx auth => (RouteM.mapMem g (fn fmt ctx auth)).map (·.mapMem g) :=
  rfl
@[simp] theorem mapMem_name : (ep.mapMem g).name = ep.name := rfl
@[simp] theorem mapMem_method : (ep.mapMem g).method = ep.method := rfl
@[simp] theorem mapMem_kind : (ep.mapMem g).kind = ep.kind := rfl
@[simp] theorem mapMem_auth : (ep.mapMem g).auth = ep.auth := rfl
@[simp] theorem mapMem_policy : (ep.mapMem g).policy = ep.policy := rfl
@[simp] theorem mapMem_pathPattern : (ep.mapMem g).pathPattern = ep.pathPattern := rfl

end MapMem

/-- Any property `P` closed under `.done (.response _)` holds of an `Endpoint.read` route when it
holds of the handler's program. -/
theorem read_holds {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → ReadHandlerM.Of S E C A L R)
    (policy : Option RoutePolicy)
    (hmethod : route.method = .get ∨ route.method = .head)
    (P : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop)
    (hd : ∀ resp, P (.done (.response resp)))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (read name route access handle policy hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U))
    (hhandle : ∀ a b cap, access.resolve auth = .ok cap →
      P ((HandlerM.answer (Cmd := Cmd) fmt ctx.request
        (handle { ctx with captures := a, params := b, me := cap })).mapCmd (fun c => nomatch c))) :
    P (fn fmt ctx auth) := by
  simp only [read, Option.map_eq_some_iff] at hm
  obtain ⟨⟨a, eb⟩, _, rfl⟩ := hm
  dsimp only
  cases hres : access.resolve auth with
  | error err => rcases err with ⟨st, msg⟩; exact hd _
  | ok cap =>
    cases eb with
    | error _ => exact hd _
    | ok b => exact hhandle a b cap hres

/-- Any property `P` closed under `.done (.response _)` holds of an `Endpoint.write` route when it
holds of the handler's program. -/
theorem write_holds {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → HandlerM.Of S E Cmd C A L R)
    (policy : Option RoutePolicy)
    (hmethod : route.method ≠ .get ∧ route.method ≠ .head)
    (P : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop)
    (hd : ∀ resp, P (.done (.response resp)))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (write name route access handle policy hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U))
    (hhandle : ∀ a b cap, access.resolve auth = .ok cap →
      P (HandlerM.answer fmt ctx.request (handle { ctx with captures := a, params := b, me := cap }))) :
    P (fn fmt ctx auth) := by
  simp only [write, Option.map_eq_some_iff] at hm
  obtain ⟨⟨a, eb⟩, _, rfl⟩ := hm
  dsimp only
  cases hres : access.resolve auth with
  | error err => rcases err with ⟨st, msg⟩; exact hd _
  | ok cap =>
    cases eb with
    | error _ => exact hd _
    | ok b => exact hhandle a b cap hres

/-- Any property `P` closed under `.done (.response _)` holds of an `Endpoint.writeGet` route when it
holds of the handler's program. -/
theorem writeGet_holds {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → HandlerM.Of S E Cmd C A L R)
    (policy : Option RoutePolicy)
    (hmethod : route.method = .get)
    (P : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop)
    (hd : ∀ resp, P (.done (.response resp)))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (writeGet name route access handle policy hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U))
    (hhandle : ∀ a b cap, access.resolve auth = .ok cap →
      P (HandlerM.answer fmt ctx.request (handle { ctx with captures := a, params := b, me := cap }))) :
    P (fn fmt ctx auth) := by
  simp only [writeGet, Option.map_eq_some_iff] at hm
  obtain ⟨⟨a, eb⟩, _, rfl⟩ := hm
  dsimp only
  cases hres : access.resolve auth with
  | error err => rcases err with ⟨st, msg⟩; exact hd _
  | ok cap =>
    cases eb with
    | error _ => exact hd _
    | ok b => exact hhandle a b cap hres

/-- Any property `P` closed under `.done (.response _)` holds of an `Endpoint.static` route. -/
theorem static_holds {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A : Type} {L : Type → Type}
    (name : String) (assets : List Static.Asset)
    (P : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop)
    (hd : ∀ resp, P (.done (.response resp)))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (static (S := S) (E := E) (Cmd := Cmd) (U := U) (Env := Env) (C := C) (A := A) (L := L)
      name assets).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) :
    P (fn fmt ctx auth) := by
  simp only [static, Option.map_eq_some_iff] at hm
  obtain ⟨_, _, rfl⟩ := hm
  exact hd _

/-- Every `Endpoint.read` route issues zero write commands, vacuously satisfying
`RouteM.CommandsHold Allowed` for every predicate `Allowed`. -/
theorem read_commandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → ReadHandlerM.Of S E C A L R)
    (policy : Option RoutePolicy)
    (hmethod : route.method = .get ∨ route.method = .head)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (read name route access handle policy hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) :
    RouteM.CommandsHold Allowed (fn fmt ctx auth) := by
  simp only [read, Option.map_eq_some_iff] at hm
  obtain ⟨⟨a, eb⟩, _, rfl⟩ := hm
  dsimp only
  cases access.resolve auth with
  | error err =>
    rcases err with ⟨st, msg⟩
    trivial
  | ok cap =>
    cases eb with
    | error _ => trivial
    | ok b => exact RouteM.CommandsHold.ofRead Allowed (fun c => nomatch c) _

/-- An `Endpoint.write` route issues the commands of its handler and no other: when the
handler's program holds `Allowed` for whoever `access` resolves, so does the route's. -/
theorem write_commandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → HandlerM.Of S E Cmd C A L R)
    (policy : Option RoutePolicy)
    (hmethod : route.method ≠ .get ∧ route.method ≠ .head)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (write name route access handle policy hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U))
    (hhandle : ∀ a b cap, access.resolve auth = .ok cap →
      RouteM.CommandsHold Allowed
        (HandlerM.run (handle { ctx with captures := a, params := b, me := cap }))) :
    RouteM.CommandsHold Allowed (fn fmt ctx auth) := by
  simp only [write, Option.map_eq_some_iff] at hm
  obtain ⟨⟨a, eb⟩, _, rfl⟩ := hm
  dsimp only
  cases hres : access.resolve auth with
  | error err =>
    rcases err with ⟨st, msg⟩
    trivial
  | ok cap =>
    cases eb with
    | error _ => trivial
    | ok b => exact HandlerM.commandsHold_answer _ _ (hhandle a b cap hres)

/-- An `Endpoint.writeGet` route issues the commands of its handler and no other: when the
handler's program holds `Allowed` for whoever `access` resolves, so does the route's. -/
theorem writeGet_commandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env α β C A : Type} {L : Type → Type}
    {R : Type r} [RouteEnd S E Cmd C A L R] (name : String) (route : Route α β)
    (access : Access U)
    (handle : In U Env α β access → HandlerM.Of S E Cmd C A L R)
    (policy : Option RoutePolicy)
    (hmethod : route.method = .get)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (writeGet name route access handle policy hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U))
    (hhandle : ∀ a b cap, access.resolve auth = .ok cap →
      RouteM.CommandsHold Allowed
        (HandlerM.run (handle { ctx with captures := a, params := b, me := cap }))) :
    RouteM.CommandsHold Allowed (fn fmt ctx auth) := by
  simp only [writeGet, Option.map_eq_some_iff] at hm
  obtain ⟨⟨a, eb⟩, _, rfl⟩ := hm
  dsimp only
  cases hres : access.resolve auth with
  | error err =>
    rcases err with ⟨st, msg⟩
    trivial
  | ok cap =>
    cases eb with
    | error _ => trivial
    | ok b => exact HandlerM.commandsHold_answer _ _ (hhandle a b cap hres)

/-- Every `Endpoint.static` route issues zero write commands, vacuously satisfying
`RouteM.CommandsHold Allowed`. -/
theorem static_commandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A : Type} {L : Type → Type}
    (name : String) (assets : List Static.Asset)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hm : (static (S := S) (E := E) (Cmd := Cmd) (U := U) (Env := Env) (C := C) (A := A) (L := L) name assets).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) :
    RouteM.CommandsHold Allowed (fn fmt ctx auth) := by
  simp only [static, Option.map_eq_some_iff] at hm
  obtain ⟨_, _, rfl⟩ := hm
  trivial

end Endpoint

/-- A sub-router: a named group of endpoints owning its path prefix, `AuthScheme` (including pure
or DB-backed `AuthResolver`), `defaultPolicy`, `Cors`, `RateLimit`, middleware, error formatter,
typed user `U`, and optional app-level environment `Env` (defaulting to `Unit`, exposed as
`ctx.env`). Its `name` is its identity in a router, whatever its prefix and wherever it is listed:
its rate limit's bucket is kept under it, and `Router.of` takes no two sub-routers of one name. -/
structure SubRouter (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (U : Type := Unit) (Env : Type := Unit) (C : Type := Empty) (A : Type := Empty) (Cred : Type := U)
    (L : Type → Type := Mem.None) : Type (max 1 v) where
  name : String
  prefixSegs : List String := []
  prefixClean : ∀ s ∈ prefixSegs, Segment.Clean s := by decide
  auth : AuthScheme S U E Cred := by exact {}
  defaultPolicy : Option RoutePolicy := none
  cors : Option Cors.Config := none
  rateLimit : Option RateLimitPolicy := none
  middleware : Request → Response → Response := fun _ r => r
  formatError : Request → Nat → String → Response := fun req st msg => Http.formatError req st msg
  env : Env := by exact ()
  endpoints : List (Endpoint S E Cmd U Env C A L)

namespace SubRouter

/-- Prefix a `Route` under `sub`'s mount path so `Route.link` carries the full prefix. -/
def under {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A Cred α β : Type} {L : Type → Type}
    (sub : SubRouter S E Cmd U Env C A Cred L) (r : Route α β) : Route α β :=
  r.under sub.prefixSegs sub.prefixClean

/-- Lift every command in `sub` into a wider command algebra `Cmd'`. -/
def mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {U Env C A Cred : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β)
    (sub : SubRouter S E Cmd U Env C A Cred L) : SubRouter S E Cmd' U Env C A Cred L :=
  { sub with endpoints := sub.endpoints.map (·.mapCmd f) }

/-- Lift every outside call and reply in `sub` into `(C', A')`. -/
def mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A C' A' Cred : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (sub : SubRouter S E Cmd U Env C A Cred L) : SubRouter S E Cmd U Env C' A' Cred L :=
  { sub with endpoints := sub.endpoints.map (·.mapCall toCall fromReply) }

section MapCall
variable {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A C' A' Cred : Type} {L : Type → Type}
  (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) (sub : SubRouter S E Cmd U Env C A Cred L)

@[simp] theorem mapCall_name : (sub.mapCall toCall fromReply).name = sub.name := rfl
@[simp] theorem mapCall_prefixSegs : (sub.mapCall toCall fromReply).prefixSegs = sub.prefixSegs := rfl
@[simp] theorem mapCall_auth : (sub.mapCall toCall fromReply).auth = sub.auth := rfl
@[simp] theorem mapCall_cors : (sub.mapCall toCall fromReply).cors = sub.cors := rfl
@[simp] theorem mapCall_defaultPolicy :
    (sub.mapCall toCall fromReply).defaultPolicy = sub.defaultPolicy := rfl
@[simp] theorem mapCall_endpoints :
    (sub.mapCall toCall fromReply).endpoints = sub.endpoints.map (·.mapCall toCall fromReply) := rfl

end MapCall

/-- `sub` in an application whose memory's operations are `L'`: each of its endpoints mapped by
`g` (`Endpoint.mapMem`). `sub.mapMem (fun op => nomatch op)` lifts a sub-router that keeps no memory
into any application, so adding memory to one route leaves the others as they are. -/
def mapMem {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A Cred : Type} {L L' : Type → Type}
    (g : ∀ {β : Type}, L β → L' β) (sub : SubRouter S E Cmd U Env C A Cred L) :
    SubRouter S E Cmd U Env C A Cred L' :=
  { sub with endpoints := sub.endpoints.map (·.mapMem g) }

section MapMem
variable {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A Cred : Type} {L L' : Type → Type}
  (g : ∀ {β : Type}, L β → L' β) (sub : SubRouter S E Cmd U Env C A Cred L)

@[simp] theorem mapMem_name : (sub.mapMem g).name = sub.name := rfl
@[simp] theorem mapMem_prefixSegs : (sub.mapMem g).prefixSegs = sub.prefixSegs := rfl
@[simp] theorem mapMem_auth : (sub.mapMem g).auth = sub.auth := rfl
@[simp] theorem mapMem_cors : (sub.mapMem g).cors = sub.cors := rfl
@[simp] theorem mapMem_defaultPolicy : (sub.mapMem g).defaultPolicy = sub.defaultPolicy := rfl
@[simp] theorem mapMem_rateLimit : (sub.mapMem g).rateLimit = sub.rateLimit := rfl
@[simp] theorem mapMem_endpoints : (sub.mapMem g).endpoints = sub.endpoints.map (·.mapMem g) := rfl

end MapMem

end SubRouter

/-- User-type-erased mounted endpoint carrying its sub-router's `Cors`, `RateLimit`, middleware,
and proved policy theorems (`run_maxBody`, `run_requires_auth`, `run_enforces_csrf`,
`run_enforces_authz`, `run_enforces_authz_checkDb`), allowing one `Router` to mount sub-routers with
distinct user and credential types. -/
structure MountedEndpoint (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  name : String
  /-- The name of the sub-router it is an endpoint of, which its rate limit's bucket is kept under. -/
  subRouter : String
  method : Method
  allowHead : Bool := true
  auth : AuthMode := .required
  policy : RoutePolicy
  cors : Option Cors.Config
  rateLimit : Option RateLimitPolicy
  /-- What the sub-router does to each answer (middleware, `Cors`), then what the cache is told of
  it (`Cache.respond` of `policy.cache`). -/
  postProcess : Request → Response → Response
  pathPattern : PathPat
  matchPath : List String → Bool
  matchesReq : Request → Bool
  verifyOk : Request → Bool
  csrfOk : Request → Bool
  authzOk : Request → Bool
  hasCheckDb : Bool
  checkDbVerdict : S → Moment → Request → CheckDbVerdict
  onUnauthenticated : Request → Response
  onForbidden : Request → Response
  onTooLarge : Request → Response
  onDbFailed : Request → Response
  onDbUnknown : Request → Response
  run : TrustedProxyConfig → Request → Option (RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
  fitsPattern : ∀ req, matchesReq req = true →
    req.method = method ∧ pathPattern.accepts req.path = true
  /-- A request it matches has a path `matchPath` accepts (`Router.findEndpoint_eq_none`). -/
  matchPath_of_matchesReq : ∀ req, matchesReq req = true → matchPath req.path = true
  run_some_iff : ∀ cfg req, (run cfg req).isSome = matchesReq req
  run_maxBody :
    ∀ cfg req limit, matchesReq req = true → policy.body_max = some limit →
      limit < req.body.size →
      run cfg req = some (.done (.response (postProcess req (onTooLarge req))))
  run_requires_auth :
    ∀ cfg req, matchesReq req = true → auth = .required → verifyOk req = false →
      (∀ limit, policy.body_max = some limit → req.body.size ≤ limit) →
      run cfg req = some (.done (.response (postProcess req (onUnauthenticated req))))
  run_enforces_csrf :
    ∀ cfg req, matchesReq req = true → policy.csrf = true → req.method.isMutating = true →
      csrfOk req = false →
      (∀ limit, policy.body_max = some limit → req.body.size ≤ limit) →
      (auth = .required → verifyOk req = true) →
      run cfg req = some (.done (.response (postProcess req (onForbidden req))))
  run_enforces_authz :
    ∀ cfg req, matchesReq req = true → hasCheckDb = false → verifyOk req = true →
      authzOk req = false →
      (∀ limit, policy.body_max = some limit → req.body.size ≤ limit) →
      (policy.csrf = true → req.method.isMutating = true → csrfOk req = true) →
      run cfg req = some (.done (.response (postProcess req (onForbidden req))))
  run_enforces_authz_checkDb :
    ∀ cfg req, matchesReq req = true → hasCheckDb = true → verifyOk req = true →
      (∀ limit, policy.body_max = some limit → req.body.size ≤ limit) →
      (policy.csrf = true → req.method.isMutating = true → csrfOk req = true) →
      ∃ (β : Type) (q : QueryM S E β)
        (k : Db.Outcome E β → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)),
        run cfg req = some (.query q k) ∧
        (∀ db m, checkDbVerdict db m req = .forbidden →
          match q.runQuery m db with
          | .ok b => k (.ok b) = .done (.response (postProcess req (onForbidden req)))
          | .error e => k (.aborted e) = .done (.response (postProcess req (onForbidden req)))) ∧
        (∀ db m, auth = .required → checkDbVerdict db m req = .revoked →
          match q.runQuery m db with
          | .ok b => k (.ok b) = .done (.response (postProcess req (onUnauthenticated req)))
          | .error e => k (.aborted e) = .done (.response (postProcess req (onUnauthenticated req)))) ∧
        (auth ≠ .anyRead →
          ∀ why, k (.failed why) = .done (.response (postProcess req (onDbFailed req)))) ∧
        (auth ≠ .anyRead →
          ∀ why, k (.unknown why) = .done (.response (postProcess req (onDbUnknown req))))

namespace MountedEndpoint

/-- Computable check that two mounted endpoints cannot match the same HTTP method and URL path. -/
def disjoint {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (e₁ e₂ : MountedEndpoint S E Cmd C A L) : Bool :=
  e₁.method != e₂.method || e₁.pathPattern.disjoint e₂.pathPattern

/-- Computable check that every pair of distinct endpoints in `eps` is `disjoint`. -/
def pairwiseDisjoint {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} :
    List (MountedEndpoint S E Cmd C A L) → Bool
  | [] => true
  | e :: rest => rest.all (e.disjoint ·) && pairwiseDisjoint rest

end MountedEndpoint

private theorem accepts_prepend_of_stripPrefix (pre segs rest : List String) (pat : PathPat)
    (hstrip : Http.Endpoint.stripPrefix pre segs = some rest)
    (hacc : pat.accepts rest = true) :
    (pat.prepend pre).accepts segs = true := by
  induction pre generalizing segs with
  | nil =>
    simp only [Http.Endpoint.stripPrefix, Option.some.injEq] at hstrip
    subst hstrip
    exact hacc
  | cons p ps ih =>
    cases segs with
    | nil => simp [Http.Endpoint.stripPrefix] at hstrip
    | cons s ss =>
      simp only [Http.Endpoint.stripPrefix] at hstrip
      by_cases hps : p = s
      · subst hps
        simp only [beq_self_eq_true, ↓reduceIte] at hstrip
        rw [PathPat.prepend, PathPat.accepts_prependSeg]
        simp [ih ss hstrip]
      · have hbeq : (p == s) = false := beq_eq_false_iff_ne.mpr hps
        simp [hbeq] at hstrip

/-- Mount a single `Endpoint` under `sub`, erasing `U`, `Cred`, and `Env` and proving body-limit,
auth, CSRF, AuthZ, and URL pattern invariants once. -/
@[simp] def SubRouter.mountEndpoint {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A Cred : Type} {L : Type → Type}
    (sub : SubRouter S E Cmd U Env C A Cred L)
    (ep : Endpoint S E Cmd U Env C A L) :
    MountedEndpoint S E Cmd C A L :=
  let subReq (req : Request) : Option Request :=
    (Http.Endpoint.stripPrefix sub.prefixSegs req.path).map fun rest => { req with path := rest }
  let matchSub (req : Request) :=
    (subReq req).bind ep.match?
  let effPolicy : RoutePolicy := (ep.policy.or sub.defaultPolicy).getD {}
  -- The cache is told last, so no middleware sets a cookie on an answer it was told it may keep;
  -- whether it is a stream's head is read from the handler's answer, before any middleware.
  let post (req : Request) (part : Cache.Part) (resp : Response) : Response :=
    Cache.respond ep.auth effPolicy.cache req part
      (Cors.applyOpt sub.cors req (sub.middleware req resp))
  { name := ep.name
    subRouter := sub.name
    method := ep.method
    allowHead := ep.kind.allowsHead
    auth := ep.auth
    policy := effPolicy
    cors := sub.cors
    rateLimit := sub.rateLimit
    postProcess := fun req => post req .whole
    pathPattern := ep.pathPattern.prepend sub.prefixSegs
    matchPath := fun segs =>
      match Http.Endpoint.stripPrefix sub.prefixSegs segs with
      | some rest => ep.matchPath rest
      | none => false
    matchesReq := fun req => (matchSub req).isSome
    verifyOk := fun req => sub.auth.verifyOk req
    csrfOk := fun req => sub.auth.checkCsrf req (sub.auth.extract req)
    authzOk := fun req =>
      -- A route that reads no credential is not asked about it.
      (sub.auth.resolve.isDb && ep.auth == .anon) ||
      match sub.auth.authenticate req with
      | some a => ep.authz a.user
      | none => false
    hasCheckDb := sub.auth.resolve.isDb && ep.auth != .anon
    checkDbVerdict := fun db m req =>
      match sub.auth.resolve with
      | .db q =>
        match sub.auth.extract req with
        | some a =>
          match (q a.user a.source).runQuery m db with
          | .ok (some u) => if ep.authz u then .allowed else .forbidden
          | .ok none | .error _ => .revoked
        | none => .revoked
      | .pure _ =>
        match sub.auth.authenticate req with
        | some a => if ep.authz a.user then .allowed else .forbidden
        | none => .revoked
    onUnauthenticated := sub.auth.onUnauthenticated
    onForbidden := sub.auth.onForbidden
    onTooLarge := fun req => sub.formatError req 413 "request body too large"
    onDbFailed := StoreFault.failed.response sub.formatError
    onDbUnknown := StoreFault.unknown.response sub.formatError
    run := fun cfg req =>
      (matchSub req).map fun fn =>
        let ctx := sub.auth.context cfg req sub.env
        let extracted := sub.auth.extract req
        let runEp : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
          fun auth =>
            if ep.kind == .ws && !checkWsOrigin sub.auth effPolicy req auth then
              .done (.response (sub.auth.onForbidden req))
            else
              fn sub.formatError ctx auth
        (guard sub.auth ep.auth effPolicy ep.authz sub.formatError ctx extracted
          runEp).mapResponse (post req)
    fitsPattern := fun req hm => by
      dsimp only [matchSub, subReq] at hm
      cases hstrip : Http.Endpoint.stripPrefix sub.prefixSegs req.path with
      | none => simp [hstrip] at hm
      | some rest =>
        simp only [hstrip, Option.map_some, Option.bind_some] at hm
        obtain ⟨hmeth, hacc⟩ := ep.fitsPattern { req with path := rest } hm
        exact ⟨hmeth, accepts_prepend_of_stripPrefix sub.prefixSegs req.path rest ep.pathPattern hstrip hacc⟩
    matchPath_of_matchesReq := fun req hm => by
      dsimp only [matchSub, subReq] at hm
      cases hstrip : Http.Endpoint.stripPrefix sub.prefixSegs req.path with
      | none => simp [hstrip] at hm
      | some rest =>
        simp only [hstrip, Option.map_some, Option.bind_some] at hm
        simpa [hstrip] using ep.matchPath_of_match { req with path := rest } hm
    run_some_iff := fun cfg req => by
      cases h : matchSub req <;> simp
    run_maxBody := fun cfg req limit hm hlim hbig => by
      cases h : matchSub req with
      | none => simp [h] at hm
      | some fn =>
        simp only [Option.map_some, Option.some.injEq]
        rw [guard_maxBody sub.auth ep.auth effPolicy ep.authz sub.formatError _ _ _ hlim hbig]
        rfl
    run_requires_auth := fun cfg req hm hauth hv hbody => by
      cases h : matchSub req with
      | none => simp [h] at hm
      | some fn =>
        simp only [Option.map_some, Option.some.injEq]
        rw [guard_auth sub.auth ep.auth effPolicy ep.authz sub.formatError _ _ _ hauth hv hbody]
        rfl
    run_enforces_csrf := fun cfg req hm hcsrf hmut hfail hbody hauth => by
      cases h : matchSub req with
      | none => simp [h] at hm
      | some fn =>
        simp only [Option.map_some, Option.some.injEq]
        rw [guard_csrf sub.auth ep.auth effPolicy ep.authz sub.formatError _ _ _ hcsrf hmut hfail hbody hauth]
        rfl
    run_enforces_authz := fun cfg req hm hdb hv hdeny hbody hcsrf => by
      cases h : matchSub req with
      | none => simp [h] at hm
      | some fn =>
        cases hres : sub.auth.resolve with
        | db _ =>
          -- Only a route that reads no credential is not checked against the database, and its
          -- `authzOk` holds.
          have hanon : ep.auth = .anon := by simpa [AuthResolver.isDb, hres] using hdb
          simp [hres, AuthResolver.isDb, hanon] at hdeny
        | pure toUser =>
          have hauthEq : sub.auth.authenticate req = (sub.auth.extract req).bind (·.narrow toUser) := by
            simp [AuthScheme.authenticate, AuthScheme.resolvePure, hres]
          cases ha : (sub.auth.extract req).bind (·.narrow toUser) with
          | none => simp [AuthScheme.verifyOk, AuthScheme.verifyExtracted, hres, ha] at hv
          | some a =>
            have haDeny : ep.authz a.user = false := by
              simpa [hauthEq, ha, hres, AuthResolver.isDb] using hdeny
            simp only [Option.map_some, Option.some.injEq]
            rw [guard_authz sub.auth ep.auth effPolicy ep.authz sub.formatError _ _ _ hres ha haDeny hbody
              (fun hcp hmp => by simpa [AuthScheme.context] using hcsrf hcp hmp)]
            rfl
    run_enforces_authz_checkDb := fun cfg req hm hdb hv hbody hcsrf => by
      cases h : matchSub req with
      | none => simp [h] at hm
      | some fn =>
        cases hres : sub.auth.resolve with
        | pure _ => simp [AuthResolver.isDb, hres] at hdb
        | db q =>
          have hnotAnon : ep.auth ≠ .anon := by
            intro h; simp [AuthResolver.isDb, hres, h] at hdb
          cases hex : sub.auth.extract req with
          | none => simp [AuthScheme.verifyOk, AuthScheme.verifyExtracted, hres, hex] at hv
          | some a =>
            let runEp : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
              fun auth =>
                if ep.kind == .ws && !checkWsOrigin sub.auth effPolicy req auth then
                  .done (.response (sub.auth.onForbidden req))
                else
                  fn sub.formatError (sub.auth.context cfg req sub.env) auth
            obtain ⟨hg, hforb, hrev, hfail, hunk⟩ :=
              guard_authz_checkDb sub.auth ep.auth effPolicy ep.authz sub.formatError
                (sub.auth.context cfg req sub.env) runEp hres hnotAnon hbody
                (fun hcp hmp => by simpa [AuthScheme.context, hex] using hcsrf hcp hmp)
            refine ⟨Option U, q a.user a.source,
              fun o => (guard.afterDbCheck sub.auth ep.auth effPolicy ep.authz sub.formatError
                (sub.auth.context cfg req sub.env) runEp a o).mapResponse (post req),
              ?_, ?_, ?_, ?_, ?_⟩
            · simp only [Option.map_some, Option.some.injEq]
              rw [hg]
              rfl
            · intro db m hverd
              cases hrun : (q a.user a.source).runQuery m db with
              | error e => simp [hrun] at hverd
              | ok opt =>
                cases opt with
                | none => simp [hrun] at hverd
                | some u =>
                  simp only [hrun] at hverd
                  have hdeny : ep.authz u = false := by
                    cases hz : ep.authz u <;> simp [hz] at hverd; rfl
                  dsimp only
                  rw [hforb u hdeny]
                  rfl
            · intro db m hreq hverd
              obtain ⟨hnone, habort⟩ := hrev hreq
              cases hrun : (q a.user a.source).runQuery m db with
              | error e =>
                dsimp only
                rw [habort e]
                rfl
              | ok opt =>
                cases opt with
                | none =>
                  dsimp only
                  rw [hnone]
                  rfl
                | some u =>
                  simp only [hrun] at hverd
                  split at hverd <;> cases hverd
            · intro hreq why
              dsimp only
              rw [hfail hreq why]
              rfl
            · intro hreq why
              dsimp only
              rw [hunk hreq why]
              rfl }

/-- A sub-router as a router holds it: its name, and its endpoints with `U`, `Cred` and `Env`
erased, so one list holds sub-routers of different user types. Each endpoint is under its name,
which its rate limit's bucket is kept under: a `Mounted` whose endpoints say another cannot be
built. -/
structure Mounted (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  name : String
  endpoints : List (MountedEndpoint S E Cmd C A L)
  endpoints_under : ∀ ep ∈ endpoints, ep.subRouter = name
  /-- The session key its auth scheme reads from a request (`AuthScheme.extract`, then
  `AuthenticatedAs.sessionKey?`): a session cookie the scheme verifies, `none` for a bearer header
  or no credential. `Router.sessionOf` asks each sub-router in turn. -/
  sessionOf : Request → Option String

/-- Erase `U`, `Cred`, and `Env` from a `SubRouter`, proving body-limit, auth, CSRF, and AuthZ
enforcement (both pure and DB-backed `AuthResolver`) once for every mounted endpoint: what
`Router.of` takes a list of. -/
def SubRouter.mount {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A Cred : Type} {L : Type → Type}
    (sub : SubRouter S E Cmd U Env C A Cred L) : Mounted S E Cmd C A L :=
  { name := sub.name, endpoints := sub.endpoints.map sub.mountEndpoint
    endpoints_under := fun ep hep => by
      simp only [List.mem_map] at hep
      obtain ⟨_, _, rfl⟩ := hep
      rfl
    sessionOf := fun req => (sub.auth.extract req).bind (·.sessionKey?) }

/-- A mounted sub-router reads a request's session key as its auth scheme does. -/
@[simp] theorem SubRouter.mount_sessionOf {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env C A Cred : Type} {L : Type → Type} (sub : SubRouter S E Cmd U Env C A Cred L)
    (req : Request) : sub.mount.sessionOf req = (sub.auth.extract req).bind (·.sessionKey?) := rfl

/-- A mounted sub-router whose auth scheme verifies a session cookie in `req` reads that
cookie's session key. -/
theorem SubRouter.mount_sessionOf_cookie {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env C A Cred : Type} {L : Type → Type} (sub : SubRouter S E Cmd U Env C A Cred L)
    {req : Request} {cred : Cred} {key : String}
    (h : sub.auth.verify (req.arrived_ms / 1000) req = some ⟨cred, .cookie key⟩) :
    sub.mount.sessionOf req = some key := by
  simp only [mount_sessionOf, AuthScheme.extract, h, Option.map_some, Option.bind_some,
    AuthenticatedAs.sessionKey?, Auth.Source.sessionKey?]

/-- Unified application router composed from mounted `SubRouter`s, with trusted-proxy resolution,
trailing-slash policy (`strict | strip | redirect`), CORS, rate-limiting, `Accept`-negotiated
`404`, and automatic `405 Method Not Allowed` (`Allow`). -/
structure Router (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  /-- Its sub-routers as `Router.of` was given them, in the order listed. Its endpoints and its
  sub-routers' names are read from these (`endpoints`, `subRouters`), so neither can be given
  apart from the other. -/
  subs : List (Mounted S E Cmd C A L) := []
  proxy : TrustedProxyConfig := {}
  trailingSlash : TrailingSlashPolicy := .strict
  cors : Option Cors.Config := none
  rateLimit : Option RateLimitPolicy := none
  /-- Optional pure `QueryM` session check for `/_lanes/live` (paired with `Live.Options.sessionOf`):
  returning `false` or aborting revokes active SSE streams for that session and rejects new `POST`
  subscriptions with `401`. -/
  liveCheckSession : Option (String → QueryM S E Bool) := none
  notFound : Request → Response := fun req => Http.formatError req 404 "not found"
  onMethodNotAllowed : List Method → Request → Response := defaultMethodNotAllowed

namespace Router

/-- The endpoints of its sub-routers, in the order `findEndpoint` tries them. -/
def endpoints {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) : List (MountedEndpoint S E Cmd C A L) :=
  router.subs.flatMap (·.endpoints)

/-- The names of its sub-routers, in the order listed. -/
def subRouters {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) : List String :=
  router.subs.map (·.name)

/-- Lowercase incoming HTTP header names once at gate admission (before rate-limiting and
`/_lanes/live`). -/
def lowercaseHeaders (req : Request) : Request :=
  { req with headers := req.headers.map fun (k, v) => (k.toLower, v) }

/-- Shared route request normalization run once before route dispatch (and after gate admission,
top-level `rateLimit`, and `/_lanes/live` in `Serving.enter`): lowercases header names, runs
single-pass `parseMultipart`, and resolves plain HTML form `_method` overrides
(`PUT`/`PATCH`/`DELETE` on `POST`). -/
def prepareRequest (req : Request) : Request :=
  let req := lowercaseHeaders req
  let req := req.parseMultipart
  { req with method := Form.overrideMethod req }

/-- The router of `subs`, each a sub-router mounted (`Router.of [browser.mount, api.mount]`),
tried in the order listed: the one way to build a router. An application of one group of routes
gives one sub-router, and a binary that serves no route gives none. Two sub-routers of one name
would count their rate limits in one bucket, so a server refuses to start on them
(`subRoutersDistinct`), `Http.Loopback` answers `500` on them, and `routesDisjoint` is false of
them. -/
def of {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (subs : List (Mounted S E Cmd C A L))
    (proxy : TrustedProxyConfig := {})
    (trailingSlash : TrailingSlashPolicy := .strict)
    (cors : Option Cors.Config := none)
    (rateLimit : Option RateLimitPolicy := none)
    (liveCheckSession : Option (String → QueryM S E Bool) := none) : Router S E Cmd C A L :=
  { subs, proxy, trailingSlash, cors, rateLimit, liveCheckSession }

/-- The session key of `req` as the first of its sub-routers whose auth scheme finds one reads
it (`Mounted.sessionOf`): what the server binds a live watch token to, after any
`Live.Options.sessionOf` the app gives (`Router.liveOptions`). -/
def sessionOf {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) : Option String :=
  router.subs.findSome? (·.sessionOf req)

@[simp] theorem sessionOf_of {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    {L : Type → Type} (subs : List (Mounted S E Cmd C A L)) (proxy : TrustedProxyConfig)
    (trailingSlash : TrailingSlashPolicy) (cors : Option Cors.Config)
    (rateLimit : Option RateLimitPolicy) (liveCheckSession : Option (String → QueryM S E Bool))
    (req : Request) :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).sessionOf req =
      subs.findSome? (·.sessionOf req) := rfl

/-- A router whose first sub-router's auth scheme verifies a session cookie in `req` reads that
cookie's session key. -/
theorem sessionOf_cookie {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    {L : Type → Type} {U Env Cred : Type} (router : Router S E Cmd C A L)
    (sub : SubRouter S E Cmd U Env C A Cred L) (rest : List (Mounted S E Cmd C A L))
    (hsubs : router.subs = sub.mount :: rest) {req : Request} {cred : Cred} {key : String}
    (h : sub.auth.verify (req.arrived_ms / 1000) req = some ⟨cred, .cookie key⟩) :
    router.sessionOf req = some key := by
  simp only [sessionOf, hsubs, List.findSome?_cons, SubRouter.mount_sessionOf_cookie sub h]

/-- Whether no two of `names` are one. -/
def distinctNames : List String → Bool
  | [] => true
  | name :: rest => rest.all (· != name) && distinctNames rest

/-- The names more than one sub-router of `router` has, each once: what a server that does not
start says. -/
def repeatedSubRouters {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) : List String :=
  (router.subRouters.filter fun name => 1 < router.subRouters.count name).eraseDups

/-- Whether each sub-router of `router` has a name of its own. Every endpoint is under the name of
the sub-router that holds it (`Mounted.endpoints_under`), so each sub-router's rate limit then has a
bucket of its own, whatever the prefixes and the order listed
(`subRouter_ne_of_subRoutersDistinct`), and a router that fails it has a name that repeats
(`repeatedSubRouters`). Checked at server startup, which fails closed, and by `Http.Loopback` at
each request. -/
def subRoutersDistinct {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) : Bool :=
  distinctNames router.subRouters

/-- Duplicate endpoint names in `router`, if any. Checked at server startup so ambiguous metric
or route names fail closed. -/
def duplicateNames {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) : List String :=
  let (_, dups) := router.endpoints.foldl (init := (([] : List String), ([] : List String)))
    fun (seen, dups) ep =>
      if seen.contains ep.name then
        (seen, if dups.contains ep.name then dups else dups ++ [ep.name])
      else
        (ep.name :: seen, dups)
  dups

/-- Computable check that no two sub-routers of `router` share a name, and no two endpoints share
a `name` or can shadow one another on any HTTP method and URL path. Discharged by `rfl` or
`decide` on concrete routers. -/
def routesDisjoint {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) : Bool :=
  router.subRoutersDistinct && router.duplicateNames.isEmpty
    && MountedEndpoint.pairwiseDisjoint router.endpoints

/-- Whether an endpoint of `router` requires a logged-in user (`auth = .required`) exactly when
`names` lists its name, and each name listed is an endpoint's, so a route renamed or removed
cannot leave a stale name: the check `Router.auth_required_iff` turns into a theorem. -/
def requiresExactly {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (names : List String) : Bool :=
  (router.endpoints.all fun ep => (ep.auth == .required) == names.contains ep.name) &&
    names.all fun n => router.endpoints.any (·.name == n)

/-- Normalize a request's path according to `router.trailingSlash`. -/
def normalizeReq {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) : Request :=
  { req with path := router.trailingSlash.normalize req.path }

/-- First mounted endpoint matching `req` (after trailing-slash normalization, with `HEAD` → `GET`
fallback only onto `allowHead` read-only endpoints). -/
def findEndpoint {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) :
    Option (MountedEndpoint S E Cmd C A L × RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :=
  let normReq := router.normalizeReq req
  match router.endpoints.findSome? fun ep => (ep.run router.proxy normReq).map (ep, ·) with
  | some hit => some hit
  | none =>
    if normReq.method == .head then
      let asGet := { normReq with method := .get }
      router.endpoints.findSome? fun ep =>
        if ep.allowHead then (ep.run router.proxy asGet).map (ep, ·) else none
    else none

/-- Deduplicated HTTP methods allowed on `segs` across all mounted sub-routers (including `HEAD`
whenever an `allowHead` `GET` endpoint matches `segs`). -/
def allowedMethods {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (segs : List String) : List Method :=
  let normSegs := router.trailingSlash.normalize segs
  dedupMethods ((router.endpoints.filter (·.matchPath normSegs)).flatMap fun ep =>
    if ep.allowHead && ep.method == .get then [.get, .head] else [ep.method])

/-- Find a sub-router CORS preflight response for a path matching some mounted endpoint. -/
def subPreflight? {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) : Option Response :=
  let normSegs := router.trailingSlash.normalize req.path
  router.endpoints.findSome? fun ep =>
    if ep.matchPath normSegs then ep.cors.bind (·.preflight? req) else none

/-- Skip the mounted path scan when no CORS policy could answer. The logical definition
above stays reducible for applications that discharge the no-preflight premise by `rfl`. -/
@[no_expose] def subPreflightFast? {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) : Option Response :=
  if Cors.isPreflight req then router.subPreflight? req else none

@[csimp] theorem subPreflight?_eq_fast : @subPreflight? = @subPreflightFast? := by
  funext S E inst Cmd C A L router req
  unfold subPreflightFast?
  split
  · rfl
  · rename_i h
    unfold subPreflight?
    rw [List.findSome?_eq_none_iff]
    intro ep _
    split
    · cases ep.cors <;> simp [Cors.Config.preflight?, h]
    · rfl

/-- What the router makes of a request: the endpoint that matched it, if one did, and the program. -/
structure Routed (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  endpoint : Option (MountedEndpoint S E Cmd C A L)
  program : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)

/-- Match `req` once and decide its `Handler`: enforces top-level/sub-router CORS preflight and
trailing-slash redirect (`308`) before running `findEndpoint` (so preflights and redirects leave
`endpoint = none` without charging sub-router rate limits), then mounted endpoint policies,
`405 Method Not Allowed` (`Allow`), and `404`. -/
def route {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) : Routed S E Cmd C A L :=
  match router.cors.bind (·.preflight? req) with
  | some resp => { endpoint := none, program := .done (.response resp) }
  | none =>
    match router.trailingSlash.redirectTarget? req with
    | some target =>
      { endpoint := none
        program := .done (.response (Cors.applyOpt router.cors req (Response.redirect target 308))) }
    | none =>
      match router.subPreflight? req with
      | some resp => { endpoint := none, program := .done (.response resp) }
      | none =>
        let hit := router.findEndpoint req
        let prog :=
          match hit with
          | some (_, p) => p
          | none =>
            let allowed := router.allowedMethods req.path
            if allowed.isEmpty then .done (.response (router.notFound req))
            else .done (.response (router.onMethodNotAllowed allowed req))
        { endpoint := hit.map (·.1)
          program := match router.cors with
            | none => prog
            | some cfg => prog.mapResponse (fun _ => cfg.apply req) }

/-- The `Handler` for `req`. -/
def decide {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (req : Request) : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
  (router.route req).program

/-- Whether the request is governed by a top-level or mounted sub-router `RateLimitPolicy`. -/
def Routed.rateLimited {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (routed : Routed S E Cmd C A L) (router : Router S E Cmd C A L) : Bool :=
  router.rateLimit.isSome || routed.endpoint.any (·.rateLimit.isSome)

end Router

end Lanes.Http
