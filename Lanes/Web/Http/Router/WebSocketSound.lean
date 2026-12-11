/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint
public import Lanes.Web.Http.RouterSound

/-!
Soundness theorems for stateless, actor-free WebSocket endpoints (`Endpoint.ws`, `guardWs`,
`WsProgram`):
- `guardWs_handshake`: invalid RFC 6455 upgrade requests are rejected before touching auth or DB.
- `guardWs_origin`: cross-origin browser upgrades are rejected (`403` / `onForbidden`) when
  `policy.csrf = true` and `scheme.origin = some orig` (CSWSH protection).
- `guardWs_requires_auth`: `.required` WebSocket endpoints reject unauthenticated upgrades before
  touching the DB.
- `Endpoint.ws_onConnect_readOnly`: `onConnect` issues zero write commands (`ReadRouteM`).
- `WsProgram.commandsHold_mapCmd`: `mapCmd` preserves command predicates across `onMessage`.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v v'

/-- An invalid RFC 6455 upgrade request is rejected immediately by `guardWs`, before checking
origin, authentication, or running any database query. -/
theorem guardWs_handshake {S U E Cred : Type} [DbState S] {Cmd : Type → Type v} {Env C A : Type}
    (scheme : AuthScheme S U E Cred) (mode : AuthMode) (policy : RoutePolicy)
    (authz : U → Bool) (formatError : Request → Nat → String → Response)
    (ctx : Ctx Env) (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A)))
    {e} (hbad : WebSocket.check ctx.request = .error e) :
    guardWs scheme mode policy authz formatError ctx extracted run = .done (.error e.response) := by
  simp [guardWs, hbad]

/-- Cross-Site WebSocket Hijacking (CSWSH) protection: when `policy.csrf = true` and
`scheme.origin = some orig`, any upgrade request failing `sameOrigin orig` is rejected with
`scheme.onForbidden` before touching authentication or the database. -/
theorem guardWs_origin {S U E Cred : Type} [DbState S] {Cmd : Type → Type v} {Env C A : Type}
    (scheme : AuthScheme S U E Cred) (mode : AuthMode) (policy : RoutePolicy)
    (authz : U → Bool) (formatError : Request → Nat → String → Response)
    (ctx : Ctx Env) (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A)))
    {key : String} (hok : WebSocket.check ctx.request = .ok key)
    (hcsrf : policy.csrf = true) {orig : String} (horig : scheme.origin = some orig)
    (hbad : ctx.request.sameOrigin orig = false) :
    guardWs scheme mode policy authz formatError ctx extracted run =
      .done (.error (scheme.onForbidden ctx.request)) := by
  simp [guardWs, hok, hcsrf, horig, hbad]

/-- A `.required` WebSocket endpoint rejects unauthenticated upgrade requests (`extracted = none`)
with `scheme.onUnauthenticated` before running `onConnect` or touching the database. -/
theorem guardWs_requires_auth {S U E Cred : Type} [DbState S] {Cmd : Type → Type v} {Env C A : Type}
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy)
    (authz : U → Bool) (formatError : Request → Nat → String → Response)
    (ctx : Ctx Env)
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A)))
    {key : String} (hok : WebSocket.check ctx.request = .ok key)
    (horig : (policy.csrf && (scheme.origin.any fun orig => !ctx.request.sameOrigin orig)) = false) :
    guardWs scheme .required policy authz formatError ctx none run =
      .done (.error (scheme.onUnauthenticated ctx.request)) := by
  unfold guardWs
  rw [hok]
  simp only [horig, Bool.false_eq_true, ↓reduceIte]
  cases scheme.resolve <;> rfl

/-- `Endpoint.ws`'s `onConnect` program issues zero write commands, vacuously satisfying
`RouteM.CommandsHold Allowed` for every predicate `Allowed`. -/
theorem Endpoint.ws_onConnect_readOnly {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env α β C A σ : Type}
    (name : String) (route : Route α β) (access : Access U) (policy : Option RoutePolicy)
    (onConnect : α → β → Ctx Env → access.Cap → ReadRouteM.Of S E C A (WsConnect σ))
    (onMessage : σ → WebSocket.Message → RouteM.Of S E Cmd C A (WsStep σ))
    (watch : Option (σ → QueryM S E (σ × List WebSocket.Message)))
    (config : WebSocket.Session.Config)
    (hmethod : route.method = .get)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A))}
    (hm : (Endpoint.ws name route access policy onConnect onMessage watch config hmethod).ws? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) :
    RouteM.CommandsHold Allowed (fn fmt ctx auth) := by
  simp only [Endpoint.ws, Option.map_eq_some_iff] at hm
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

private theorem routeM_commandsHold_mapCmd {S E : Type} [DbState S]
    {Cmd : Type → Type v} {Cmd' : Type → Type v'} {C A α : Type}
    {f : ∀ {γ : Type}, Cmd γ → Cmd' γ}
    {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    {Allowed' : ∀ {γ : Type}, Cmd' γ → Prop}
    (hf : ∀ {γ : Type} (c : Cmd γ), Allowed c → Allowed' (f c)) :
    ∀ {p : RouteM.Of S E Cmd C A α}, RouteM.CommandsHold Allowed p →
      RouteM.CommandsHold Allowed' (p.mapCmd f)
  | .done _, _ => trivial
  | .query _ _, h => fun o => routeM_commandsHold_mapCmd hf (h o)
  | .watch _ _, h => fun o => routeM_commandsHold_mapCmd hf (h o)
  | .txn c _, h => ⟨hf c h.1, fun o => routeM_commandsHold_mapCmd hf (h.2 o)⟩
  | .call _ _ _, h => fun r => routeM_commandsHold_mapCmd hf (h r)
  | .offload _ _, h => fun b => routeM_commandsHold_mapCmd hf (h b)

/-- Mapping commands via `WsProgram.mapCmd` preserves `RouteM.CommandsHold` for every state and
incoming message. -/
theorem WsProgram.commandsHold_mapCmd {S E : Type} [DbState S]
    {Cmd : Type → Type v} {Cmd' : Type → Type v'} {C A : Type}
    {f : ∀ {γ : Type}, Cmd γ → Cmd' γ}
    {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    {Allowed' : ∀ {γ : Type}, Cmd' γ → Prop}
    (hf : ∀ {γ : Type} (c : Cmd γ), Allowed c → Allowed' (f c))
    (p : WsProgram S E Cmd C A)
    (h : ∀ s msg, RouteM.CommandsHold Allowed (p.onMessage s msg)) :
    ∀ s msg, RouteM.CommandsHold Allowed' ((p.mapCmd f).onMessage s msg) :=
  fun s msg => routeM_commandsHold_mapCmd hf (h s msg)

end Lanes.Http
