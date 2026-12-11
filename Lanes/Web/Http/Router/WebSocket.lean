/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy
public import Lanes.Web.Http.WebSocketSession

/-!
Stateless, actor-free WebSocket endpoint types (`WsConnect`, `WsStep`, `WsProgram`) and pure
upgrade guard (`guardWs`).

Each WebSocket connection holds only a losable per-connection cursor `σ` (never durable or
cross-connection state):
- `onConnect` runs a read-only `ReadRouteM` after `guardWs` enforces auth, DB session resolution,
  `authz`, browser `Origin` (CSWSH protection), and RFC 6455 handshake validation.
- `onMessage` runs a `RouteM` that may execute `QueryM` reads and `Cmd` writes from the app's
  closed `App.Spec` write set.
- `watch` (optional) runs a read-only `QueryM` whenever watched tables commit (or on poll fallback)
  to push new frames across replicas without actors.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v v'

/-- Outcome of `onConnect` when a WebSocket upgrade passes auth, origin, and RFC 6455 checks. -/
inductive WsConnect (σ : Type) where
  /-- Accept the upgrade (`101 Switching Protocols`) with initial cursor `state`, optional initial
  frames sent immediately after `101`, and optional negotiated subprotocol. -/
  | accept (state : σ) (send : List WebSocket.Message := []) (protocol : Option String := none)
  /-- Reject the upgrade with an ordinary HTTP response (e.g. `403`, `404`, `503`). -/
  | reject (response : Response)

/-- Outcome of handling one incoming WebSocket frame (`onMessage`). -/
inductive WsStep (σ : Type) where
  /-- Keep the connection open with updated cursor `state` and zero or more frames to send. -/
  | reply (state : σ) (send : List WebSocket.Message := [])
  /-- Close the connection with RFC 6455 `code` and `reason` (after sending any final frames). -/
  | close (code : Nat := 1000) (reason : String := "")
      (send : List WebSocket.Message := [])
  deriving Repr

/-- Type-erased stateless WebSocket session program returned once an upgrade is accepted. -/
structure WsProgram (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) : Type (max 1 v) where
  State : Type
  init : State
  initialSend : List WebSocket.Message := []
  protocol : Option String := none
  config : WebSocket.Session.Config := {}
  onMessage : State → WebSocket.Message → RouteM.Of S E Cmd C A (WsStep State)
  watch : Option (State → QueryM S E (State × List WebSocket.Message)) := none

namespace WsProgram

/-- Map every command issued by `onMessage` through `f`. -/
def mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} (f : ∀ {β : Type}, Cmd β → Cmd' β)
    (p : WsProgram S E Cmd C A) : WsProgram S E Cmd' C A where
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := (p.onMessage s msg).mapCmd f
  watch := p.watch

/-- Map every outside call and reply in `onMessage` through `toCall` and `fromReply`. -/
def mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (p : WsProgram S E Cmd C A) : WsProgram S E Cmd C' A' where
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := (p.onMessage s msg).mapCall toCall fromReply
  watch := p.watch

end WsProgram

/-- Pure upgrade guard for `Endpoint.ws`: enforces RFC 6455 handshake (`WebSocket.check`),
browser `Origin` check against `scheme.origin` when `policy.csrf = true` (CSWSH protection),
authentication (`AuthMode`), optional `AuthResolver.db`, and `authz`, before invoking `run`. -/
def guardWs {S U E Cred : Type} [DbState S] {Cmd : Type → Type v} {Env C A : Type}
    (scheme : AuthScheme S U E Cred) (mode : AuthMode) (policy : RoutePolicy)
    (authz : U → Bool) (formatError : Request → Nat → String → Response)
    (ctx : Ctx Env) (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A))) :
    RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A)) :=
  -- 1. Enforce RFC 6455 upgrade handshake before touching auth/DB.
  match WebSocket.check ctx.request with
  | .error e => .done (.error e.response)
  | .ok _ =>
    -- 2. Browser Cross-Site WebSocket Hijacking (CSWSH) protection when `origin` is configured.
    if policy.csrf && (scheme.origin.any fun orig => !ctx.request.sameOrigin orig) then
      .done (.error (scheme.onForbidden ctx.request))
    else
      -- 3. Auth + optional DB session resolution + authz.
      let afterAuth : Option (AuthenticatedAs U) →
          RouteM.Of S E Cmd C A (Except Response (WsProgram S E Cmd C A)) := fun resolved =>
        match resolved with
        | some a =>
          if authz a.user then run (some a)
          else .done (.error (scheme.onForbidden ctx.request))
        | none =>
          match mode with
          | .required => .done (.error (scheme.onUnauthenticated ctx.request))
          | .any => run none
      match scheme.resolve with
      | .pure toUser => afterAuth (extracted.bind (·.narrow toUser))
      | .db checkQ =>
        match extracted with
        | none => afterAuth none
        | some a =>
          .query (checkQ a.user a.sessionKey) fun
            | .ok (some u) => afterAuth (some { a with user := u })
            | .ok none | .aborted _ => afterAuth none
            | .failed _ => .done (.error (formatError ctx.request 503 "temporary error, please try again"))
            | .unknown _ => .done (.error (formatError ctx.request 504 "request outcome unknown"))

end Lanes.Http
