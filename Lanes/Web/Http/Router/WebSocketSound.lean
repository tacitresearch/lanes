/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint

/-!
Soundness of fail-closed CSWSH `checkWsOrigin` and stateless `Endpoint.ws` routes.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v

/-- When `policy.csrf = true` and `scheme.origin = none` (unconfigured), any cookie-authenticated
WebSocket upgrade is rejected fail-closed (`checkWsOrigin = false`). -/
theorem checkWsOrigin_none_origin_cookie_false {S U E Cred : Type} [DbState S]
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (req : Request)
    (a : AuthenticatedAs U) (sk : String)
    (hcsrf : policy.csrf = true) (horig : scheme.origin = none)
    (hsrc : a.source = .cookie sk) :
    checkWsOrigin scheme policy req (some a) = false := by
  simp [checkWsOrigin, hcsrf, horig, hsrc]

/-- When `policy.csrf = true` and `scheme.origin = none` (unconfigured), any browser upgrade
carrying an `Origin` header is rejected fail-closed (`checkWsOrigin = false`). -/
theorem checkWsOrigin_none_origin_header_false {S U E Cred : Type} [DbState S]
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (req : Request)
    (auth : Option (AuthenticatedAs U)) (origHdr : String)
    (hcsrf : policy.csrf = true) (horig : scheme.origin = none)
    (hhdr : req.header? "origin" = some origHdr) :
    checkWsOrigin scheme policy req auth = false := by
  simp [checkWsOrigin, hcsrf, horig, hhdr]

/-- When `policy.csrf = true` and `scheme.origin = some orig`, a browser upgrade whose `Origin`
header does not match `orig` is rejected (`checkWsOrigin = false`). -/
theorem checkWsOrigin_cross_origin_false {S U E Cred : Type} [DbState S]
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (req : Request)
    (auth : Option (AuthenticatedAs U)) (orig origHdr : String)
    (hcsrf : policy.csrf = true) (horig : scheme.origin = some orig)
    (hhdr : req.header? "origin" = some origHdr) (hbad : req.sameOrigin orig = false) :
    checkWsOrigin scheme policy req auth = false := by
  simp [checkWsOrigin, hcsrf, horig, hhdr, hbad]

/-- When `policy.csrf = true`, `scheme.origin = some orig`, and `req.sameOrigin orig = true`,
`checkWsOrigin` accepts the upgrade. -/
theorem checkWsOrigin_same_origin_true {S U E Cred : Type} [DbState S]
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (req : Request)
    (auth : Option (AuthenticatedAs U)) (orig : String)
    (hcsrf : policy.csrf = true) (horig : scheme.origin = some orig)
    (hsame : req.sameOrigin orig = true) :
    checkWsOrigin scheme policy req auth = true := by
  simp only [checkWsOrigin, hcsrf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, horig]
  split <;> simp [hsame]

/-- Every `Endpoint.ws` route satisfies `RouteM.ResultCommandsHold Allowed` (both during read-only
`onConnect` and for every `onMessage s msg` frame) whenever `onMessage` satisfies
`RouteM.CommandsHold Allowed`. -/
theorem Endpoint.ws_resultCommandsHold {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env α β σ C A : Type}
    (name : String) (route : Route α β) (access : Access U) (policy : Option RoutePolicy)
    (config : WebSocket.Session.Config)
    (onConnect : α → β → Ctx Env → access.Cap → ReadRouteM.Of S E C A (WsConnect σ))
    (onMessage : α → β → Ctx Env → access.Cap → σ → WebSocket.Message →
      RouteM.Of S E Cmd C A (WsStep σ))
    (watch : Option (α → β → Ctx Env → access.Cap → σ → QueryM S E (σ × List WebSocket.Message)))
    (hmethod : route.method = .get)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    (hmsg : ∀ a b ctx cap s msg, RouteM.CommandsHold Allowed (onMessage a b ctx cap s msg))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A (RouteResult S E Cmd C A)}
    (hm : (Endpoint.ws name route access policy config onConnect onMessage watch hmethod).match? req = some fn)
    (fmt : Request → Nat → String → Response) (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) :
    RouteM.ResultCommandsHold Allowed (fn fmt ctx auth) := by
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
    | ok b =>
      cases WebSocket.check ctx.request with
      | error _ => trivial
      | ok _ =>
        have hread : ∀ p : ReadRouteM.Of S E C A (WsConnect σ),
            RouteM.ResultCommandsHold Allowed
              ((p.mapCmd (fun c => nomatch c)).map fun
                | .reject resp => RouteResult.response resp
                | .accept init initialSend protocol =>
                  RouteResult.ws {
                    State := σ, init, initialSend, protocol, config
                    onMessage := onMessage a b ctx cap
                    watch := watch.map fun w => w a b ctx cap }) := by
          intro p
          induction p with
          | done res =>
            cases res with
            | reject resp => trivial
            | accept init initialSend protocol =>
              exact fun s msg => hmsg a b ctx cap s msg
          | query _ _ ih => exact fun o => ih o
          | watch _ _ ih => exact fun o => ih o
          | txn c _ => nomatch c
          | call _ _ _ ih => exact fun r => ih r
          | offload _ _ ih => exact fun x => ih x
        exact hread (onConnect a b ctx cap)

end Lanes.Http
