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
`onConnect`, whatever it ends in, a fault included, and for every `onMessage s msg` frame)
whenever `onMessage` satisfies `RouteM.CommandsHold Allowed`. -/
theorem Endpoint.ws_resultCommandsHold {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env α β σ C A : Type}
    (name : String) (route : Route α β) (access : Access U)
    (onConnect : In U Env α β access → ReadHandlerM.Of S E C A (WsConnect σ))
    (onMessage : In U Env α β access → σ → WebSocket.Message → RouteM.Of S E Cmd C A (WsStep σ))
    (watch : Option (In U Env α β access → σ → QueryM S E (σ × List WebSocket.Message)))
    (policy : Option RoutePolicy) (config : WebSocket.Session.Config)
    (hmethod : route.method = .get)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    (hmsg : ∀ r s msg, RouteM.CommandsHold Allowed (onMessage r s msg))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A (RouteResult S E Cmd C A)}
    (hm : (Endpoint.ws name route access onConnect onMessage watch policy config hmethod).match? req
      = some fn)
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
        let r : In U Env α β access := { ctx with captures := a, params := b, me := cap }
        have hread : ∀ (e : Effects) (p : ReadRouteM.Of S E C A (Except StoreFault (WsConnect σ))),
            RouteM.ResultCommandsHold Allowed
              (HandlerM.bindFrom e (p.mapCmd (fun c => nomatch c)) fun e x => .done <| match x with
                | .ok (.reject resp) => RouteResult.response resp
                | .ok (.accept init initialSend protocol) =>
                  RouteResult.ws {
                    State := σ, init, initialSend, protocol, config
                    onMessage := onMessage r
                    watch := watch.map fun w => w r }
                | .error fault => .response ((fault.after e).response fmt ctx.request)) := by
          intro e p
          induction p generalizing e with
          | done res =>
            cases res with
            | error _ => trivial
            | ok c =>
              cases c with
              | reject resp => trivial
              | accept init initialSend protocol => exact fun s msg => hmsg r s msg
          | query _ _ ih => exact fun o _ => ih o _
          | watch _ _ ih => exact fun o _ => ih o _
          | txn c _ => nomatch c
          | call _ _ _ ih => exact fun r => ih r _
          | offload _ _ ih => exact fun x => ih x _
        exact hread .clean (HandlerM.run (onConnect r))

end Lanes.Http
