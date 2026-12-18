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
    {U Env α β σ C A : Type} {L : Type → Type}
    (name : String) (route : Route α β) (access : Access U)
    (onConnect : In U Env α β access → ReadHandlerM.Of S E C A L (WsConnect σ))
    (onMessage : In U Env α β access → σ → WebSocket.Message → RouteM.Of S E Cmd C A L (WsStep σ))
    (watch : WsWatch S E U Env α β access σ)
    (policy : Option RoutePolicy) (config : WebSocket.Session.Config)
    (hmethod : route.method = .get)
    (Allowed : ∀ {γ : Type}, Cmd γ → Prop)
    (hmsg : ∀ r s msg, RouteM.CommandsHold Allowed (onMessage r s msg))
    {req : Request}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
        have hread : ∀ (e : Effects) (p : ReadRouteM.Of S E C A L (Except StoreFault (WsConnect σ))),
            RouteM.ResultCommandsHold Allowed
              (HandlerM.bindFrom e (p.mapCmd (fun c => nomatch c)) fun e x => .done <| match x with
                | .ok (.reject resp) => RouteResult.response resp
                | .ok (.accept init initialSend protocol) =>
                  RouteResult.ws {
                    name, State := σ, init, initialSend, protocol, config
                    onMessage := onMessage r
                    watch := match watch with
                      | .none => .none
                      | .perSocket w => .perSocket (w r)
                      | .topic subscribe poll advance cursorOf =>
                        let sub := subscribe r init
                        .topic {
                          topic := sub.topic, initCursor := sub.initCursor
                          poll := poll r.env sub.topic, advance, cursorOf }
                      | .changes topicFn onChanges onLost =>
                        let t := topicFn r init
                        .changes {
                          topic := t
                          onChanges := onChanges r.env t
                          onLost := onLost r.env t } }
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

/-- **Topic poll independence**: for any `Endpoint.ws` using `WsWatch.topic`, the compiled
`WsTopicWatch.poll` query depends only on `(ctx.env, topic)` — never on the caller's identity
(`r.me`), HTTP request (`r.request`), captures, query parameters, or initial socket cursor. Two
connections that subscribe to the same `topic` under the same `env` therefore always share the
exact same `poll` query. -/
theorem Endpoint.ws_topic_poll_independent {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env α β σ C A : Type} {L : Type → Type}
    (name : String) (route : Route α β) (access : Access U)
    (onMessage : In U Env α β access → σ → WebSocket.Message → RouteM.Of S E Cmd C A L (WsStep σ))
    (subscribe : In U Env α β access → σ → WsSubscription)
    (poll : Env → String → Int64 → QueryM S E (List WsTopicBatch))
    (advance : σ → Int64 → σ) (cursorOf : σ → Option Int64)
    (policy : Option RoutePolicy) (config : WebSocket.Session.Config)
    (hmethod : route.method = .get)
    (env : Env) (topic : String)
    (req₁ req₂ : Request) (a₁ a₂ : α) (b₁ b₂ : β)
    (fmt : Request → Nat → String → Response)
    (ctx₁ ctx₂ : Ctx Env) (auth₁ auth₂ : Option (AuthenticatedAs U))
    (cap₁ cap₂ : access.Cap) (key₁ key₂ : String)
    (init₁ init₂ : σ) (send₁ send₂ : List WebSocket.Message) (proto₁ proto₂ : Option String)
    (henv₁ : ctx₁.env = env) (henv₂ : ctx₂.env = env)
    (hroute₁ : route.match? req₁ = some (a₁, .ok b₁))
    (hroute₂ : route.match? req₂ = some (a₂, .ok b₂))
    (hcap₁ : access.resolve auth₁ = .ok cap₁)
    (hcap₂ : access.resolve auth₂ = .ok cap₂)
    (hcheck₁ : WebSocket.check ctx₁.request = .ok key₁)
    (hcheck₂ : WebSocket.check ctx₂.request = .ok key₂)
    (htopic₁ : (subscribe { ctx₁ with captures := a₁, params := b₁, me := cap₁ } init₁).topic = topic)
    (htopic₂ : (subscribe { ctx₂ with captures := a₂, params := b₂, me := cap₂ } init₂).topic = topic) :
    let ep := Endpoint.ws name route access
      (fun _ => pure (.accept init₁ send₁ proto₁))
      onMessage (.topic subscribe poll advance cursorOf) policy config hmethod
    let ep₂ := Endpoint.ws name route access
      (fun _ => pure (.accept init₂ send₂ proto₂))
      onMessage (.topic subscribe poll advance cursorOf) policy config hmethod
    (∃ fn₁, ep.match? req₁ = some fn₁ ∧
      fn₁ fmt ctx₁ auth₁ = .done (.ws {
        name, State := σ, init := init₁, initialSend := send₁, protocol := proto₁, config
        onMessage := onMessage { ctx₁ with captures := a₁, params := b₁, me := cap₁ }
        watch := .topic {
          topic
          initCursor := (subscribe { ctx₁ with captures := a₁, params := b₁, me := cap₁ } init₁).initCursor
          poll := poll env topic
          advance, cursorOf } })) ∧
    (∃ fn₂, ep₂.match? req₂ = some fn₂ ∧
      fn₂ fmt ctx₂ auth₂ = .done (.ws {
        name, State := σ, init := init₂, initialSend := send₂, protocol := proto₂, config
        onMessage := onMessage { ctx₂ with captures := a₂, params := b₂, me := cap₂ }
        watch := .topic {
          topic
          initCursor := (subscribe { ctx₂ with captures := a₂, params := b₂, me := cap₂ } init₂).initCursor
          poll := poll env topic
          advance, cursorOf } })) := by
  constructor
  · simp only [Endpoint.ws, hroute₁, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    simp only [hcap₁, hcheck₁, HandlerM.run, HandlerM.bindFrom, Pure.pure, HandlerM.mk,
      Db.Workflow.Of.mapCmd, henv₁, htopic₁]
  · simp only [Endpoint.ws, hroute₂, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    simp only [hcap₂, hcheck₂, HandlerM.run, HandlerM.bindFrom, Pure.pure, HandlerM.mk,
      Db.Workflow.Of.mapCmd, henv₂, htopic₂]

/-- **Announcement-driven watch independence**: for any `Endpoint.ws` using `WsWatch.changes`,
the compiled `WsChangesWatch.onChanges` query and `WsChangesWatch.onLost` frames depend only on
`(ctx.env, topic)` — never on the caller's identity (`r.me`), HTTP request (`r.request`), captures,
query parameters, or initial socket state. Two connections that subscribe to the same `topic` under
the same `env` therefore always share the exact same `onChanges` query and `onLost` frames. -/
theorem Endpoint.ws_changes_independent {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env α β σ C A : Type} {L : Type → Type}
    (name : String) (route : Route α β) (access : Access U)
    (onMessage : In U Env α β access → σ → WebSocket.Message → RouteM.Of S E Cmd C A L (WsStep σ))
    (topicFn : In U Env α β access → σ → String)
    (onChanges : Env → String → List Db.Change → QueryM S E (Option (List WebSocket.Message)))
    (onLost : Env → String → List WebSocket.Message)
    (policy : Option RoutePolicy) (config : WebSocket.Session.Config)
    (hmethod : route.method = .get)
    (env : Env) (topic : String)
    (req₁ req₂ : Request) (a₁ a₂ : α) (b₁ b₂ : β)
    (fmt : Request → Nat → String → Response)
    (ctx₁ ctx₂ : Ctx Env) (auth₁ auth₂ : Option (AuthenticatedAs U))
    (cap₁ cap₂ : access.Cap) (key₁ key₂ : String)
    (init₁ init₂ : σ) (send₁ send₂ : List WebSocket.Message) (proto₁ proto₂ : Option String)
    (henv₁ : ctx₁.env = env) (henv₂ : ctx₂.env = env)
    (hroute₁ : route.match? req₁ = some (a₁, .ok b₁))
    (hroute₂ : route.match? req₂ = some (a₂, .ok b₂))
    (hcap₁ : access.resolve auth₁ = .ok cap₁)
    (hcap₂ : access.resolve auth₂ = .ok cap₂)
    (hcheck₁ : WebSocket.check ctx₁.request = .ok key₁)
    (hcheck₂ : WebSocket.check ctx₂.request = .ok key₂)
    (htopic₁ : topicFn { ctx₁ with captures := a₁, params := b₁, me := cap₁ } init₁ = topic)
    (htopic₂ : topicFn { ctx₂ with captures := a₂, params := b₂, me := cap₂ } init₂ = topic) :
    let ep := Endpoint.ws name route access
      (fun _ => pure (.accept init₁ send₁ proto₁))
      onMessage (.changes topicFn onChanges onLost) policy config hmethod
    let ep₂ := Endpoint.ws name route access
      (fun _ => pure (.accept init₂ send₂ proto₂))
      onMessage (.changes topicFn onChanges onLost) policy config hmethod
    (∃ fn₁, ep.match? req₁ = some fn₁ ∧
      fn₁ fmt ctx₁ auth₁ = .done (.ws {
        name, State := σ, init := init₁, initialSend := send₁, protocol := proto₁, config
        onMessage := onMessage { ctx₁ with captures := a₁, params := b₁, me := cap₁ }
        watch := .changes {
          topic
          onChanges := onChanges env topic
          onLost := onLost env topic } })) ∧
    (∃ fn₂, ep₂.match? req₂ = some fn₂ ∧
      fn₂ fmt ctx₂ auth₂ = .done (.ws {
        name, State := σ, init := init₂, initialSend := send₂, protocol := proto₂, config
        onMessage := onMessage { ctx₂ with captures := a₂, params := b₂, me := cap₂ }
        watch := .changes {
          topic
          onChanges := onChanges env topic
          onLost := onLost env topic } })) := by
  constructor
  · simp only [Endpoint.ws, hroute₁, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    simp only [hcap₁, hcheck₁, HandlerM.run, HandlerM.bindFrom, Pure.pure, HandlerM.mk,
      Db.Workflow.Of.mapCmd, henv₁, htopic₁]
  · simp only [Endpoint.ws, hroute₂, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    simp only [hcap₂, hcheck₂, HandlerM.run, HandlerM.bindFrom, Pure.pure, HandlerM.mk,
      Db.Workflow.Of.mapCmd, henv₂, htopic₂]

end Lanes.Http
