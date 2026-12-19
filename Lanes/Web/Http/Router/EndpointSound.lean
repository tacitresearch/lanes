/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint

/-!
What every kind of endpoint answers to a fault of the store (`Endpoint.Kind.AnswersFaults`). A
`503` says the request changed nothing and may be sent again, so an endpoint answers it only when
nothing before the fault took effect: after an outside call that was answered, or a commit, the
same fault is a `504`. The statement matches on the kind, so a new kind of endpoint does not
build until it is covered.

What a cache is told of a mounted endpoint's answers (`SubRouter.mountEndpoint_cacheSafe`).
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v

namespace Endpoint

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {U Env C A : Type} {L : Type → Type}

/-- What `ep` runs for a request `req` that its route matched, given the sub-router's error
formatter, the request's context and its credential. -/
def program (ep : Endpoint S E Cmd U Env C A L) (req : Request)
    (formatError : Request → Nat → String → Response) (ctx : Ctx Env)
    (auth : Option (AuthenticatedAs U)) : Option (RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :=
  (ep.match? req).map fun fn => fn formatError ctx auth

namespace Kind

/-- The program `p?` first makes the outside call `c` and, whatever the reply, then runs the query
`q`; when that query fails, it answers `fault` as `formatError` writes it for `request`. -/
def CallThenFails (p? : Option (RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))) (c : C)
    (deadline_ms : Nat) {β : Type} (q : QueryM S E β)
    (formatError : Request → Nat → String → Response) (request : Request) (fault : StoreFault) :
    Prop :=
  ∃ k, p? = some (.call c deadline_ms k) ∧ ∀ reply, ∃ k', k reply = .query q k' ∧
    ∀ why, k' (.failed why) = .done (.response (fault.response formatError request))

/-- The program `p?` first runs the command `c` and, once it committed, the query `q`; when that
query fails, it answers `fault` as `formatError` writes it for `request`. -/
def CommitThenFails (p? : Option (RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))) {γ : Type}
    (c : Cmd γ) {β : Type} (q : QueryM S E β) (formatError : Request → Nat → String → Response)
    (request : Request) (fault : StoreFault) : Prop :=
  ∃ k, p? = some (.txn c k) ∧ ∀ a, ∃ k', k (.ok a) = .query q k' ∧
    ∀ why, k' (.failed why) = .done (.response (fault.response formatError request))

/-- The program `p?` first runs the query `q`; when that query fails, it answers `fault` as
`formatError` writes it for `request`. -/
def FailsFirst (p? : Option (RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))) {β : Type}
    (q : QueryM S E β) (formatError : Request → Nat → String → Response) (request : Request)
    (fault : StoreFault) : Prop :=
  ∃ k, p? = some (.query q k) ∧
    ∀ why, k (.failed why) = .done (.response (fault.response formatError request))

/-- What an endpoint of each kind answers to a fault of the store, for every route, access, request
its route matched with its parameters, credential its access lets in, formatter and context. Where
the handler's first step is an outside call, answered, and its next a query that fails, `504`
(`StoreFault.unknown`): the call may have taken effect. Where its first step is a command that
committed and its next a query that fails, `504`. Where its first step is a query that fails,
`503` (`StoreFault.failed`): nothing took effect. A read and a WebSocket's `onConnect` issue no
command; a static endpoint runs no step of the store at all. -/
def AnswersFaults : Kind → Prop
  | .read =>
    ∀ {α β γ : Type} (name : String) (route : Route α β) (access : Access U)
      (policy : Option RoutePolicy) (hm : route.method = .get ∨ route.method = .head)
      (req : Request) (a : α) (b : β) (formatError : Request → Nat → String → Response)
      (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) (cap : access.Cap)
      (_ : route.match? req = some (a, .ok b)) (_ : access.resolve auth = .ok cap)
      (c : C) (deadline_ms : Nat) (q : QueryM S E γ),
    (∀ k : In U Env α β access → Rpc.Reply A → Except E γ → ReadHandlerM.Of S E C A L Response,
      CallThenFails ((Endpoint.read (Cmd := Cmd) name route access (fun r =>
          HandlerM.andThen (HandlerM.call c deadline_ms) fun reply =>
            HandlerM.andThen (HandlerM.query q) (k r reply)) policy hm).program
          req formatError ctx auth) c deadline_ms q formatError ctx.request .unknown) ∧
    (∀ k : In U Env α β access → Except E γ → ReadHandlerM.Of S E C A L Response,
      FailsFirst ((Endpoint.read (Cmd := Cmd) name route access (fun r =>
          HandlerM.andThen (HandlerM.query q) (k r)) policy hm).program
          req formatError ctx auth) q formatError ctx.request .failed)
  | .write =>
    ∀ {α β γ δ : Type} (name : String) (route : Route α β) (access : Access U)
      (policy : Option RoutePolicy) (hm : route.method ≠ .get ∧ route.method ≠ .head)
      (req : Request) (a : α) (b : β) (formatError : Request → Nat → String → Response)
      (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) (cap : access.Cap)
      (_ : route.match? req = some (a, .ok b)) (_ : access.resolve auth = .ok cap)
      (c : C) (deadline_ms : Nat) (cmd : Cmd δ) (q : QueryM S E γ),
    (∀ k : In U Env α β access → Rpc.Reply A → Except E γ → HandlerM.Of S E Cmd C A L Response,
      CallThenFails ((Endpoint.write name route access (fun r =>
          HandlerM.andThen (HandlerM.call c deadline_ms) fun reply =>
            HandlerM.andThen (HandlerM.query q) (k r reply)) policy hm).program
          req formatError ctx auth) c deadline_ms q formatError ctx.request .unknown) ∧
    (∀ k : In U Env α β access → Except E δ → Except E γ → HandlerM.Of S E Cmd C A L Response,
      CommitThenFails ((Endpoint.write name route access (fun r =>
          HandlerM.andThen (HandlerM.cmd cmd) fun x =>
            HandlerM.andThen (HandlerM.query q) (k r x)) policy hm).program
          req formatError ctx auth) cmd q formatError ctx.request .unknown) ∧
    (∀ k : In U Env α β access → Except E γ → HandlerM.Of S E Cmd C A L Response,
      FailsFirst ((Endpoint.write name route access (fun r =>
          HandlerM.andThen (HandlerM.query q) (k r)) policy hm).program
          req formatError ctx auth) q formatError ctx.request .failed)
  | .writeGet =>
    ∀ {α β γ δ : Type} (name : String) (route : Route α β) (access : Access U)
      (policy : Option RoutePolicy) (hm : route.method = .get)
      (req : Request) (a : α) (b : β) (formatError : Request → Nat → String → Response)
      (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) (cap : access.Cap)
      (_ : route.match? req = some (a, .ok b)) (_ : access.resolve auth = .ok cap)
      (c : C) (deadline_ms : Nat) (cmd : Cmd δ) (q : QueryM S E γ),
    (∀ k : In U Env α β access → Rpc.Reply A → Except E γ → HandlerM.Of S E Cmd C A L Response,
      CallThenFails ((Endpoint.writeGet name route access (fun r =>
          HandlerM.andThen (HandlerM.call c deadline_ms) fun reply =>
            HandlerM.andThen (HandlerM.query q) (k r reply)) policy hm).program
          req formatError ctx auth) c deadline_ms q formatError ctx.request .unknown) ∧
    (∀ k : In U Env α β access → Except E δ → Except E γ → HandlerM.Of S E Cmd C A L Response,
      CommitThenFails ((Endpoint.writeGet name route access (fun r =>
          HandlerM.andThen (HandlerM.cmd cmd) fun x =>
            HandlerM.andThen (HandlerM.query q) (k r x)) policy hm).program
          req formatError ctx auth) cmd q formatError ctx.request .unknown) ∧
    (∀ k : In U Env α β access → Except E γ → HandlerM.Of S E Cmd C A L Response,
      FailsFirst ((Endpoint.writeGet name route access (fun r =>
          HandlerM.andThen (HandlerM.query q) (k r)) policy hm).program
          req formatError ctx auth) q formatError ctx.request .failed)
  | .static =>
    ∀ (name : String) (assets : List Static.Asset) (req : Request)
      (formatError : Request → Nat → String → Response) (ctx : Ctx Env)
      (auth : Option (AuthenticatedAs U)) (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)),
    (Endpoint.static (Cmd := Cmd) (U := U) (Env := Env) name assets).program req formatError ctx auth
      = some p → ∃ response, p = .done (.response response)
  | .ws =>
    ∀ {α β γ σ : Type} (name : String) (route : Route α β) (access : Access U)
      (onMessage : In U Env α β access → σ → WebSocket.Message → RouteM.Of S E Cmd C A L (WsStep σ))
      (watch : WsWatch S E U Env α β access σ)
      (policy : Option RoutePolicy) (config : WebSocket.Session.Config) (hm : route.method = .get)
      (req : Request) (a : α) (b : β) (formatError : Request → Nat → String → Response)
      (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) (cap : access.Cap) (key : String)
      (_ : route.match? req = some (a, .ok b)) (_ : access.resolve auth = .ok cap)
      (_ : WebSocket.check ctx.request = .ok key)
      (c : C) (deadline_ms : Nat) (q : QueryM S E γ),
    (∀ k : In U Env α β access → Rpc.Reply A → Except E γ → ReadHandlerM.Of S E C A L (WsConnect σ),
      CallThenFails ((Endpoint.ws name route access (fun r =>
          HandlerM.andThen (HandlerM.call c deadline_ms) fun reply =>
            HandlerM.andThen (HandlerM.query q) (k r reply)) onMessage watch policy config hm).program
          req formatError ctx auth) c deadline_ms q formatError ctx.request .unknown) ∧
    (∀ k : In U Env α β access → Except E γ → ReadHandlerM.Of S E C A L (WsConnect σ),
      FailsFirst ((Endpoint.ws name route access (fun r =>
          HandlerM.andThen (HandlerM.query q) (k r)) onMessage watch policy config hm).program
          req formatError ctx auth) q formatError ctx.request .failed)

/-- **No endpoint answers a fault after an effect as safe to repeat**: every kind of endpoint
answers a failed query after an answered outside call or a commit `504`, and `503` only when the
query that failed was the first step. A new kind of endpoint is a new case here. -/
theorem answersFaults : ∀ k : Kind, k.AnswersFaults (S := S) (E := E) (Cmd := Cmd) (U := U)
    (Env := Env) (C := C) (A := A) (L := L)
  | .read => by
    intro name route access policy hm req a b formatError ctx auth cap hroute hcap c d q
    refine ⟨fun k => ?_, fun k => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.read, hroute, hcap]; rfl
      · exact fun reply => ⟨_, rfl, fun why => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.read, hroute, hcap]; rfl
      · exact fun why => rfl
  | .write => by
    intro name route access policy hm req a b formatError ctx auth cap hroute hcap c d cmd q
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.write, hroute, hcap]; rfl
      · exact fun reply => ⟨_, rfl, fun why => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.write, hroute, hcap]; rfl
      · exact fun x => ⟨_, rfl, fun why => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.write, hroute, hcap]; rfl
      · exact fun why => rfl
  | .writeGet => by
    intro name route access policy hm req a b formatError ctx auth cap hroute hcap c d cmd q
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.writeGet, hroute, hcap]; rfl
      · exact fun reply => ⟨_, rfl, fun why => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.writeGet, hroute, hcap]; rfl
      · exact fun x => ⟨_, rfl, fun why => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.writeGet, hroute, hcap]; rfl
      · exact fun why => rfl
  | .static => by
    intro name assets req formatError ctx auth p hp
    simp only [program, Endpoint.static, Option.map_map] at hp
    cases hs : Static.serve assets req with
    | none => simp [hs] at hp
    | some response => simp [hs] at hp; exact ⟨response, hp.symm⟩
  | .ws => by
    intro name route access onMessage watch policy config hm req a b formatError ctx auth
      cap key hroute hcap hcheck c d q
    refine ⟨fun k => ?_, fun k => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.ws, hroute, hcap, hcheck]; rfl
      · exact fun reply => ⟨_, rfl, fun why => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp [program, Endpoint.ws, hroute, hcap, hcheck]; rfl
      · exact fun why => rfl

end Kind

end Endpoint

/-- **No answer is marked public that comes from an endpoint that is not anonymous, answers a request
with a cookie or authorization, or sets a cookie**: for a mounted endpoint whose policy declares a
freshness, every result its program can end with, past every answer the store and the world give
it, has one `Cache-Control`, rendered from a freshness that is public only then
(`Cache.SafeResult`). -/
theorem SubRouter.mountEndpoint_cacheSafe {S E : Type} [DbState S] {Cmd : Type → Type v}
    {U Env C A Cred : Type} {L : Type → Type}
    (sub : SubRouter S E Cmd U Env C A Cred L) (ep : Endpoint S E Cmd U Env C A L) {f : Freshness}
    (hf : ((ep.policy.or sub.defaultPolicy).getD {}).cache = some f)
    (cfg : TrustedProxyConfig) (req : Request)
    {p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hrun : (sub.mountEndpoint ep).run cfg req = some p) :
    Cache.Ends (Cache.SafeResult ep.auth req) p := by
  simp only [SubRouter.mountEndpoint, Option.map_eq_some_iff] at hrun
  obtain ⟨_, _, rfl⟩ := hrun
  rw [hf]
  exact Cache.mapResponse_safe ..

end Lanes.Http
