/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Serving

/-! What one core of a server decides (`Serving.step`): every pull has one answer, a stream let go
or a request cancelled is held no more, late answers change nothing, and stopping lets go of all. -/

@[expose] public section

namespace Lanes.Http.Serving

open Lanes.Db
open Lanes.Runtime (ReqId)

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

/-- A pull changes nothing the core holds, and is answered once: by a reply, by the live machine,
or by stepping its stream, whose step is answered by a reply (`step_stepped_one`). -/
theorem step_pull_one (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (head : Request)
    (index : Nat) (after : Option String) :
    ∃ e, step cfg s (.pull id head index after) = (s, [e]) ∧
      ((∃ r, e = .reply r) ∨ e = .livePull id head index after ∨ e = .step id) := by
  simp only [step]
  split
  · exact ⟨_, rfl, .inr (.inl rfl)⟩
  · exact ⟨_, rfl, .inr (.inr rfl)⟩
  · exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
  · exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩

/-- Stepping a stream gives exactly one reply, after letting the stream go if it ended. -/
theorem step_stepped_one (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (got : Stepped) :
    ∃ r, (step cfg s (.stepped id got)).2 = [.reply r] ∨
      (step cfg s (.stepped id got)).2 = [.release id, .reply r] := by
  cases got with
  | part chunk => exact ⟨_, .inl rfl⟩
  | ended => exact ⟨_, .inr rfl⟩
  | lost => exact ⟨_, .inr rfl⟩
  | away =>
    simp only [step]
    split <;> exact ⟨_, .inl rfl⟩

/-- A stream that ended is held no more. -/
theorem step_ended_drops (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) :
    (step cfg s (.stepped id .ended)).1.streams.contains id = false := by
  simp [step]

/-- A stream that ended is let go and finished. -/
theorem step_ended (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) :
    step cfg s (.stepped id .ended)
      = ({ s with streams := s.streams.erase id }, [.release id, .reply .finish]) := rfl

/-- A stream whose work off the core gave no part is let go and cut short. -/
theorem step_lost (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) :
    step cfg s (.stepped id .lost)
      = ({ s with streams := s.streams.erase id }, [.release id, .reply .cut]) := rfl

/-- Work off the core returning for a pulled stream waiting on it marks the stream ready and wakes
its connection. -/
theorem step_worked (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (waiting : s.streams[id]? = some (.pulled true)) :
    step cfg s (.worked id) =
      ({ s with streams := s.streams.insert id (.pulled false) }, [.wake id]) := by
  simp [step, waiting]

/-- A stream no connection writes is held no more, and what runs for it is let go. -/
theorem step_closed_drops (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) :
    (step cfg s (.closed id)).1.streams.contains id = false := by
  simp only [step]
  split <;> simp_all

theorem step_closed_releases (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (held : s.streams.contains id = true) :
    step cfg s (.closed id) = ({ s with streams := s.streams.erase id }, [.release id]) := by
  simp [step, held]

/-- A request the gate cancelled runs no more, and what runs for it is let go. -/
theorem step_cancel_drops (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) :
    (step cfg s (.cancel id)).1.running.contains id = false := by
  simp only [step]
  split <;> simp_all

theorem step_cancel_releases (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (runs : s.running.contains id = true) :
    step cfg s (.cancel id) =
      ({ s with limiting := s.limiting.erase id, running := s.running.erase id }, [.release id]) := by
  simp [step, runs]

/-- An answer for a request that runs no more (cancelled, lost, or stopped) changes nothing. -/
theorem step_resumed_late (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (next : Serving.RouteM S E Cmd C A L) (gone : s.running.contains id = false) :
    step cfg s (.resumed id next) = (s, []) := by
  simp [step, gone]

theorem step_lost_late (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (why : Lost)
    (gone : s.running.contains id = false) :
    step cfg s (.lost id why) = (s, []) := by
  simp [step, gone]

/-- Work in IO that gave no answer is answered by why, once. -/
theorem step_lost_answers (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (why : Lost)
    (runs : s.running.contains id = true) :
    step cfg s (.lost id why) =
      ({ s with running := s.running.erase id }, [.answer id why.response]) := by
  simp [step, runs]

/-- A live subscription answer for a request still running answers it once with the router's CORS
headers and drops it from `running`. -/
theorem step_subscribed (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (response : Response) {request : Request} {kind : String}
    (runs : s.running[id]? = some (request, kind)) :
    step cfg s (.subscribed id response) =
      ({ s with running := s.running.erase id },
        [.answer id (Cors.applyOpt cfg.router.cors request response)]) := by
  simp [step, runs]

/-- The top-level router rate limit runs before `/_lanes/live`, `Router.prepareRequest`, and route
dispatch alike: `enter` emits `.checkLimit id .top (RateLimit.shardConfig policy.config) ...`
leaving `running` and `streams` untouched, and refusal (`Input.limitChecked id false`) answers with
`policy.onLimited` (plus top-level CORS headers) with `running` and `streams` untouched. -/
theorem enter_topRateLimit_refuses (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (request : Request) {policy : RateLimitPolicy} {key : String}
    (hrl : cfg.router.rateLimit = some policy)
    (hkey : policy.keyOf (request.resolveClient cfg.router.proxy) request = some key) :
    let (s1, eff1) := enter cfg s id request
    let (s2, eff2) := step cfg s1 (.limitChecked id false)
    eff1 = [.checkLimit id .top (RateLimit.shardConfig policy.config)
        key request.arrived_ms policy.cost] ∧
      eff2 = [.answer id (Cors.applyOpt cfg.router.cors request (policy.onLimited request))] ∧
      s1.running = s.running ∧ s1.streams = s.streams ∧
      s2.running = s.running ∧ s2.streams = s.streams := by
  simp [enter, step, hrl, hkey]

/-- A mounted sub-router's rate-limit check in `afterTop` emits `.checkLimit id (.mount ep.subRouter)
(RateLimit.shardConfig policy.config) ...` on the prepared request, and refusal
(`Input.limitChecked id false`) applies both the sub-router's CORS headers and the top-level
router's CORS headers. -/
theorem enter_subRateLimit_cors (cfg : Config S E Cmd C A L) (s : State) (id : ReqId)
    (request : Request) {ep : MountedEndpoint S E Cmd C A L} {policy : RateLimitPolicy}
    {key : String}
    (hnotSub : (cfg.live && Live.isSubRequest request) = false)
    (hnotStream : (cfg.live && request.method == .get && request.path == Live.streamPath) = false)
    (hnotLivePre : (if cfg.live && request.method == .options && request.path == Live.streamPath then
      cfg.router.cors.bind (·.preflight? request) else none) = none)
    (hnotScript : (if cfg.live then cfg.script request else none) = none)
    (hep : (cfg.router.route (Router.prepareRequest request)).endpoint = some ep)
    (hrl : ep.rateLimit = some policy)
    (hkey : policy.keyOf ((Router.prepareRequest request).resolveClient cfg.router.proxy)
        (Router.prepareRequest request) = some key) :
    let (s1, eff1) := afterTop cfg s id request
    let (s2, eff2) := step cfg s1 (.limitChecked id false)
    eff1 = [.checkLimit id (.mount ep.subRouter) (RateLimit.shardConfig policy.config)
        key (Router.prepareRequest request).arrived_ms policy.cost] ∧
      eff2 = [.answer id (Cors.applyOpt cfg.router.cors (Router.prepareRequest request)
        (Cors.applyOpt ep.cors (Router.prepareRequest request)
          (policy.onLimited (Router.prepareRequest request))))] ∧
      s2.running = s.running ∧ s2.streams = s.streams := by
  unfold afterTop
  simp only [hnotSub, Bool.false_eq_true, ↓reduceIte, hnotStream, hnotLivePre, hnotScript]
  simp [step, hep, hrl, hkey]

/-- Stopping holds nothing, and lets go of every request that runs and every stream. -/
theorem step_stop (cfg : Config S E Cmd C A L) (s : State) :
    (step cfg s .stop).1.limiting.isEmpty ∧ (step cfg s .stop).1.running.isEmpty ∧
      (step cfg s .stop).1.streams.isEmpty ∧
      (step cfg s .stop).2 = (s.running.keys ++ s.streams.keys).map .release := by
  simp [step]

/-- A program that answers whole leaves its request no more running, and answers it once. -/
theorem finish_response (s : State) (id : ReqId) (response : Response) :
    finish (S := S) (E := E) (Cmd := Cmd) (C := C) (A := A) (L := L) s id (.response response) =
      ({ s with running := s.running.erase id }, [.answer id response]) := rfl

/-- A program whose answer streams holds the stream before its head is answered, so the first
pull finds it. -/
theorem finish_streamPull (s : State) (id : ReqId) (status : Nat) (headers : List (String × String))
    (src : StreamSource C A) :
    finish (S := S) (E := E) (Cmd := Cmd) (L := L) s id (.streamPull status headers src) =
      ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
        [.hold id src, .answer id (Response.stream status headers)]) := rfl

/-- Ending a request's program emits no rate-limit check. -/
theorem finish_no_checkLimit (s : State) (id : ReqId) (result : RouteResult S E Cmd C A L)
    {id' : ReqId} {target : LimitTarget} {c : RateLimit.Table.Config} {k : String} {t n : Nat} :
    Effect.checkLimit id' target c k t n ∉ (finish s id result).2 := by
  cases result <;> simp [finish]

/-- Stepping a request's program emits no rate-limit check. -/
theorem run_no_checkLimit (watches : Bool) (s : State) (id : ReqId) (p : Serving.RouteM S E Cmd C A L)
    {id' : ReqId} {target : LimitTarget} {c : RateLimit.Table.Config} {k : String} {t n : Nat} :
    Effect.checkLimit id' target c k t n ∉ (run watches s id p).2 := by
  fun_induction run watches s id p
  · simp
  · assumption
  · exact finish_no_checkLimit _ _ _
  · simp

/-- Any mounted sub-router rate-limit check emitted by `afterTop` targets the `subRouter` of the
endpoint the prepared request is routed to. -/
theorem afterTop_mounts (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (request : Request)
    {id' : ReqId} {name : String} {c : RateLimit.Table.Config} {k : String} {t n : Nat}
    (hmem : Effect.checkLimit id' (.mount name) c k t n ∈ (afterTop cfg s id request).2) :
    ∃ ep, (cfg.router.route (Router.prepareRequest request)).endpoint = some ep ∧
      ep.subRouter = name := by
  unfold afterTop at hmem
  split at hmem
  · simp at hmem
  · split at hmem
    · simp at hmem
    · split at hmem
      · simp at hmem
      · split at hmem
        · simp at hmem
        · cases hep : (cfg.router.route (Router.prepareRequest request)).endpoint with
          | none =>
            simp only [hep] at hmem
            exact absurd hmem (run_no_checkLimit _ _ _ _)
          | some ep =>
            simp only [hep] at hmem
            cases hrl : ep.rateLimit with
            | none =>
              simp only [hrl] at hmem
              exact absurd hmem (run_no_checkLimit _ _ _ _)
            | some policy =>
              simp only [hrl] at hmem
              cases hkey : policy.keyOf ((Router.prepareRequest request).resolveClient cfg.router.proxy)
                  (Router.prepareRequest request) with
              | none =>
                simp only [hkey] at hmem
                exact absurd hmem (run_no_checkLimit _ _ _ _)
              | some key =>
                simp only [hkey, List.mem_singleton, Effect.checkLimit.injEq,
                  LimitTarget.mount.injEq] at hmem
                exact ⟨ep, rfl, hmem.2.1.symm⟩

/-- A request entering `enter` checks at most one mounted sub-router rate-limit bucket: that under
the name of the sub-router whose endpoint it is routed to. -/
theorem enter_mounts (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (request : Request)
    {id' : ReqId} {name : String} {c : RateLimit.Table.Config} {k : String} {t n : Nat}
    (hmem : Effect.checkLimit id' (.mount name) c k t n ∈ (enter cfg s id request).2) :
    ∃ ep, (cfg.router.route (Router.prepareRequest request)).endpoint = some ep ∧
      ep.subRouter = name := by
  unfold enter at hmem
  cases htr : cfg.router.rateLimit with
  | none =>
    simp only [htr] at hmem
    exact afterTop_mounts cfg s id request hmem
  | some policy =>
    simp only [htr] at hmem
    cases hkey : policy.keyOf (request.resolveClient cfg.router.proxy) request with
    | none =>
      simp only [hkey] at hmem
      exact afterTop_mounts cfg s id request hmem
    | some key =>
      simp only [hkey, List.mem_singleton] at hmem
      cases hmem

/-- **Each sub-router's rate limit has its own bucket**: a request never checks the shared rate-limit
table of `name` unless it is routed to an endpoint of the sub-router of that name. So no request to
one sub-router is counted against another's limit, whatever their prefixes. -/
theorem enter_mounts_of_ne (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (request : Request)
    (name : String)
    (hne : ∀ ep, (cfg.router.route (Router.prepareRequest request)).endpoint = some ep →
      ep.subRouter ≠ name)
    {id' : ReqId} {c : RateLimit.Table.Config} {k : String} {t n : Nat} :
    Effect.checkLimit id' (.mount name) c k t n ∉ (enter cfg s id request).2 := by
  intro hmem
  obtain ⟨ep, hep, heq⟩ := enter_mounts cfg s id request hmem
  exact hne ep hep heq

end Lanes.Http.Serving
