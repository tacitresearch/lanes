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

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}

/-- A pull changes nothing the core holds, and is answered once: by a reply, by the live machine,
or by stepping its stream, whose step is answered by a reply (`step_stepped_one`). -/
theorem step_pull_one (cfg : Config S E Cmd C A) (s : State) (id : ReqId) (head : Request)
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
theorem step_stepped_one (cfg : Config S E Cmd C A) (s : State) (id : ReqId) (got : Stepped) :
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
theorem step_ended_drops (cfg : Config S E Cmd C A) (s : State) (id : ReqId) :
    (step cfg s (.stepped id .ended)).1.streams.contains id = false := by
  simp [step]

/-- A stream that ended is let go and finished. -/
theorem step_ended (cfg : Config S E Cmd C A) (s : State) (id : ReqId) :
    step cfg s (.stepped id .ended)
      = ({ s with streams := s.streams.erase id }, [.release id, .reply .finish]) := rfl

/-- A stream whose work off the core gave no part is let go and cut short. -/
theorem step_lost (cfg : Config S E Cmd C A) (s : State) (id : ReqId) :
    step cfg s (.stepped id .lost)
      = ({ s with streams := s.streams.erase id }, [.release id, .reply .cut]) := rfl

/-- Work off the core returning for a pulled stream waiting on it marks the stream ready and wakes
its connection. -/
theorem step_worked (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (waiting : s.streams[id]? = some (.pulled true)) :
    step cfg s (.worked id) =
      ({ s with streams := s.streams.insert id (.pulled false) }, [.wake id]) := by
  simp [step, waiting]

/-- A stream no connection writes is held no more, and what runs for it is let go. -/
theorem step_closed_drops (cfg : Config S E Cmd C A) (s : State) (id : ReqId) :
    (step cfg s (.closed id)).1.streams.contains id = false := by
  simp only [step]
  split <;> simp_all

theorem step_closed_releases (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (held : s.streams.contains id = true) :
    step cfg s (.closed id) = ({ s with streams := s.streams.erase id }, [.release id]) := by
  simp [step, held]

/-- A request the gate cancelled runs no more, and what runs for it is let go. -/
theorem step_cancel_drops (cfg : Config S E Cmd C A) (s : State) (id : ReqId) :
    (step cfg s (.cancel id)).1.running.contains id = false := by
  simp only [step]
  split <;> simp_all

theorem step_cancel_releases (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (runs : s.running.contains id = true) :
    step cfg s (.cancel id) = ({ s with running := s.running.erase id }, [.release id]) := by
  simp [step, runs]

/-- An answer for a request that runs no more (cancelled, lost, or stopped) changes nothing. -/
theorem step_resumed_late (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (next : Serving.RouteM S E Cmd C A) (gone : s.running.contains id = false) :
    step cfg s (.resumed id next) = (s, []) := by
  simp [step, gone]

theorem step_lost_late (cfg : Config S E Cmd C A) (s : State) (id : ReqId) (why : Lost)
    (gone : s.running.contains id = false) :
    step cfg s (.lost id why) = (s, []) := by
  simp [step, gone]

/-- Work in IO that gave no answer is answered by why, once. -/
theorem step_lost_answers (cfg : Config S E Cmd C A) (s : State) (id : ReqId) (why : Lost)
    (runs : s.running.contains id = true) :
    step cfg s (.lost id why) =
      ({ s with running := s.running.erase id }, [.answer id why.response]) := by
  simp [step, runs]

/-- A live subscription answer for a request still running answers it once with the router's CORS
headers and drops it from `running`. -/
theorem step_subscribed (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (response : Response) {request : Request} {kind : String}
    (runs : s.running[id]? = some (request, kind)) :
    step cfg s (.subscribed id response) =
      ({ s with running := s.running.erase id },
        [.answer id (Cors.applyOpt cfg.router.cors request response)]) := by
  simp [step, runs]

/-- The top-level router rate limit runs before `/_lanes/live`, `Router.prepareRequest`, and route
dispatch alike, answering with `429` (plus top-level CORS headers) and leaving `running` and
`streams` untouched. -/
theorem enter_topRateLimit_refuses (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (request : Request) {policy : RateLimitPolicy} {response : Response}
    {table : RateLimit.Table String}
    (hrl : cfg.router.rateLimit = some policy)
    (hlim : limited cfg policy s.top request = (some response, table)) :
    enter cfg s id request =
      ({ s with top := table }, [.answer id (Cors.applyOpt cfg.router.cors request response)]) := by
  simp [enter, hrl, hlim]

/-- A mounted sub-router's rate-limit refusal in `enter` applies both the sub-router's CORS headers
and the top-level router's CORS headers on the prepared request, keyed under `ep.subRouter`. -/
theorem enter_subRateLimit_cors (cfg : Config S E Cmd C A) (s : State) (id : ReqId)
    (request : Request) {ep : MountedEndpoint S E Cmd C A} {policy : RateLimitPolicy}
    {response : Response} {table : RateLimit.Table String}
    (hnotSub : (cfg.live && Live.isSubRequest request) = false)
    (hnotStream : (cfg.live && request.method == .get && request.path == Live.streamPath) = false)
    (hnotLivePre : (if cfg.live && request.method == .options && request.path == Live.streamPath then
      cfg.router.cors.bind (·.preflight? request) else none) = none)
    (hnotScript : (if cfg.live then cfg.script request else none) = none)
    (htop : match cfg.router.rateLimit with
      | some p => (limited cfg p s.top request).1 = none
      | none => True)
    (hep : (cfg.router.route (Router.prepareRequest request)).endpoint = some ep)
    (hrl : ep.rateLimit = some policy)
    (hlim : limited cfg policy (s.mounts[ep.subRouter]?.getD {}) (Router.prepareRequest request) =
      (some response, table)) :
    (enter cfg s id request).2 =
      [.answer id (Cors.applyOpt cfg.router.cors (Router.prepareRequest request)
        (Cors.applyOpt ep.cors (Router.prepareRequest request) response))] ∧
    (enter cfg s id request).1.mounts = s.mounts.insert ep.subRouter table := by
  unfold enter
  cases htr : cfg.router.rateLimit with
  | none =>
    dsimp only
    simp only [hnotSub, Bool.false_eq_true, ↓reduceIte, hnotStream, hnotLivePre, hnotScript]
    simp [hep, hrl, hlim]
  | some topPol =>
    rw [htr] at htop
    dsimp only at htop
    cases htl : limited cfg topPol s.top request with
    | mk topResp topTab =>
      rw [htl] at htop
      dsimp only at htop
      subst htop
      dsimp only [htl]
      simp only [htl, hnotSub, Bool.false_eq_true, ↓reduceIte, hnotStream, hnotLivePre, hnotScript]
      simp [hep, hrl, hlim]

/-- Stopping holds nothing, and lets go of every request that runs and every stream. -/
theorem step_stop (cfg : Config S E Cmd C A) (s : State) :
    (step cfg s .stop).1.running.isEmpty ∧ (step cfg s .stop).1.streams.isEmpty ∧
      (step cfg s .stop).2 = (s.running.keys ++ s.streams.keys).map .release := by
  simp [step]

/-- A program that answers whole leaves its request no more running, and answers it once. -/
theorem finish_response (s : State) (id : ReqId) (response : Response) :
    finish (S := S) (E := E) (Cmd := Cmd) (C := C) (A := A) s id (.response response) =
      ({ s with running := s.running.erase id }, [.answer id response]) := rfl

/-- A program whose answer streams holds the stream before its head is answered, so the first
pull finds it. -/
theorem finish_streamPull (s : State) (id : ReqId) (status : Nat) (headers : List (String × String))
    (src : StreamSource C A) :
    finish (S := S) (E := E) (Cmd := Cmd) s id (.streamPull status headers src) =
      ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
        [.hold id src, .answer id (Response.stream status headers)]) := rfl

/-- Ending a request's program changes no rate-limit bucket. -/
theorem finish_mounts (s : State) (id : ReqId) (result : RouteResult S E Cmd C A) :
    (finish s id result).1.mounts = s.mounts := by
  cases result <;> rfl

/-- A step of a request's program changes no rate-limit bucket. -/
theorem run_mounts (watches : Bool) (s : State) (id : ReqId) (p : Serving.RouteM S E Cmd C A) :
    (run watches s id p).1.mounts = s.mounts := by
  fun_induction run watches s id p <;> first | rfl | assumption | (rw [finish_mounts])

/-- A request changes at most one rate-limit bucket: that under the name of the sub-router whose
endpoint it is routed to. -/
theorem enter_mounts (cfg : Config S E Cmd C A) (s : State) (id : ReqId) (request : Request) :
    (enter cfg s id request).1.mounts = s.mounts ∨
      ∃ ep table, (cfg.router.route (Router.prepareRequest request)).endpoint = some ep ∧
        (enter cfg s id request).1.mounts = s.mounts.insert ep.subRouter table := by
  unfold enter
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · cases hep : (cfg.router.route (Router.prepareRequest request)).endpoint with
            | none =>
              left
              simp only
              split <;> first | rfl | (rw [run_mounts])
            | some ep =>
              cases hrl : ep.rateLimit with
              | none =>
                left
                simp only [hrl]
                split <;> first | rfl | (rw [run_mounts])
              | some policy =>
                refine .inr ⟨ep, (limited cfg policy (s.mounts[ep.subRouter]?.getD {})
                  (Router.prepareRequest request)).2, rfl, ?_⟩
                simp only [hrl]
                split <;> first | rfl | (rw [run_mounts])

/-- **Each sub-router's rate limit has its own bucket**: a request leaves the bucket under `name`
as it was, unless it is routed to an endpoint of the sub-router of that name. So no request to
one sub-router is counted against another's limit, whatever their prefixes. -/
theorem enter_mounts_of_ne (cfg : Config S E Cmd C A) (s : State) (id : ReqId) (request : Request)
    (name : String)
    (hne : ∀ ep, (cfg.router.route (Router.prepareRequest request)).endpoint = some ep →
      ep.subRouter ≠ name) :
    (enter cfg s id request).1.mounts[name]? = s.mounts[name]? := by
  rcases enter_mounts cfg s id request with h | ⟨ep, table, hep, h⟩
  · rw [h]
  · rw [h, Std.HashMap.getElem?_insert]
    simp [hne ep hep]

end Lanes.Http.Serving
