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

open Lanes.Runtime (ReqId)

variable {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}

/-- A pull changes nothing the core holds, and is answered once: by a reply, by the live machine,
or by stepping its stream, whose step is answered by a reply (`step_stepped_one`). -/
theorem step_pull_one (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) (head : Request)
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
theorem step_stepped_one (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) (got : Stepped) :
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
theorem step_ended_drops (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) :
    (step cfg s (.stepped id .ended)).1.streams.contains id = false := by
  simp [step]

/-- A stream that ended is let go and finished. -/
theorem step_ended (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) :
    step cfg s (.stepped id .ended)
      = ({ s with streams := s.streams.erase id }, [.release id, .reply Response.finished]) := rfl

/-- A stream whose work off the core gave no part is let go and cut short. -/
theorem step_lost (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) :
    step cfg s (.stepped id .lost)
      = ({ s with streams := s.streams.erase id }, [.release id, .reply unpulled]) := rfl

/-- A stream no connection writes is held no more, and what runs for it is let go. -/
theorem step_closed_drops (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) :
    (step cfg s (.closed id)).1.streams.contains id = false := by
  simp only [step]
  split <;> simp_all

theorem step_closed_releases (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId)
    (held : s.streams.contains id = true) :
    step cfg s (.closed id) = ({ s with streams := s.streams.erase id }, [.release id]) := by
  simp [step, held]

/-- A request the gate cancelled runs no more, and what runs for it is let go. -/
theorem step_cancel_drops (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) :
    (step cfg s (.cancel id)).1.running.contains id = false := by
  simp only [step]
  split <;> simp_all

theorem step_cancel_releases (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId)
    (runs : s.running.contains id = true) :
    step cfg s (.cancel id) = ({ s with running := s.running.erase id }, [.release id]) := by
  simp [step, runs]

/-- An answer for a request that runs no more (cancelled, lost, or stopped) changes nothing. -/
theorem step_resumed_late (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId)
    (next : Program Q Cmd Ext E) (gone : s.running.contains id = false) :
    step cfg s (.resumed id next) = (s, []) := by
  simp [step, gone]

theorem step_lost_late (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) (why : Lost)
    (gone : s.running.contains id = false) :
    step cfg s (.lost id why) = (s, []) := by
  simp [step, gone]

/-- Work in IO that gave no answer is answered by why, once. -/
theorem step_lost_answers (cfg : Config Q Cmd Ext E) (s : State) (id : ReqId) (why : Lost)
    (runs : s.running.contains id = true) :
    step cfg s (.lost id why) =
      ({ s with running := s.running.erase id }, [.answer id why.response]) := by
  simp [step, runs]

/-- Stopping holds nothing, and lets go of every request that runs and every stream. -/
theorem step_stop (cfg : Config Q Cmd Ext E) (s : State) :
    (step cfg s .stop).1.running.isEmpty ∧ (step cfg s .stop).1.streams.isEmpty ∧
      (step cfg s .stop).2 = (s.running.keys ++ s.streams.keys).map .release := by
  simp [step]

/-- A program that answers whole leaves its request no more running, and answers it once. -/
theorem finish_response (s : State) (id : ReqId) (response : Response) :
    finish (Q := Q) (Cmd := Cmd) (E := E) (Ext := Ext) s id (.response response) =
      ({ s with running := s.running.erase id }, [.answer id response]) := rfl

/-- A program whose answer streams holds the stream before its head is answered, so the first
pull finds it. -/
theorem finish_streamPull (s : State) (id : ReqId) (status : Nat) (headers : List (String × String))
    (src : StreamSource Ext) :
    finish (Q := Q) (Cmd := Cmd) (E := E) s id (.streamPull status headers src) =
      ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
        [.hold id src, .answer id (Response.stream status headers)]) := rfl

end Lanes.Http.Serving
