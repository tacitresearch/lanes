/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem

/-!
# A circuit breaker in process memory

A breaker in front of an outside service: before a call, ask it whether the call may go
(`Breaker.Op.allow`), which answers with a ticket when it may, and after, tell it with that ticket
whether the service answered (`Breaker.Op.report`, with a `Breaker.Outcome`). `failures` calls in a
row that the service does not answer open it: no call goes for `open_ms`. Then one call may go to
try the service, and no other until it is told how that call ended, or `open_ms` passes again, when
another may try. A call the service answers closes it.

A ticket names the round the call went in, and the breaker starts a new round each time it opens
and each time a call goes to try the service: a report with a ticket of an earlier round changes
nothing. So a call that went before the breaker opened, and is answered late, neither closes it
nor counts against it, and only the call trying the service ends the try.

It is process memory (`Mem`): each instance has its own breaker, and a restart closes it. That is
what a breaker is for: an instance that keeps calling a service that does not answer holds a
request for each call's whole deadline, and the breaker answers at once instead.

Proved (`Lanes/Data/Mem/BreakerSound.lean`): no call goes while it is open
(`Breaker.allow_blocked`); a call goes when it is not (`Breaker.allow_ready`); the count of failures
stays below `failures` (`Breaker.preserves_bounded`); that many failures in a row open it
(`Breaker.report_opens`); and a report of an earlier round changes nothing
(`Breaker.report_stale`).
-/

@[expose] public section

namespace Lanes.Mem

namespace Breaker

/-- When a breaker opens, and for how long. -/
structure Config where
  /-- Failures in a row that open it: at least one (0 is read as 1). -/
  failures : Nat
  /-- How long it stays open, and how long a call trying the service holds it. -/
  open_ms : Nat
  deriving DecidableEq, Repr

/-- Whether calls go. -/
inductive Phase where
  /-- Calls go; the last `failed` calls failed. -/
  | closed (failed : Nat)
  /-- No call goes before `until_ms`. -/
  | opened (until_ms : Nat)
  /-- One call went to try the service; no other goes before `until_ms`. -/
  | trying (until_ms : Nat)
  deriving DecidableEq, Repr, Hashable

/-- What a breaker holds: its phase, and its round, which it starts again each time it opens and
each time a call goes to try the service. -/
structure State where
  round : Nat
  phase : Phase
  deriving DecidableEq, Repr, Hashable

/-- What a call that may go is given, to report how it ended: the round it went in. -/
structure Ticket where
  round : Nat
  deriving DecidableEq, Repr, Hashable

/-- The ticket of a call that goes in state `s`. -/
def State.ticket (s : State) : Ticket := ⟨s.round⟩

/-- How a call the breaker let go ended. -/
inductive Outcome where
  /-- The service answered it, whatever it answered: a refusal is an answer. -/
  | answered
  /-- The service gave no answer by the call's deadline. -/
  | unanswered
  deriving DecidableEq, Repr, Hashable

/-- What a breaker is asked. -/
inductive Op : Type → Type where
  /-- Whether a call may go at `now_ms`: its ticket when it may. -/
  | allow (now_ms : Nat) : Op (Option Ticket)
  /-- The call given `ticket` ended at `now_ms`, with `outcome`. -/
  | report (ticket : Ticket) (now_ms : Nat) (outcome : Outcome) : Op Unit

/-- Whether `s` lets no call go at `now_ms`. -/
def State.Blocked (s : State) (now_ms : Nat) : Prop :=
  match s.phase with
  | .closed _ => False
  | .opened until_ms | .trying until_ms => now_ms < until_ms

instance (s : State) (now_ms : Nat) : Decidable (s.Blocked now_ms) := by
  unfold State.Blocked; split <;> infer_instance

/-- The failures in a row that open a breaker of `cfg`. -/
def Config.threshold (cfg : Config) : Nat := max cfg.failures 1

/-- Answer `op` in state `s`. -/
def step (cfg : Config) {β : Type} (s : State) : Op β → β × State
  | .allow now_ms =>
    match s.phase with
    | .closed _ => (some s.ticket, s)
    | .opened until_ms | .trying until_ms =>
      if now_ms < until_ms then (Option.none, s)
      else (some ⟨s.round + 1⟩, ⟨s.round + 1, .trying (now_ms + cfg.open_ms)⟩)
  | .report ticket now_ms outcome =>
    if ticket ≠ s.ticket then ((), s)
    else match s.phase, outcome with
      | .closed _, .answered | .trying _, .answered => ((), { s with phase := .closed 0 })
      | .closed n, .unanswered =>
        if n + 1 < cfg.threshold then ((), { s with phase := .closed (n + 1) })
        else ((), ⟨s.round + 1, .opened (now_ms + cfg.open_ms)⟩)
      | .trying _, .unanswered => ((), ⟨s.round + 1, .opened (now_ms + cfg.open_ms)⟩)
      | .opened _, _ => ((), s)

end Breaker

/-- A circuit breaker of `cfg` as process memory, closed when its instance starts. -/
def breaker (cfg : Breaker.Config) : Mem Breaker.Op Breaker.State where
  init := ⟨0, .closed 0⟩
  step := Breaker.step cfg

namespace Breaker

/-- The count of failures stays below the threshold. -/
def Bounded (cfg : Config) (s : State) : Prop :=
  match s.phase with
  | .closed n => n < cfg.threshold
  | .opened _ | .trying _ => True

theorem threshold_pos (cfg : Config) : 0 < cfg.threshold :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)

/-- **The breaker's count of failures stays below its threshold**, in every state it reaches: the
proof `Mem.keep` takes for a breaker, here beside it so an application's executable code can give
it. -/
theorem preserves_bounded {cfg : Config} : (breaker cfg).Preserves (Bounded cfg) where
  init := threshold_pos cfg
  step s op hs := by
    rcases s with ⟨r, p⟩
    cases op with
    | allow now_ms =>
      cases p with
      | closed n => exact hs
      | opened u | trying u => by_cases h : now_ms < u <;> simp [breaker, step, h, Bounded]
    | report t now_ms outcome =>
      by_cases ht : t = ⟨r⟩
      · subst ht
        cases p <;> cases outcome
        case closed.unanswered n =>
          by_cases h : n + 1 < cfg.threshold <;> simp [breaker, step, State.ticket, h, Bounded]
        all_goals simp [breaker, step, State.ticket, Bounded, threshold_pos]
      · simpa [breaker, step, State.ticket, ht] using hs

end Breaker

end Lanes.Mem
