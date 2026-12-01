/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

/-!
# When a listener's session is probed, and when it is taken as dead, as a pure function

A listener's session waits for notifications with nothing in flight, so a path that dies without
a reset says nothing. Each time the session has heard nothing for `quiet_ms`, it sends a probe,
and when the probe has gone unanswered for `answer_ms`, the session is dead and is closed.
Anything read from the socket is heard. The IO (`Lanes/Services/Postgres/IO/Listen.lean`) reads
the clock, sleeps, sends the probe and closes.

- A session is taken as dead only when a probe has gone unanswered for `answer_ms`
  (`Probe.wake_dead`).
- A probe is sent only after `quiet_ms` with nothing heard, and none while one is unanswered
  (`Probe.wake_ask`).
- A session that hears nothing from `heard_ms` on, woken when it asks, is dead at
  `max now (heard_ms + quiet_ms) + answer_ms` (`Probe.follow_quiet`).

`Tests/ListenProbe.lean` checks it against a path that answers in time or goes silent.
-/

@[expose] public section

namespace Lanes.Postgres.Listen

inductive Probe where
  | quiet (heard_ms : Nat)
  /-- A probe sent at `sent_ms` is unanswered. -/
  | asked (sent_ms : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Probe.Next where
  | sleep (ms : Nat)
  | ask
  | dead
  deriving DecidableEq, Repr

namespace Probe

def heard (now : Nat) (_ : Probe) : Probe := .quiet now

def wake (quiet_ms answer_ms now : Nat) : Probe → Probe × Next
  | .quiet heard_ms =>
    if heard_ms + quiet_ms ≤ now then (.asked now, .ask)
    else (.quiet heard_ms, .sleep (heard_ms + quiet_ms - now))
  | .asked sent_ms =>
    if sent_ms + answer_ms ≤ now then (.asked sent_ms, .dead)
    else (.asked sent_ms, .sleep (sent_ms + answer_ms - now))

/-- When a probe that hears nothing and is woken whenever it asks says the session is dead,
within `fuel` wakes. -/
def follow (quiet_ms answer_ms : Nat) : Nat → Probe → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, p, now =>
    match wake quiet_ms answer_ms now p with
    | (_, .dead) => some now
    | (p, .ask) => follow quiet_ms answer_ms fuel p now
    | (p, .sleep ms) => follow quiet_ms answer_ms fuel p (now + ms)

/-- The session is taken as dead only when a probe has gone unanswered for `answer_ms`. -/
theorem wake_dead {quiet_ms answer_ms now : Nat} {p : Probe} :
    (p.wake quiet_ms answer_ms now).2 = .dead ↔ ∃ sent_ms, p = .asked sent_ms ∧ sent_ms + answer_ms ≤ now := by
  cases p with
  | quiet h => simp only [wake]; split <;> simp
  | asked s => simp only [wake]; split <;> simp_all

/-- A probe is sent only after `quiet_ms` with nothing heard, never while one is unanswered. -/
theorem wake_ask {quiet_ms answer_ms now : Nat} {p : Probe}
    (h : (p.wake quiet_ms answer_ms now).2 = .ask) :
    ∃ heard_ms, p = .quiet heard_ms ∧ heard_ms + quiet_ms ≤ now
      ∧ (p.wake quiet_ms answer_ms now).1 = .asked now := by
  cases p with
  | quiet h' => simp only [wake] at h ⊢; split at h <;> simp_all
  | asked s => simp only [wake] at h; split at h <;> simp_all

/-- A sleep is never empty, and leaves the probe as it is. -/
theorem wake_sleep {quiet_ms answer_ms now ms : Nat} {p : Probe}
    (h : (p.wake quiet_ms answer_ms now).2 = .sleep ms) :
    0 < ms ∧ (p.wake quiet_ms answer_ms now).1 = p := by
  cases p with
  | quiet h' =>
    by_cases hc : h' + quiet_ms ≤ now
    · simp [wake, hc] at h
    · simp [wake, hc] at h ⊢; omega
  | asked s =>
    by_cases hc : s + answer_ms ≤ now
    · simp [wake, hc] at h
    · simp [wake, hc] at h ⊢; omega

/-- A probe unanswered since `sent_ms` is dead at `max now (sent_ms + answer_ms)`. -/
theorem follow_asked (quiet_ms answer_ms sent_ms now fuel : Nat) :
    follow quiet_ms answer_ms (fuel + 2) (.asked sent_ms) now
      = some (max now (sent_ms + answer_ms)) := by
  by_cases h : sent_ms + answer_ms ≤ now
  · simp [follow, wake, h]
  · have h' : sent_ms + answer_ms ≤ now + (sent_ms + answer_ms - now) := by omega
    simp [follow, wake, h, h']
    omega

theorem follow_ask {quiet_ms answer_ms heard_ms now fuel : Nat} (h : heard_ms + quiet_ms ≤ now) :
    follow quiet_ms answer_ms (fuel + 1) (.quiet heard_ms) now
      = follow quiet_ms answer_ms fuel (.asked now) now := by
  simp only [follow, wake, h, ite_true]

theorem follow_sleep {quiet_ms answer_ms heard_ms now fuel : Nat} (h : ¬heard_ms + quiet_ms ≤ now) :
    follow quiet_ms answer_ms (fuel + 1) (.quiet heard_ms) now
      = follow quiet_ms answer_ms fuel (.quiet heard_ms) (heard_ms + quiet_ms) := by
  have e : now + (heard_ms + quiet_ms - now) = heard_ms + quiet_ms := by omega
  simp only [follow, wake, h, ite_false, e]

/-- A session that hears nothing from `heard_ms` on is dead at
`max now (heard_ms + quiet_ms) + answer_ms`: within `quiet_ms + answer_ms` of the last it heard,
when it is woken by then. -/
theorem follow_quiet (quiet_ms answer_ms heard_ms now : Nat) :
    follow quiet_ms answer_ms 4 (.quiet heard_ms) now
      = some (max now (heard_ms + quiet_ms) + answer_ms) := by
  by_cases h : heard_ms + quiet_ms ≤ now
  · rw [follow_ask h, follow_asked quiet_ms answer_ms now now 1]
    congr 1; omega
  · rw [follow_sleep h, follow_ask (Nat.le_refl _), follow_asked quiet_ms answer_ms _ _ 0]
    congr 1; omega

end Probe

end Lanes.Postgres.Listen
