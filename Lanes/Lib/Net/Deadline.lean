/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

/-!
# The deadline of a connection's request, as a pure function

A connection that has one request in flight at a time gives each a deadline, and one watcher
sleeps towards it. This file decides when a request is due, whether a watcher must be started,
how long the watcher sleeps, and when it closes the connection or leaves. The IO
(`Lanes/Lib/Net/IO/Deadline.lean`) keeps the `Watch` in a reference, reads the clock, sleeps and
closes.

- A request started at `now` is due at `now + timeout_ms` (`Watch.start_due`).
- A request in flight has a watcher (`Watch.Watched`, kept by `start`, `finish` and `wake`).
- The watcher sleeps exactly to the deadline of the request in flight (`Watch.wake_sleep`). A
  connection has one `timeout_ms`, so the watcher wakes no later than the deadline of any
  request started while it slept.
- It closes the connection only when a request is in flight past its deadline
  (`Watch.wake_close`), and the connection then takes no other request (`Watch.start_late`).
- It leaves when it finds no request in flight, so a connection nobody uses keeps no watcher.

`LanesTests/Deadline.lean` checks it against a clock and a watcher that wakes when its sleep ends: no
request is in flight past its deadline.
-/

@[expose] public section

namespace Lanes.Deadline

inductive Watch where
  /-- No request is in flight. -/
  | idle (watched : Bool)
  | busy (due_ms : Nat) (watched : Bool)
  /-- A request passed its deadline, and the connection is closed. -/
  | late
  deriving DecidableEq, Repr, Hashable

instance : Inhabited Watch := ⟨.idle false⟩

inductive Start where
  /-- The request may be sent, and a watcher is to be started if `watcher`. -/
  | go (watcher : Bool)
  | late
  deriving DecidableEq, Repr

inductive Wake where
  | sleep (ms : Nat)
  | close
  | leave
  deriving DecidableEq, Repr

namespace Watch

def start (now timeout_ms : Nat) : Watch → Watch × Start
  | .idle watched | .busy _ watched => (.busy (now + timeout_ms) true, .go (!watched))
  | .late => (.late, .late)

/-- The request in flight is answered; whether its deadline had passed. -/
def finish : Watch → Watch × Bool
  | .busy _ watched => (.idle watched, false)
  | .idle watched => (.idle watched, false)
  | .late => (.late, true)

/-- The watcher is awake at `now`. -/
def wake (now : Nat) : Watch → Watch × Wake
  | .idle _ => (.idle false, .leave)
  | .busy due_ms watched =>
    if due_ms ≤ now then (.late, .close) else (.busy due_ms watched, .sleep (due_ms - now))
  | .late => (.late, .leave)

/-- A request in flight has a watcher. -/
def Watched : Watch → Prop
  | .busy _ watched => watched = true
  | _ => True

theorem start_due {now timeout_ms : Nat} {w : Watch} {watcher : Bool}
    (h : (w.start now timeout_ms).2 = .go watcher) :
    (w.start now timeout_ms).1 = .busy (now + timeout_ms) true := by
  cases w <;> simp_all [start]

/-- A watcher is asked for exactly when there is none. -/
theorem start_watcher {now timeout_ms : Nat} {w : Watch} {watcher : Bool}
    (h : (w.start now timeout_ms).2 = .go watcher) :
    (w = .idle (!watcher)) ∨ ∃ due_ms, w = .busy due_ms (!watcher) := by
  cases w <;> simp_all [start] <;> subst h <;> simp

theorem start_late {now timeout_ms : Nat} {w : Watch} :
    (w.start now timeout_ms).2 = .late ↔ w = .late := by
  cases w <;> simp [start]

theorem start_watched (now timeout_ms : Nat) (w : Watch) : (w.start now timeout_ms).1.Watched := by
  cases w <;> simp [start, Watched]

theorem finish_watched (w : Watch) : w.finish.1.Watched := by
  cases w <;> simp [finish, Watched]

theorem wake_watched {w : Watch} (now : Nat) (h : w.Watched) : (w.wake now).1.Watched := by
  cases w with
  | busy due_ms watched => simp only [wake]; split <;> simp_all [Watched]
  | _ => simp [wake, Watched]

/-- The watcher closes the connection only when a request is in flight past its deadline. -/
theorem wake_close {now : Nat} {w : Watch} (h : (w.wake now).2 = .close) :
    (∃ due_ms watched, w = .busy due_ms watched ∧ due_ms ≤ now) ∧ (w.wake now).1 = .late := by
  cases w <;> simp_all [wake]
  split at h <;> simp_all

/-- The watcher sleeps to the deadline of the request in flight, and only while one is. -/
theorem wake_sleep {now ms : Nat} {w : Watch} (h : (w.wake now).2 = .sleep ms) :
    ∃ watched, w = .busy (now + ms) watched ∧ 0 < ms ∧ (w.wake now).1 = w := by
  cases w with
  | busy due_ms watched =>
    by_cases hlt : due_ms ≤ now
    · simp [wake, hlt] at h
    · have hms : due_ms - now = ms := by simpa [wake, hlt] using h
      refine ⟨watched, ?_, by omega, by simp [wake, hlt]⟩
      congr 1
      omega
  | _ => simp [wake] at h

/-- The watcher leaves only when no request is in flight, or the connection is closed, and is
then counted as gone. -/
theorem wake_leave {now : Nat} {w : Watch} (h : (w.wake now).2 = .leave) :
    (∃ watched, w = .idle watched ∧ (w.wake now).1 = .idle false) ∨ w = .late := by
  cases w <;> simp_all [wake]
  split at h <;> simp_all

end Watch

end Lanes.Deadline
