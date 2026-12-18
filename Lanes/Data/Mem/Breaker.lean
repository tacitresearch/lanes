/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem

/-!
# A circuit breaker in process memory

A breaker in front of an outside service: before a call, ask it whether the call may go
(`Breaker.Op.admit`), and after, tell it whether the service answered (`Breaker.Op.report`).
`failures` failures in a row open it: no call goes for `open_ms`. Then one call may go to try
the service, and no other until it is told how that call ended, or `open_ms` passes again, when
another may try. A call that succeeds closes it.

It is process memory (`Mem`): each instance has its own breaker, and a restart closes it. That is
what a breaker is for: an instance that keeps calling a service that does not answer holds a
request for each call's whole deadline, and the breaker answers at once instead.

Proved (`Lanes/Data/Mem/BreakerSound.lean`): no call goes while it is open
(`Breaker.admit_shut`); the count of failures stays below `failures` (`Breaker.preserves_bounded`);
that many failures in a row open it (`Breaker.report_opens`); and a call goes when it is not open
(`Breaker.admit_open`).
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

/-- What a breaker holds. -/
inductive State where
  /-- Calls go; the last `failed` calls failed. -/
  | closed (failed : Nat)
  /-- No call goes before `until_ms`. -/
  | opened (until_ms : Nat)
  /-- One call went to try the service; no other goes before `until_ms`. -/
  | trying (until_ms : Nat)
  deriving DecidableEq, Repr, Hashable

/-- What a breaker is asked. -/
inductive Op : Type → Type where
  /-- Whether a call may go at `now_ms`. -/
  | admit (now_ms : Nat) : Op Bool
  /-- A call that went ended at `now_ms`: `ok` when the service answered it. -/
  | report (now_ms : Nat) (ok : Bool) : Op Unit

/-- Whether `s` lets no call go at `now_ms`. -/
def State.Shut : State → Nat → Prop
  | .closed _, _ => False
  | .opened until_ms, now_ms | .trying until_ms, now_ms => now_ms < until_ms

instance (s : State) (now_ms : Nat) : Decidable (s.Shut now_ms) := by
  cases s <;> unfold State.Shut <;> infer_instance

/-- The failures in a row that open a breaker of `cfg`. -/
def Config.threshold (cfg : Config) : Nat := max cfg.failures 1

/-- Answer `op` in state `s`. -/
def step (cfg : Config) {β : Type} (s : State) : Op β → β × State
  | .admit now_ms =>
    match s with
    | .closed n => (true, .closed n)
    | .opened until_ms | .trying until_ms =>
      if now_ms < until_ms then (false, s) else (true, .trying (now_ms + cfg.open_ms))
  | .report now_ms ok =>
    if ok then ((), .closed 0)
    else match s with
      | .closed n =>
        if n + 1 < cfg.threshold then ((), .closed (n + 1)) else ((), .opened (now_ms + cfg.open_ms))
      | .opened until_ms => ((), .opened until_ms)
      | .trying _ => ((), .opened (now_ms + cfg.open_ms))

end Breaker

/-- A circuit breaker of `cfg` as process memory, closed when its instance starts. -/
def breaker (cfg : Breaker.Config) : Mem Breaker.Op Breaker.State where
  init := .closed 0
  step := Breaker.step cfg

end Lanes.Mem
