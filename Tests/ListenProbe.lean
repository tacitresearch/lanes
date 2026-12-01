/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Postgres.Probe
import Lanes.Check.Search

/-!
A listener's probe (`Lanes/Services/Postgres/Probe.lean`) against a path that does what it may:
while it lives it answers each probe before `answer_ms` and brings notifications at any moment,
and at any moment it dies and brings nothing more. The clock moves a millisecond at a time, and
the listener wakes when its sleep ends and after each thing it hears, as the IO's loop does
(`Lanes/Services/Postgres/IO/Listen.lean`). The search checks that a live path is never taken
as dead and that a dead one is taken as dead within `quiet_ms + answer_ms` of the last thing
heard (rule 5.1), beside the proofs (`Listen.Probe.wake_dead`, `Listen.Probe.follow_quiet`).
-/

namespace Tests.ListenProbe

open Lanes Lanes.Check Lanes.Postgres.Listen

def quiet_ms : Nat := 2

def answer_ms : Nat := 3

def horizon_ms : Nat := 12

structure World where
  now : Nat := 0
  probe : Probe := .quiet 0
  wakeAt : Nat := 0
  /-- When each unanswered probe was sent. -/
  unanswered : List Nat := []
  heardAt : Nat := 0
  alive : Bool := true
  closed : Bool := false
  answered : Bool := false
  /-- A notification came while a probe was unanswered. -/
  between : Bool := false
  deriving DecidableEq, Hashable

def hear (w : World) : World :=
  { w with probe := w.probe.heard w.now, heardAt := w.now, wakeAt := w.now }

def wake (w : World) : World :=
  match w.probe.wake quiet_ms answer_ms w.now with
  | (probe, .sleep ms) => { w with probe, wakeAt := w.now + ms }
  | (probe, .ask) => { w with probe, unanswered := w.unanswered ++ [w.now] }
  | (probe, .dead) => { w with probe, closed := true }

/-- A live path answers a probe before `answer_ms`, so the clock waits for an answer due now. -/
def answerDue (w : World) : Bool :=
  w.alive && w.unanswered.any (w.now + 1 ≥ · + answer_ms)

def next (w : World) : List (String × World) :=
  if w.closed then [] else
  let due := w.wakeAt ≤ w.now
  (if due then [("the listener wakes", wake w)] else [])
    ++ (if !due && !answerDue w && w.now < horizon_ms then
          [("a millisecond passes", { w with now := w.now + 1 })] else [])
    ++ (if w.alive && !w.unanswered.isEmpty then
          [("the oldest probe is answered",
            hear { w with unanswered := w.unanswered.drop 1, answered := true })] else [])
    ++ (if w.alive then
          [("a notification comes", hear { w with between := w.between || !w.unanswered.isEmpty }),
           ("the path dies", { w with alive := false })] else [])

def model : Model World String where
  init := [{}]
  next := next

def properties : List (Property World) :=
  [ .always "a live path is never taken as dead" fun w => !w.closed || !w.alive,
    .always "a dead path is taken as dead within quiet_ms + answer_ms of the last thing heard"
      fun w => w.closed || w.alive || w.now ≤ w.heardAt + quiet_ms + answer_ms,
    .sometimes "a dead path is taken as dead" (·.closed),
    .sometimes "a probe is answered, and a later one sent" fun w =>
      w.answered && !w.unanswered.isEmpty,
    .sometimes "a notification comes while a probe is unanswered" (·.between) ]

@[never_extract] def report := search model properties {} id

def checks : IO (List (String × Bool)) := do
  let r := report
  return [("listen probe: a live path is never taken as dead, and a dead one is within "
      ++ "quiet_ms + answer_ms", r.complete && r.ok)]

end Tests.ListenProbe
