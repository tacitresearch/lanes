/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Kernel

/-!
A slot's decisions, as pure functions over one actor's slot: its state, its mailbox and whether
it is idle, queued or running. A core of `Lanes/Runtime/IO/Cores.lean` keeps each of its actors'
slots and calls these; `Lanes.Runtime.CoresSound` proves that every run of the cores' model,
which applies them, is a run of the semantics.

A step is taken in three parts: `take` the next item and the state out of the slot, `Job.run`
the step on them, and `put` the result back. A push to the mailbox meanwhile commutes with both
(`Sched.Slot.take_push`, `Sched.Slot.put_push`).
-/
@[expose] public section

namespace Lanes.Sched

variable {σ : Signature}

/-- SplitMix64 (Steele, Lea and Flood, 2014): the next state of a generator, and its output. -/
def splitMix (x : UInt64) : UInt64 × UInt64 :=
  let x := x + 0x9E3779B97F4A7C15
  let z := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (x, z ^^^ (z >>> 31))

/-- What waits in an actor's mailbox: a message, from an actor or from outside, or one of its
timers that went off. -/
inductive Item (σ : Signature) (i : σ.Id) where
  | msg (src : Option σ.Id) (m : σ.Msg i)
  | timer (m : σ.Msg i) (due : Kernel.Due)

def Item.isInput {i : σ.Id} : Item σ i → Bool
  | .msg none _ => true
  | _ => false

inductive Status where
  | idle
  /-- Ready: its core will take it. -/
  | queued
  /-- Held by its core, which steps it. -/
  | running
  deriving DecidableEq, Repr

/-- One actor, as the scheduler keeps it. -/
structure Slot (sys : System σ) (i : σ.Id) where
  cell : Kernel.Cell sys i
  mail : Fifo (Item σ i) := {}
  status : Status := .idle
  /-- Tells apart two timers of this actor due at the same time. -/
  nextToken : Nat := 0

/-- What a step does: handle a message, start the actor, or handle a timer. -/
inductive Work (σ : Signature) (i : σ.Id) where
  | deliver (src : Option σ.Id) (m : σ.Msg i)
  | start
  | timeout (m : σ.Msg i)

structure Job (sys : System σ) (i : σ.Id) where
  work : Work σ i
  state : sys.State i

inductive Taken (sys : System σ) (i : σ.Id) where
  | empty
  /-- A timer that was cancelled or armed again since it went off: dropped. -/
  | stale
  | job (j : Job sys i)

/-- What a step leaves for its core to do: messages to push to other actors' mailboxes,
outputs to hand over, timers to put on the agenda, and the items of the mailbox it dropped
when the actor stopped. -/
structure Commit (σ : Signature) (i : σ.Id) where
  sends : List (Envelope σ) := []
  outputs : List σ.Out := []
  armed : List (σ.Msg i × Kernel.Due) := []
  dropped : Nat := 0
  /-- How many of those were inputs. -/
  droppedInputs : Nat := 0

/-- The commit with its lists the other way round. -/
def Commit.reverse {i : σ.Id} (c : Commit σ i) : Commit σ i :=
  { c with sends := c.sends.reverse, outputs := c.outputs.reverse, armed := c.armed.reverse }

namespace Work

def event {i : σ.Id} : Work σ i → Event σ
  | .deliver src m => .deliver ⟨src, i, m⟩
  | .start => .start i
  | .timeout m => .timeout i m

/-- Whether the item was taken off the mailbox: a start leaves the message that caused it. -/
def consumes {i : σ.Id} : Work σ i → Bool
  | .start => false
  | _ => true

/-- Whether the item was an input, whose place in the inbox's bound is then free. -/
def input {i : σ.Id} : Work σ i → Bool
  | .deliver none _ => true
  | _ => false

end Work

/-- The step, told the moment `t` the runtime read and who sent the message. -/
def Job.run {sys : System σ} {i : σ.Id} (j : Job sys i) (t : Moment) :
    sys.State i × List (Effect σ i) :=
  match j.work with
  | .deliver src m => (sys.actor i).stepAt { toMoment := t, src := .ofSrc src } j.state m
  | .timeout m => (sys.actor i).stepAt { toMoment := t, src := .timer } j.state m
  | .start => (sys.actor i).recoverAt t j.state

/-- Arm the timer for `msg` at `due`, replacing the one for `msg` if it is pending. -/
def arm {α β : Type} [DecidableEq α] (timers : List (α × β)) (msg : α) (due : β) :
    List (α × β) :=
  if timers.any (·.1 = msg) then timers.map fun t => if t.1 = msg then (msg, due) else t
  else timers ++ [(msg, due)]

namespace Slot

variable {sys : System σ} {i : σ.Id}

def fresh (sys : System σ) (i : σ.Id) : Slot sys i :=
  { cell := { state := (sys.actor i).init } }

/-- Put `x` in the mailbox. `true`: the actor was idle and is now queued, so the caller puts it
on its core's list of ready actors. -/
def push (x : Item σ i) (s : Slot sys i) : Bool × Slot sys i :=
  if s.status = .idle then (true, { s with mail := s.mail.push x, status := .queued })
  else (false, { s with mail := s.mail.push x })

/-- The core that took the actor off its ready list holds it, if it was queued. An actor is on
the list at most once while it is queued, but a stale entry is harmless: `false`, and the core
drops it. -/
def begin (s : Slot sys i) : Bool × Slot sys i :=
  if s.status = .queued then (true, { s with status := .running }) else (false, s)

/-- The core lets go of the actor. `true`: mail is waiting, so it is queued again and the
caller puts it on the ready list. -/
def release (s : Slot sys i) : Bool × Slot sys i :=
  if s.mail.isEmpty then (false, { s with status := .idle })
  else (true, { s with status := .queued })

/-- The next item and the state, taken out of the slot so that the step updates the state in
place. A message to an actor that is down starts it and stays queued, as in the kernel
(`Kernel.run1`); a timer counts only if it is still pending (`Kernel.fire`). -/
def take (s : Slot sys i) : Taken sys i × Slot sys i :=
  match s.mail.pop? with
  | none => (.empty, s)
  | some (.msg src m, rest) =>
    if s.cell.up then
      (.job ⟨.deliver src m, s.cell.state⟩,
        { s with mail := rest, cell := { s.cell with state := (sys.actor i).init } })
    else
      (.job ⟨.start, s.cell.state⟩,
        { s with cell := { s.cell with state := (sys.actor i).init, up := true } })
  | some (.timer m due, rest) =>
    if s.cell.up && s.cell.timers.contains (m, due) then
      (.job ⟨.timeout m, s.cell.state⟩,
        { s with mail := rest,
                 cell := { s.cell with state := (sys.actor i).init,
                                       timers := s.cell.timers.eraseP (·.1 = m) } })
    else (.stale, { s with mail := rest })

def perform (now_ms : Nat) : Slot sys i × Commit σ i → Effect σ i → Slot sys i × Commit σ i
  | (s, c), .send to msg => (s, { c with sends := c.sends ++ [⟨some i, to, msg⟩] })
  | (s, c), .emit out => (s, { c with outputs := c.outputs ++ [out] })
  | (s, c), .after delay_ms msg =>
    let due : Kernel.Due := ⟨now_ms + delay_ms, s.nextToken⟩
    ({ s with nextToken := s.nextToken + 1, cell := { s.cell with timers := arm s.cell.timers msg due } },
      { c with armed := c.armed ++ [(msg, due)] })
  | (s, c), .cancel msg =>
    ({ s with cell := { s.cell with timers := s.cell.timers.eraseP (·.1 = msg) } }, c)
  | (s, c), .stop => (s, c)

/-- `perform` with the commit's lists newest first, so that an effect costs the same however many
came before it. `put` turns them round once, at the end (`Sched.Slot.put_eq`). -/
def performRev (now_ms : Nat) : Slot sys i × Commit σ i → Effect σ i → Slot sys i × Commit σ i
  | (s, c), .send to msg => (s, { c with sends := ⟨some i, to, msg⟩ :: c.sends })
  | (s, c), .emit out => (s, { c with outputs := out :: c.outputs })
  | (s, c), .after delay_ms msg =>
    let due : Kernel.Due := ⟨now_ms + delay_ms, s.nextToken⟩
    ({ s with nextToken := s.nextToken + 1, cell := { s.cell with timers := arm s.cell.timers msg due } },
      { c with armed := (msg, due) :: c.armed })
  | (s, c), .cancel msg =>
    ({ s with cell := { s.cell with timers := s.cell.timers.eraseP (·.1 = msg) } }, c)
  | (s, c), .stop => (s, c)

/-- Take the actor down: it loses its timers and its mailbox, and what it sent itself. -/
def down (s : Slot sys i) (c : Commit σ i) : Slot sys i × Commit σ i :=
  ({ s with mail := {}, cell := { s.cell with up := false, timers := [] } },
    { c with sends := c.sends.filter fun e => decide (e.dst ≠ i), dropped := s.mail.length
             droppedInputs := s.mail.toList.countP Item.isInput })

/-- Write back the result of a step taken at `now_ms` and perform its effects on the actor. -/
def put (now_ms : Nat) (r : sys.State i × List (Effect σ i)) (s : Slot sys i) :
    Slot sys i × Commit σ i :=
  let (s, c) := r.2.foldl (performRev now_ms) ({ s with cell := { s.cell with state := r.1 } }, {})
  let c := c.reverse
  if r.2.any Effect.isStop then down s c else (s, c)

def boot (now_ms : Nat) (s : Slot sys i) : Slot sys i × Commit σ i :=
  ({ s with cell := { s.cell with up := true } } : Slot sys i).put now_ms
    ((sys.actor i).recoverAt {} s.cell.state)

/-- The state of an actor its core does not hold: its state between two steps. -/
def peek? (s : Slot sys i) : Option (sys.State i) :=
  if s.status = .running then none else some s.cell.state

/-- How many timers of the actor are pending. -/
def pending (s : Slot sys i) : Nat :=
  s.cell.timers.length

end Slot


end Lanes.Sched
