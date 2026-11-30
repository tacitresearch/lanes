/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.SchedSound

/-!
The spec of a loop a core (issue #415): what the loops of a process do, as one value and its
transitions, each labelled with the events of the semantics it is. It is written before the
code (rule 1.2). `Refines` is the theorem to prove of it, the one `Sched.Run.reachable` is of
today's scheduler; `Tests/Cores.lean` checks it on small bounds.

An actor lives on one core for its life (`Plan.home`), and only that core's thread touches its
state and its mailbox. A message crosses a thread in one place: from the core that sent it to
the inbox of the receiver's core.

- A core steps one of its actors on the next item of that actor's mailbox, as the scheduler
  does (`Sched.Slot.take`, `Sched.Slot.put`).
- What the step sent to actors of its own core is in their mailboxes when the step is done.
- What it sent to other cores the core pushes, one message at a time and in order, to the
  inbox of each receiver's core, before it steps again. A message that finds `mail_max` in the
  inbox is not pushed: the process restarts, as it does today past `mailCapacity` (rule 3.8).
- A core moves what is in its inbox to its actors' mailboxes, oldest first.
- An input comes to any core. For an actor of another core it goes through that core's
  inbox, and is refused while `inbox_max` inputs wait there. It arrives, as the semantics
  counts it, when it reaches its actor's mailbox: inputs to one actor that came to different
  cores are then handled in the order they arrived.
- Which core a connection of a client goes to is no event of the semantics: its spec is
  `Http.Acceptor.step` (`Lanes/Web/Http/Accept.lean`).
- A step that stops its actor is taken only when no message to that actor waits in a core's
  hands or in its core's inbox, since the semantics drops every message to it at once.
-/

@[expose] public section

namespace Lanes.Cores

open Lanes.Sched (Slot Item Job Work Reliable)

variable {σ : Signature} {sys : System σ} {env : EnvModel σ}

/-- Which core each actor lives on, and the bounds of a core's inbox (rule 2.6). -/
structure Plan (σ : Signature) where
  home : σ.Id → Nat
  /-- Inputs from other cores that wait in one core's inbox, at most: one more is refused. -/
  inbox_max : Nat := 1024
  /-- Messages in one core's inbox, at most: one more restarts the process. -/
  mail_max : Nat := 65536

/-- What waits in a core's inbox: an input that came to another core, or a message an actor of
another core sent. -/
inductive Post (σ : Signature) where
  | input (x : σ.In)
  | mail (e : Envelope σ)

def Post.isInput : Post σ → Bool
  | .input _ => true
  | .mail _ => false

/-- The state of every core of a process. -/
structure Model (sys : System σ) where
  slot : (i : σ.Id) → Slot sys i
  /-- What reached each core from the others and is not yet in its actors' mailboxes, oldest
  first. -/
  inbox : Nat → List (Post σ)
  /-- The messages of each core's last step to other cores, not yet in their inboxes. -/
  out : Nat → List (Envelope σ)
  /-- Ghost: the messages in flight, oldest first. -/
  net : List (Envelope σ)
  /-- Ghost: the outputs put out and not yet handed over. -/
  outbox : List σ.Out
  /-- The moment the last step was told. -/
  clock : Moment

namespace Model

def blank (sys : System σ) : Model sys where
  slot i := Slot.fresh sys i
  inbox _ := []
  out _ := []
  net := []
  outbox := []
  clock := {}

/-- The system state the cores stand for. -/
def abs (m : Model sys) : SysState sys where
  state i := (m.slot i).cell.state
  up i := (m.slot i).cell.up
  net := m.net
  timers i := (m.slot i).cell.timers.map (·.1)
  outbox := m.outbox
  clock := m.clock

def setSlot (m : Model sys) (i : σ.Id) (s : Slot sys i) : Model sys :=
  { m with slot := update m.slot i s }

/-- Put `x` in `i`'s mailbox: what `i`'s core does, and no other. -/
def deliverTo (m : Model sys) (i : σ.Id) (x : Item σ i) : Model sys :=
  m.setSlot i ((m.slot i).push x).2

/-- Put `x` at the back of the inbox of core `c`. -/
def post (m : Model sys) (c : Nat) (x : Post σ) : Model sys :=
  { m with inbox := update m.inbox c (m.inbox c ++ [x]) }

/-- The inputs waiting in an inbox. -/
def inputs (inbox : List (Post σ)) : Nat :=
  inbox.countP Post.isInput

/-- Whether an input that came to another core than its actor's is taken: fewer than
`inbox_max` inputs wait in the inbox of its actor's core. -/
def admits (p : Plan σ) (m : Model sys) (x : σ.In) : Bool :=
  inputs (m.inbox (p.home (sys.accept x).1)) < p.inbox_max

/-- An input arrives: it is in its actor's mailbox and in flight. -/
def arrive (m : Model sys) (x : σ.In) : Model sys :=
  match sys.accept x with
  | ⟨i, msg⟩ => { m.deliverTo i (.msg none msg) with net := m.net ++ [⟨none, i, msg⟩] }

/-- The first of core `c`'s inbox goes to its actor's mailbox, the rest staying: an input
arrives, and a message is delivered to the mailbox. -/
def take (m : Model sys) (c : Nat) (rest : List (Post σ)) : Post σ → Model sys
  | .input x => ({ m with inbox := update m.inbox c rest } : Model sys).arrive x
  | .mail e => ({ m with inbox := update m.inbox c rest } : Model sys).deliverTo e.dst (.msg e.src e.msg)

/-- The messages in flight once the item of a step is taken: a message delivered is no longer. -/
def base (m : Model sys) (i : σ.Id) : Work σ i → List (Envelope σ)
  | .deliver src msg => m.net.erase ⟨src, i, msg⟩
  | _ => m.net

/-- The step of `i` that `j` is, with its item and state taken out of the slot, leaving `s`, at
`now_ms`. The result is written back, what it sent to its own core is in the mailboxes, what it
sent to other cores is left to push, and the ghosts are updated. -/
def commit (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i)
    (now_ms : Nat) : Model sys :=
  let put := s.put now_ms (j.run m.clock)
  let here := put.2.sends.filter fun e => p.home e.dst = p.home i
  let away := put.2.sends.filter fun e => p.home e.dst ≠ p.home i
  let m' := here.foldl (fun m e => m.deliverTo e.dst (.msg e.src e.msg)) (m.setSlot i put.1)
  { m' with
    out := update m.out (p.home i) away
    net := (if (j.run m.clock).2.any Effect.isStop then (m.base i j.work).filter (Sched.Model.keep i)
      else m.base i j.work) ++ put.2.sends
    outbox := m.outbox ++ put.2.outputs }

/-- Core `c` pushes every message it has left to push. -/
def flush (p : Plan σ) (m : Model sys) (c : Nat) : Model sys :=
  { (m.out c).foldl (fun m e => m.post (p.home e.dst) (.mail e)) m with out := update m.out c [] }

/-- Start `i`, as `SysState.init` does, and push what it sent. -/
def bootOne (p : Plan σ) (m : Model sys) (i : σ.Id) : Model sys :=
  (m.commit p i { (m.slot i) with cell := { (m.slot i).cell with up := true } }
    ⟨.start, (m.slot i).cell.state⟩ 0).flush p (p.home i)

def init (p : Plan σ) (sys : System σ) : Model sys :=
  sys.boot.foldl (bootOne p) (blank sys)

end Model

/-- One transition of the cores, and the events of the semantics it is: none, one, or for a
step the moment it is told and the step. -/
inductive Step (p : Plan σ) : Model sys → List (Event σ) → Model sys → Prop
  /-- An input comes to the core its actor lives on, and arrives. -/
  | input (m : Model sys) (x : σ.In) : Step p m [.input x] (m.arrive x)
  /-- An input comes to core `c`, where its actor does not live, and the inbox of its actor's
  core takes it. -/
  | forward (m : Model sys) (x : σ.In) (c : Nat) (haway : p.home (sys.accept x).1 ≠ c)
    (hroom : m.admits p x = true) :
    Step p m [] (m.post (p.home (sys.accept x).1) (.input x))
  /-- A timer goes off, whenever its core's clock says, or not at all: what it puts in the
  mailbox is checked against the actor's pending timers when it is taken. -/
  | ring (m : Model sys) (i : σ.Id) (msg : σ.Msg i) (due : Kernel.Due) :
    Step p m [] (m.deliverTo i (.timer msg due))
  /-- Core `c` moves the oldest of its inbox to its actor's mailbox: an input arrives then. -/
  | take (m : Model sys) (c : Nat) (x : Post σ) (rest : List (Post σ))
    (hin : m.inbox c = x :: rest) :
    Step p m (match x with | .input x => [.input x] | .mail _ => []) (m.take c rest x)
  /-- The core of `i`, with nothing left to push, steps `i` on the next item of its mailbox,
  told the moment `t`. If the step stops `i`, no message to `i` waits in a core's hands or in
  the inbox of its core. -/
  | step (m : Model sys) (i : σ.Id) (t : Moment) (j : Job sys i) (s : Slot sys i)
    (hout : m.out (p.home i) = []) (htake : (m.slot i).take = (.job j, s))
    (hstop : (j.run t).2.any Effect.isStop = true →
      (∀ k, ∀ e ∈ m.out k, e.dst ≠ i) ∧ ∀ e, .mail e ∈ m.inbox (p.home i) → e.dst ≠ i) :
    Step p m [.tick t, j.work.event] (({ m with clock := t } : Model sys).commit p i s j t.now_ms)
  /-- The next item is a timer no longer pending: it is dropped. -/
  | stale (m : Model sys) (i : σ.Id) (s : Slot sys i) (hout : m.out (p.home i) = [])
    (htake : (m.slot i).take = (.stale, s)) :
    Step p m [] (m.setSlot i s)
  /-- Core `c` pushes the first message it has left to push, if its receiver's core has room. -/
  | push (m : Model sys) (c : Nat) (e : Envelope σ) (rest : List (Envelope σ))
    (hout : m.out c = e :: rest) (hroom : (m.inbox (p.home e.dst)).length < p.mail_max) :
    Step p m [] (({ m with out := update m.out c rest } : Model sys).post (p.home e.dst) (.mail e))
  /-- An output put out is handed over, in any order. -/
  | handOver (m : Model sys) (out : σ.Out) (h : out ∈ m.outbox) :
    Step p m [.output out] { m with outbox := m.outbox.erase out }
  /-- The process restarts: the next process's cores start afresh. -/
  | restart (m : Model sys) : Step p m [.restart] (Model.init p sys)

/-- Transitions one after another, and the events they are. -/
inductive Run (p : Plan σ) : Model sys → List (Event σ) → Model sys → Prop
  | refl (m : Model sys) : Run p m [] m
  | step {m m' m'' : Model sys} {ev evs : List (Event σ)} :
    Step p m ev m' → Run p m' evs m'' → Run p m (ev ++ evs) m''

/-- **The refinement to prove.** Every run of the cores from their start is a run of the
semantics under an environment whose links are reliable and which allows process restarts if
the run has one: the events its transitions are, in order, lead from `SysState.init` to the
state the cores stand for. -/
def Refines (p : Plan σ) (sys : System σ) (env : EnvModel σ) : Prop :=
  Reliable env → ∀ (m : Model sys) (evs : List (Event σ)),
    (.restart ∈ evs → env.mayRestart = true) → Run p (Model.init p sys) evs m →
      (SysState.init sys env).run env evs = some m.abs

end Lanes.Cores
