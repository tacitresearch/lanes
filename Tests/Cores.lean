/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Runtime.Cores

/-!
Model checks of the spec of a loop a core (`Lanes/Runtime/Cores.lean`, rule 5.1): every run of
the cores' transitions, up to a bound, of three actors on two cores, with an inbox that holds
one input and two messages, mailboxes that hold two items a core, and steps told the last moment or, while a timer is pending, a
millisecond later. The transitions are `Cores.successors`, each a `Cores.Step`
(`Cores.successors_step`), and each is replayed through the semantics (`SysState.run`):
`Cores.Refines` for the runs `successors` gives on these bounds.
-/

namespace Tests.Cores

open Lanes Lanes.Check
open Lanes.Cores (Plan Model Post)
open Lanes.Sched (Item)

inductive Msg where
  | ping
  /-- Send another actor `ping`, then `arm`. -/
  | pass (to : Fin 3)
  | arm
  | halt
  deriving DecidableEq, Repr, Hashable

abbrev sig : Signature where
  Id := Fin 3
  Msg _ := Msg
  In := Fin 3 × Msg
  Out := Fin 3

/-- Each actor counts its pings up to two and puts its name out at each. Actor 0 starts by
sending actor 2 a ping. -/
abbrev trio : System sig where
  State _ := Nat
  actor i := {
    init := 0
    step := fun n msg => match msg with
      | .ping => (min (n + 1) 2, [.emit i])
      | .pass to => (n, [.send to .ping, .send to .arm])
      | .arm => (n, [.after 1 .ping])
      | .halt => (n, [.stop])
    recover := fun n => (n, if i = 0 then [.send 2 .ping] else []) }
  accept x := ⟨x.1, x.2⟩
  boot := [0]

/-- Actors 0 and 1 on core 0, actor 2 on core 1. -/
def plan : Plan sig where
  home i := if i = 2 then 1 else 0
  inbox_max := 1
  mail_max := 2
  held_max := 2

def env : EnvModel sig := { mayRestart := true }

def ids : List (Fin 3) := [0, 1, 2]
def coreIds : List Nat := [0, 1]

abbrev Cores := Lanes.Cores.Model trio

structure St where
  m : Cores
  /-- Every transition so far was the events of the semantics it is labelled with. -/
  sound : Bool := true
  inputsLeft : Nat
  restartsLeft : Nat
  /-- An input found the inbox of its actor's core full. -/
  refused : Bool := false
  /-- A core could not push: the receiver's inbox held `mail_max`. -/
  blocked : Bool := false
  /-- A stop was not taken while a message to its actor was in a core's hands or an inbox. -/
  waited : Bool := false
  /-- An actor handled a message that an actor of another core sent. -/
  crossed : Bool := false
  /-- A timer that was no longer pending was dropped. -/
  stale : Bool := false
  /-- A step that stopped its actor dropped mail. -/
  dropped : Bool := false
  /-- An input or a drain was not taken: it would put a core past `held_max`. -/
  capped : Bool := false

def envelope (e : Envelope sig) : Option (Fin 3) × Fin 3 × Msg := (e.src, e.dst, e.msg)

/-- A post of an inbox: an input not yet arrived, or a message. -/
def post : Post sig → Bool × Option (Fin 3) × Fin 3 × Msg
  | .input x => (true, none, x.1, x.2)
  | .mail e => (false, envelope e)

def item {i : Fin 3} : Item sig i → Nat × Option (Fin 3) × Msg × Nat × Nat
  | .msg src m => (0, src, m, 0, 0)
  | .timer m due => (1, none, m, due.deadline_ms, due.token)

structure SystemView where
  states : List Nat
  up : List Bool
  net : List (Option (Fin 3) × Fin 3 × Msg)
  timers : List (List Msg)
  outbox : List (Fin 3)
  now_ms : Nat
  deriving BEq, Hashable

def sysView (c : SysState trio) : SystemView where
  states := ids.map c.state
  up := ids.map c.up
  net := c.net.map envelope
  timers := ids.map c.timers
  outbox := c.outbox
  now_ms := c.clock.now_ms

structure ActorView where
  state : Nat
  up : Bool
  timers : List (Msg × Nat × Nat)
  mail : List (Nat × Option (Fin 3) × Msg × Nat × Nat)
  nextToken : Nat
  deriving BEq, Hashable

def actorView (m : Cores) (i : Fin 3) : ActorView where
  state := (m.slot i).cell.state
  up := (m.slot i).cell.up
  timers := (m.slot i).cell.timers.map fun (msg, due) => (msg, due.deadline_ms, due.token)
  mail := (m.slot i).mail.toList.map item
  nextToken := (m.slot i).nextToken

structure View where
  actors : List ActorView
  inboxes : List (List (Bool × Option (Fin 3) × Fin 3 × Msg))
  outs : List (List (Option (Fin 3) × Fin 3 × Msg))
  system : SystemView
  flags : List Bool
  inputsLeft : Nat
  restartsLeft : Nat
  deriving BEq, Hashable

def view (s : St) : View where
  actors := ids.map (actorView s.m)
  inboxes := coreIds.map fun c => (s.m.inbox c).toList.map post
  outs := coreIds.map fun c => (s.m.out c).map envelope
  system := sysView s.m.abs
  flags := [s.sound, s.refused, s.blocked, s.waited, s.crossed, s.stale, s.dropped, s.capped]
  inputsLeft := s.inputsLeft
  restartsLeft := s.restartsLeft

instance : BEq St := ⟨fun a b => view a == view b⟩
instance : Hashable St := ⟨fun s => hash (view s)⟩

/-- The state after a transition labelled `events`, checked against the semantics. -/
def St.to (s : St) (m : Cores) (events : List (Event sig)) : St :=
  { s with m, sound := s.sound && (s.m.abs.run env events).map sysView == some (sysView m.abs) }

/-- An input and the core it arrives at. -/
def arrivals : List ((Fin 3 × Msg) × Nat) :=
  [((2, .ping), 0), ((0, .pass 2), 0), ((2, .pass 1), 1), ((2, .halt), 0)]

/-- The moments a step may be told: the last one, or, while a timer is pending, a millisecond
later. -/
def times (m : Cores) : List Moment :=
  if ids.any fun i => !(m.slot i).cell.timers.isEmpty then
    [m.clock, { m.clock with now_ms := m.clock.now_ms + 1 }]
  else [m.clock]

/-- The step's actor, from the events of the step. -/
def stepped : List (Event sig) → Option (Fin 3 × Option (Fin 3))
  | [.tick _, .deliver e] => some (e.dst, e.src)
  | [.tick _, .start i] => some (i, none)
  | [.tick _, .timeout i _] => some (i, none)
  | _ => none

/-- The state after a transition, its flags set by what the transition was. -/
def St.after (s : St) (l : Lanes.Cores.Label) (events : List (Event sig)) (m : Cores) : St :=
  let s' := s.to m events
  match l with
  | .input | .forward => { s' with inputsLeft := s.inputsLeft - 1 }
  | .restart => { s' with restartsLeft := s.restartsLeft - 1 }
  | .stale => { s' with stale := true }
  | .step =>
    match stepped events with
    | some (i, src) =>
      let stops := (s.m.slot i).cell.up && !(m.slot i).cell.up
      { s' with
        crossed := s.crossed || src.any (plan.home · != plan.home i)
        dropped := s.dropped || (stops && !(s.m.slot i).mail.toList.tail.isEmpty) }
    | none => s'
  | _ => s'

/-- What the cores cannot do from `s`: an input refused at a full inbox, a post that finds the
inbox full, a stop that waits. -/
def St.flagged (s : St) : St :=
  let refused := s.inputsLeft != 0 && arrivals.any fun (x, c) =>
    plan.home x.1 != c && (s.m.offer plan (plan.home x.1) (.input x)).1 == .refused
  let blocked := coreIds.any fun c => match s.m.out c with
    | e :: _ => (s.m.offer plan (plan.home e.dst) (.mail e)).1 == .overflow
    | [] => false
  let waited := ids.any fun i => (s.m.out (plan.home i)).isEmpty && match (s.m.slot i).take with
    | (.job j, _) => (j.run s.m.clock).2.any Effect.isStop && !s.m.clear plan ids i
    | _ => false
  let capped := (s.inputsLeft != 0 && arrivals.any fun (x, c) =>
      plan.home x.1 == c && !(s.m.arrive x).within plan ids)
    || coreIds.any fun c => !(s.m.inbox c).toList.isEmpty && !(s.m.drain c).within plan ids
  { s with refused := s.refused || refused, blocked := s.blocked || blocked
           waited := s.waited || waited, capped := s.capped || capped }

def name : Lanes.Cores.Label → String
  | .input => "input" | .forward => "forward" | .ring => "ring" | .drain => "drain"
  | .step => "step" | .stale => "stale" | .push => "push" | .handOver => "hand over"
  | .restart => "restart"

def next (s : St) : List (String × St) :=
  let xs := if s.inputsLeft = 0 then [] else arrivals
  (Lanes.Cores.successors plan ids coreIds xs (times s.m) (s.restartsLeft != 0) s.m).map
    fun (l, events, m) => (name l, (s.after l events m).flagged)

def cores (inputsLeft restartsLeft : Nat) : Lanes.Check.Model St String where
  init := [({ m := Model.init trio, inputsLeft, restartsLeft
              sound := sysView (Lanes.Cores.Model.init trio).abs == sysView (SysState.init trio env) } : St).flagged]
  next

/-- The messages a core's actors' mailboxes, its inbox and the cores' hands hold. -/
def held (m : Cores) : List (Option (Fin 3) × Fin 3 × Msg) :=
  (ids.flatMap fun i => (m.slot i).mail.toList.filterMap fun
    | .msg src msg => some (src, i, msg)
    | .timer .. => none)
  ++ coreIds.flatMap fun c => (m.inbox c).toList.filterMap (fun
      | .mail e => some (envelope e)
      | .input _ => none) ++ (m.out c).map envelope

/-- The items core `c`'s actors' mailboxes hold between them. -/
def mailOf (m : Cores) (c : Nat) : Nat :=
  ((ids.filter (plan.home · == c)).map fun i => (m.slot i).mail.toList.length).sum

def count (l : List (Option (Fin 3) × Fin 3 × Msg)) (x : Option (Fin 3) × Fin 3 × Msg) : Nat :=
  l.count x

def properties : List (Property St) :=
  [ .always "every transition is the events of the semantics it is labelled with" (·.sound),
    .always "every message in flight is in a mailbox, an inbox or a core's hands, once" fun s =>
      let flying := s.m.net.map envelope
      (flying ++ held s.m).all fun x => count flying x == count (held s.m) x,
    .always "what is in a core's inbox is for an actor of that core" fun s =>
      coreIds.all fun c => (s.m.inbox c).toList.all fun x => plan.home (post x).2.2.1 == c,
    .always "what a core has left to push is for another core" fun s =>
      coreIds.all fun c => (s.m.out c).all fun e => plan.home e.dst != c,
    .always "an inbox holds at most `inbox_max` inputs" fun s =>
      coreIds.all fun c => (s.m.inbox c).toList.countP (·.kind == .input) ≤ plan.inbox_max,
    .always "an inbox holds at most `mail_max` messages" fun s =>
      coreIds.all fun c => (s.m.inbox c).toList.countP (·.kind == .mail) ≤ plan.mail_max,
    .always "an inbox counts its posts by kind" fun s =>
      coreIds.all fun c => (s.m.inbox c).inputs == (s.m.inbox c).toList.countP (·.kind == .input)
        && (s.m.inbox c).mail == (s.m.inbox c).toList.countP (·.kind == .mail),
    .always "a timer is in its actor's mailbox at most once" fun s =>
      ids.all fun i => let mail := ((s.m.slot i).mail.toList.map item).filter (·.1 == 1)
        mail.eraseDups.length == mail.length,
    .always "a core's actors' mailboxes hold at most `held_max` items" fun s =>
      coreIds.all fun c => mailOf s.m c ≤ plan.held_max,
    .sometimes "a core's actors' mailboxes hold `held_max` items" fun s =>
      coreIds.any fun c => mailOf s.m c == plan.held_max,
    .sometimes "an input or a drain is not taken at `held_max`" (·.capped),
    .sometimes "an actor handles a message from an actor of another core" (·.crossed),
    .sometimes "an input is refused at a full inbox" (·.refused),
    .sometimes "a core cannot push to a full inbox" (·.blocked),
    .sometimes "a stop waits for a message to its actor that is on its way" (·.waited),
    .sometimes "a step that stops its actor drops its mail" (·.dropped),
    .sometimes "a timer that is no longer pending is dropped" (·.stale),
    .sometimes "an input for an actor of another core waits in an inbox" fun s =>
      coreIds.any fun c => (s.m.inbox c).inputs == 1,
    .sometimes "a core has a message left to push while an input waits in its own inbox" fun s =>
      coreIds.any fun c => !(s.m.out c).isEmpty && (s.m.inbox c).inputs == 1,
    .sometimes "a step is told a later moment than the one before" fun s => s.m.clock.now_ms != 0,
    .sometimes "an inbox holds an input and a message at once" fun s =>
      coreIds.any fun c => (s.m.inbox c).inputs == 1 && (s.m.inbox c).mail != 0,
    .sometimes "an inbox holds two messages of one link" fun s =>
      coreIds.any fun c => let mail := (s.m.inbox c).toList.filterMap fun
          | .mail e => some (e.src, e.dst)
          | .input _ => none
        mail.eraseDups.length < mail.length,
    .sometimes "every actor is up" fun s => ids.all fun i => (s.m.slot i).cell.up,
    .sometimes "the process restarted" fun s => s.restartsLeft == 0 ]

def witnesses : Nat := 15

/-- The check with `inputs` inputs and one restart: whether it passed with every witness, and
how many states it saw. -/
def check (inputs : Nat) (maxStates : Nat := 4000000) : Bool × Nat :=
  let r := search (cores inputs 1) properties { maxStates }
  (r.ok && r.witnesses.length == witnesses, r.states)

def tests : List (String × Bool) :=
  let (ok, states) := check 2
  [ (s!"cores: every run of 2 inputs and a restart on 2 cores is a run of the semantics ({states} states)", ok) ]

set_option compiler.extract_closed false in
-- A function, so that a binary that imports this module and never runs it does not check it as it starts.
def larger (_ : Unit) : List (String × Bool) :=
  let (ok, states) := check 3
  [ (s!"cores: every run of 3 inputs and a restart on 2 cores is a run of the semantics ({states} states)", ok) ]

end Tests.Cores
