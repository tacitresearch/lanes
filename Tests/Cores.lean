/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Runtime.Cores

/-!
Model checks of the spec of a loop a core (`Lanes/Runtime/Cores.lean`, rule 5.1): every run of
the cores' transitions, up to a bound, of three actors on two cores, with an inbox that holds
one input and two messages. Each transition is replayed through the semantics
(`SysState.run`), which is `Cores.Refines` on these bounds.
-/

namespace Tests.Cores

open Lanes Lanes.Check
open Lanes.Cores (Plan Model Post)
open Lanes.Sched (Item)

inductive Msg where
  | ping
  /-- Send `ping` to another actor. -/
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
      | .pass to => (n, [.send to .ping])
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
  inboxes := coreIds.map fun c => (s.m.inbox c).map post
  outs := coreIds.map fun c => (s.m.out c).map envelope
  system := sysView s.m.abs
  flags := [s.sound, s.refused, s.blocked, s.waited, s.crossed, s.stale, s.dropped]
  inputsLeft := s.inputsLeft
  restartsLeft := s.restartsLeft

instance : BEq St := ⟨fun a b => view a == view b⟩
instance : Hashable St := ⟨fun s => hash (view s)⟩

/-- The state after a transition labelled `events`, checked against the semantics. -/
def St.to (s : St) (m : Cores) (events : List (Event sig)) : St :=
  { s with m, sound := s.sound && (s.m.abs.run env events).map sysView == some (sysView m.abs) }

/-- An input and the core it arrives at. -/
def arrivals : List ((Fin 3 × Msg) × Nat) :=
  [((2, .ping), 0), ((0, .pass 2), 0), ((2, .pass 1), 1), ((2, .halt), 0), ((0, .arm), 0),
   ((2, .arm), 1)]

def inputs (s : St) : List (String × St) :=
  if s.inputsLeft = 0 then [] else
    arrivals.map fun (x, c) =>
      let s' := { s with inputsLeft := s.inputsLeft - 1 }
      if plan.home x.1 = c then ("input", s'.to (s.m.arrive x) [.input x])
      else if s.m.admits plan x then ("forward", s'.to (s.m.post (plan.home x.1) (.input x)) [])
      else ("refuse", { s with refused := true })

def rings (s : St) : List (String × St) :=
  ids.flatMap fun i =>
    ((s.m.slot i).cell.timers.filter fun (msg, due) =>
      !((s.m.slot i).mail.toList.map item).contains (item (.timer (i := i) msg due))).map
      fun (msg, due) => ("ring", s.to (s.m.deliverTo i (.timer msg due)) [])

def takes (s : St) : List (String × St) :=
  coreIds.filterMap fun c =>
    match s.m.inbox c with
    | x :: rest =>
      some ("take", s.to (s.m.take c rest x) (match x with | .input x => [.input x] | .mail _ => []))
    | [] => none

/-- No message to `i` waits in a core's hands or in the inbox of its core. -/
def clear (m : Cores) (i : Fin 3) : Bool :=
  (coreIds.all fun k => (m.out k).all fun e => e.dst != i)
    && (m.inbox (plan.home i)).all fun
      | .mail e => e.dst != i
      | .input _ => true

def steps (s : St) : List (String × St) :=
  ids.filterMap fun i =>
    if !(s.m.out (plan.home i)).isEmpty then none else
      let t := s.m.clock
      match (s.m.slot i).take with
      | (.job j, slot) =>
        let stops := (j.run t).2.any Effect.isStop
        if stops && !clear s.m i then some ("wait", { s with waited := true })
        else
          let m := ({ s.m with clock := t } : Cores).commit plan i slot j t.now_ms
          let crossed := match j.work with
            | .deliver (some src) _ => plan.home src != plan.home i
            | _ => false
          some ("step", { s.to m [.tick t, j.work.event] with
            crossed := s.crossed || crossed
            dropped := s.dropped || (stops && !(s.m.slot i).mail.toList.tail.isEmpty) })
      | (.stale, slot) => some ("stale", { s.to (s.m.setSlot i slot) [] with stale := true })
      | (.empty, _) => none

def pushes (s : St) : List (String × St) :=
  coreIds.filterMap fun c =>
    match s.m.out c with
    | e :: rest =>
      if (s.m.inbox (plan.home e.dst)).length < plan.mail_max then
        some ("push", s.to (({ s.m with out := update s.m.out c rest } : Cores).post
          (plan.home e.dst) (.mail e)) [])
      else some ("block", { s with blocked := true })
    | [] => none

def handOvers (s : St) : List (String × St) :=
  s.m.outbox.eraseDups.map fun out =>
    ("hand over", s.to { s.m with outbox := s.m.outbox.erase out } [.output out])

def restarts (s : St) : List (String × St) :=
  if s.restartsLeft = 0 then [] else
    [("restart", { s.to (Lanes.Cores.Model.init plan trio) [.restart] with restartsLeft := s.restartsLeft - 1 })]

def cores (inputsLeft restartsLeft : Nat) : Lanes.Check.Model St String where
  init := [{ m := Model.init plan trio, inputsLeft, restartsLeft
             sound := sysView (Lanes.Cores.Model.init plan trio).abs == sysView (SysState.init trio env) }]
  next s := inputs s ++ rings s ++ takes s ++ steps s ++ pushes s ++ handOvers s ++ restarts s

/-- The messages a core's actors' mailboxes, its inbox and the cores' hands hold. -/
def held (m : Cores) : List (Option (Fin 3) × Fin 3 × Msg) :=
  (ids.flatMap fun i => (m.slot i).mail.toList.filterMap fun
    | .msg src msg => some (src, i, msg)
    | .timer .. => none)
  ++ coreIds.flatMap fun c => (m.inbox c).filterMap (fun
      | .mail e => some (envelope e)
      | .input _ => none) ++ (m.out c).map envelope

def count (l : List (Option (Fin 3) × Fin 3 × Msg)) (x : Option (Fin 3) × Fin 3 × Msg) : Nat :=
  l.count x

def properties : List (Property St) :=
  [ .always "every transition is the events of the semantics it is labelled with" (·.sound),
    .always "every message in flight is in a mailbox, an inbox or a core's hands, once" fun s =>
      let flying := s.m.net.map envelope
      (flying ++ held s.m).all fun x => count flying x == count (held s.m) x,
    .always "what is in a core's inbox is for an actor of that core" fun s =>
      coreIds.all fun c => (s.m.inbox c).all fun x => plan.home (post x).2.2.1 == c,
    .always "what a core has left to push is for another core" fun s =>
      coreIds.all fun c => (s.m.out c).all fun e => plan.home e.dst != c,
    .always "an inbox holds at most `inbox_max` inputs" fun s =>
      coreIds.all fun c => Lanes.Cores.Model.inputs (s.m.inbox c) ≤ plan.inbox_max,
    .always "an inbox holds at most `mail_max` messages past the inputs" fun s =>
      coreIds.all fun c => (s.m.inbox c).length ≤ plan.mail_max + plan.inbox_max,
    .sometimes "an actor handles a message from an actor of another core" (·.crossed),
    .sometimes "an input is refused at a full inbox" (·.refused),
    .sometimes "a core cannot push to a full inbox" (·.blocked),
    .sometimes "a stop waits for a message to its actor that is on its way" (·.waited),
    .sometimes "a step that stops its actor drops its mail" (·.dropped),
    .sometimes "a timer that is no longer pending is dropped" (·.stale),
    .sometimes "an input for an actor of another core waits in an inbox" fun s =>
      coreIds.any fun c => Lanes.Cores.Model.inputs (s.m.inbox c) == 1,
    .sometimes "a core has a message left to push while an input waits in its own inbox" fun s =>
      coreIds.any fun c => !(s.m.out c).isEmpty && Lanes.Cores.Model.inputs (s.m.inbox c) == 1,
    .sometimes "every actor is up" fun s => ids.all fun i => (s.m.slot i).cell.up,
    .sometimes "the process restarted" fun s => s.restartsLeft == 0 ]

def witnesses : Nat := 10

/-- The check with `inputs` inputs and one restart: whether it passed with every witness, and
how many states it saw. -/
def check (inputs : Nat) : Bool × Nat :=
  let r := search (cores inputs 1) properties { maxStates := 4000000 }
  (r.ok && r.witnesses.length == witnesses, r.states)

def tests : List (String × Bool) :=
  let (ok, states) := check 2
  [ (s!"cores: every run of 2 inputs and a restart on 2 cores is a run of the semantics ({states} states)", ok) ]

def larger : List (String × Bool) :=
  let (ok, states) := check 3
  [ (s!"cores: every run of 3 inputs and a restart on 2 cores is a run of the semantics ({states} states)", ok) ]

end Tests.Cores
