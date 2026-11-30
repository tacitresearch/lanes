/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Find
public import Lanes.Core.Actor
public import Lanes.Core.Inspect

/-! The states of an actor that satisfy an invariant, searched for a step or a restart that breaks it: what `actor_invariant` needs to hold before it is tried (rule 5.1). -/

@[expose] public section

namespace Lanes.Find.Actor

variable {S Msg Eff Id : Type}

/-- Where the invariant is not inductive (`Lanes.Actor.Inductive`): it fails at `init`, or a step
or a restart from a state it holds of leaves one it does not. -/
inductive Counterexample (A : Lanes.Actor S Msg Eff Id) (cs : List (Clause S)) where
  | init (breaks : ¬ All cs A.init)
  | step (c : Ctx Id) (s : S) (m : Msg) (holds : All cs s) (breaks : ¬ All cs (A.stepAt c s m).1)
  | recover (t : Moment) (s : S) (holds : All cs s) (breaks : ¬ All cs (A.recoverAt t s).1)

/-- A search for a counterexample to the clauses: every step of every message at every context,
and every restart at every moment, from every state of `states` the clauses hold of. -/
structure Problem (S Msg Eff Id : Type) where
  actor : Lanes.Actor S Msg Eff Id
  clauses : List (Clause S)
  states : List S
  messages : List Msg
  contexts : List (Ctx Id) := [{}]
  moments : List Moment := [{}]
  kinds : List String
  kind : Msg → String
  /-- The messages that only read: a kind all of which do need not change the state. -/
  isQuery : Msg → Bool := fun _ => false
  work_max : Nat := 100000
  /-- What made the states and the messages, for the report. -/
  pools : Pools := {}

/-- The kind of a restart, in the report: in parentheses, so that no constructor's name is it. -/
def restart : String := "(restart)"

namespace Problem

variable (p : Problem S Msg Eff Id) [DecidableEq S]

abbrev Found := Tally (Counterexample p.actor p.clauses)

def tryStep (s : S) (holds : All p.clauses s) (t : p.Found) (c : Ctx Id) (m : Msg) : p.Found :=
  if t.over then t
  else
    let t := t.spend p.work_max
    if t.over then t
    else
    let after := (p.actor.stepAt c s m).1
    let t := t.count (p.kind m) true (after != s)
    if breaks : All p.clauses after then t
    else { t with found := some (.step c s m holds breaks) }

def tryRecover (s : S) (holds : All p.clauses s) (t : p.Found) (moment : Moment) : p.Found :=
  if t.over then t
  else
    let t := t.spend p.work_max
    if t.over then t
    else
    let after := (p.actor.recoverAt moment s).1
    let t := t.count restart true (after != s)
    if breaks : All p.clauses after then t
    else { t with found := some (.recover moment s holds breaks) }

/-- Every step from one state, if the clauses hold of it. -/
def fromState (t : p.Found) (s : S) : p.Found :=
  if t.over then t
  else
  let t := { t with states := t.states + 1 }
  if holds : All p.clauses s then
    let t := { t with satisfied := t.satisfied + 1 }
    let t := p.messages.foldl (init := t) fun t m =>
      p.contexts.foldl (init := t) fun t c => p.tryStep s holds t c m
    p.moments.foldl (init := t) (p.tryRecover s holds)
  else t

/-- A restart is a kind of step that must happen (rule 3.3), and need not change the state: one
that keeps it is the actor's choice. -/
def counts : List Count :=
  p.kinds.map (fun kind => { kind, reads := (p.messages.filter (p.kind · == kind)).all p.isQuery })
    ++ [{ kind := restart, reads := true }]

def search : p.Found :=
  let t : p.Found := { kinds := p.counts }
  if breaks : All p.clauses p.actor.init then p.states.foldl p.fromState t
  else { t with found := some (.init breaks) }

end Problem

/-! ## What is printed -/

def Counterexample.shown [Repr S] [Repr Msg] [Repr Id] {A : Lanes.Actor S Msg Eff Id}
    {cs : List (Clause S)} : Counterexample A cs → Shown
  | .init _ =>
    { before := [], step := "start", ops := [], after := [brief A.init], broken := broken cs A.init }
  | .step c s m _ _ =>
    let after := (A.stepAt c s m).1
    { before := [brief s], step := s!"{brief m}, at {c.now_ms} ms, seed {c.seed}, from {brief c.src}"
      ops := [], after := [brief after], broken := broken cs after }
  | .recover t s _ _ =>
    let after := (A.recoverAt t s).1
    { before := [brief s], step := s!"restart, at {t.now_ms} ms, seed {t.seed}", ops := []
      after := [brief after], broken := broken cs after }

namespace Problem

variable [DecidableEq S] [Repr S] [Repr Msg] [Repr Id] (p : Problem S Msg Eff Id)

def run : Report :=
  p.search.report (·.shown)
    [("work", toString p.work_max), ("states", toString p.states.length),
      ("messages", toString p.messages.length), ("contexts", toString p.contexts.length),
      ("moments", toString p.moments.length), ("ints", toString p.pools.ints),
      ("texts", toString (p.pools.texts.map String.quote)), ("list length", toString p.pools.length_max)]

/-- The search under `name`, at the problem's bound on work unless `find` gives another. -/
def toSearch (name : String) : Search where
  name
  bounds := { work_max := p.work_max }
  run b := Problem.run { p with work_max := b.work_max }

end Problem

/-- The states reached by one step or restart from each state, with them. -/
def grow [BEq S] [Hashable S] (A : Lanes.Actor S Msg Eff Id) (messages : List Msg)
    (contexts : List (Ctx Id)) (moments : List Moment) : Nat → List S → List S
  | 0, states => states
  | n + 1, states =>
    let next := dedup (states ++ states.flatMap fun s =>
      (messages.flatMap fun m => contexts.map fun c => (A.stepAt c s m).1)
        ++ moments.map fun t => (A.recoverAt t s).1)
    if next.length == states.length then states else grow A messages contexts moments n next

/-- A context from each sender, at two moments and with two seeds. -/
def contextsOf (ids : List Id) : List (Ctx Id) :=
  ([Sender.outside, .timer] ++ ids.map Sender.actor).flatMap fun src =>
    [((0 : Nat), (0 : UInt64)), (0, 1), (1, 0), (1, 1)].map fun (now_ms, seed) => { now_ms, seed, src }

/-- The search for an actor: the messages are sampled by their type, and the states by theirs,
with `init` and the states `states` gives. The contexts are from each sender, the actors `ids`
names among them, at two moments with two seeds, and the restarts at two moments. Then, `harvest` times, the states one step or restart
reaches from those are added: a state whose fields are computed (a sum, a length), which no pool
holds. -/
def Problem.of [Sample S] [Sample Msg] [BEq S] [Hashable S] (A : Lanes.Actor S Msg Eff Id)
    (clauses : List (Clause S)) (pools : Pools := {}) (states : List S := [])
    (ids : List Id := []) (contexts : List (Ctx Id) := contextsOf ids)
    (moments : List Moment := [{}, { now_ms := 1, seed := 1 }])
    (isQuery : Msg → Bool := fun _ => false) (harvest : Nat := 1) : Problem S Msg Eff Id :=
  let messages : List Msg := Sample.sample pools
  { actor := A
    clauses
    states := grow A messages contexts moments harvest
      (dedup (A.init :: states ++ Sample.sample pools))
    messages
    contexts
    moments
    kinds := Sample.kinds Msg
    kind := Sample.kind
    isQuery
    pools }

end Lanes.Find.Actor
