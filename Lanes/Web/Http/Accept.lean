/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.List.Lemmas

/-!
Which core of a server on loops gets a new connection (issue #415): the acceptor's decisions,
which `Lanes/Web/IO/Cores.lean` performs, and the spec of the acceptor and its cores as one
value and its transitions (`World`, `step`). `Lanes/Web/Http/AcceptSound.lean` proves them.
-/

@[expose] public section

namespace Lanes.Http.Acceptor

/-- The connections a core holds, as the acceptor counts them: those it gave the core, less
those the core had closed when the acceptor last read. -/
def held (dealt left : Nat) : Nat := dealt - left

/-- The first core that holds the fewest. -/
def fewest (held : List Nat) : Option (Fin held.length) :=
  match h : held.min? with
  | some least => some ⟨held.idxOf least, List.idxOf_lt_length_of_mem (List.min?_eq_some_iff.mp h).1⟩
  | none => none

/-- The core a new connection goes to: the first that holds the fewest, while the cores hold
fewer than `connections_max` between them. `none` refuses the connection. -/
def place (connections_max : Nat) (held : List Nat) : Option (Fin held.length) :=
  if held.sum < connections_max then fewest held else none

/-- What the acceptor does with a connection it accepted. -/
inductive Act (cores : Nat) where
  | hand (core : Fin cores)
  | refuse
  deriving DecidableEq, Repr

def decide (connections_max : Nat) (held : List Nat) : Act held.length :=
  match place connections_max held with
  | some core => .hand core
  | none => .refuse

/-- A core's count once a connection is offered to its pipe. The acceptor publishes it before
the pipe has the connection, so that the core closes none the count lacks. -/
def offered (dealt : Nat) : Nat := dealt + 1

/-- What the acceptor does once the pipe answered: the core's count from then on, and whether
the acceptor closes the connection and counts it refused. -/
structure Settled where
  dealt : Nat
  refuse : Bool
  deriving DecidableEq, Repr

/-- A connection the pipe did not take is taken back from the count it was offered under. -/
def settle (dealt : Nat) (taken : Bool) : Settled :=
  if taken then { dealt, refuse := false } else { dealt := dealt - 1, refuse := true }

/-- What became of an attempt to accept. -/
inductive Accepted where
  | socket (socket : UInt32)
  | none
  /-- One may wait, and the system could not give it: no file is left, or no memory, or the
  listener is not one. -/
  | failed
  deriving DecidableEq, Repr

/-- What the acceptor does after an attempt. -/
inductive Next where
  | place (socket : UInt32)
  /-- Nothing waits: sleep until something does. -/
  | sleep
  /-- Count the failure, and try again at the next tick. -/
  | report
  deriving DecidableEq, Repr

def next : Accepted → Next
  | .socket s => .place s
  | .none => .sleep
  | .failed => .report

/-- Whether a failure is logged: the first, and then one each `every_ms`. -/
def logs (every_ms : Nat) (last_ms : Option Nat) (now_ms : Nat) : Bool :=
  match last_ms with
  | none => true
  | some last => last + every_ms ≤ now_ms

/-- No two cores differ by more than one connection. -/
def Balanced (held : List Nat) : Prop :=
  ∀ a ∈ held, ∀ b ∈ held, a ≤ b + 1

/-! ## The acceptor and its cores -/

/-- One core, and what the acceptor knows of it. -/
structure Core where
  /-- The connections the acceptor counts as given to the core. -/
  dealt : Nat := 0
  /-- The connections the core has closed. -/
  left : Nat := 0
  /-- What the acceptor last read of `left`. -/
  seen : Nat := 0
  /-- The connections counted as given whose pipe has not answered. -/
  offered : Nat := 0
  /-- The connections in the core's pipe. -/
  piped : Nat := 0
  /-- The connections the core serves. -/
  serving : Nat := 0
  /-- The core has seen the stop: it closes what it takes. -/
  stopped : Bool := false
  deriving DecidableEq, Repr

namespace Core

def estimate (c : Core) : Nat := held c.dealt c.seen

/-- The connections of the core that are open. -/
def «open» (c : Core) : Nat := c.offered + c.piped + c.serving

/-- Every connection counted as given is offered, in the pipe, served or closed, and the acceptor has
read no more closes than there were. -/
def Counted (c : Core) : Prop :=
  c.dealt = c.left + c.offered + c.piped + c.serving ∧ c.seen ≤ c.left

end Core

structure World where
  cores : List Core
  /-- The acceptor has seen the stop: it offers no more. -/
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- A server whose cores have started, or one of whose cores could not: it accepts nothing. -/
def World.start (cores : Nat) (started : Bool) : World :=
  { cores := List.replicate cores {}, stopped := !started }

def World.open (w : World) : Nat := (w.cores.map Core.open).sum

inductive Event where
  /-- A connection arrives. If a core is to have it, it is counted and offered to its pipe. -/
  | offer
  /-- A core's pipe answers an offer. -/
  | answer (core : Nat) (taken : Bool)
  /-- The acceptor reads what a core has closed. -/
  | read (core : Nat)
  /-- A core takes a connection from its pipe. -/
  | take (core : Nat)
  /-- A connection a core serves closes. -/
  | close (core : Nat)
  /-- The acceptor sees the stop. -/
  | stop
  /-- A core sees the stop. -/
  | halt (core : Nat)
  deriving DecidableEq, Repr

/-- The core once its pipe answered. It has the connection if the pipe took it and the acceptor
did not close it; one the pipe did not take is open until the acceptor closes it. -/
def Core.answered (c : Core) (taken : Bool) : Core :=
  if c.offered = 0 then c
  else
    let s := settle c.dealt taken
    { c with
      dealt := s.dealt
      offered := if taken || s.refuse then c.offered - 1 else c.offered
      piped := if taken && !s.refuse then c.piped + 1 else c.piped }

def step (connections_max : Nat) (w : World) : Event → World
  | .offer =>
    if w.stopped then w
    else match decide connections_max (w.cores.map Core.estimate) with
      | .refuse => w
      | .hand core =>
        { w with cores := w.cores.modify core fun c =>
            { c with dealt := Acceptor.offered c.dealt, offered := c.offered + 1 } }
  | .answer core taken => { w with cores := w.cores.modify core (·.answered taken) }
  | .read core => { w with cores := w.cores.modify core fun c => { c with seen := c.left } }
  | .take core =>
    { w with cores := w.cores.modify core fun c =>
        if c.piped = 0 then c
        else if c.stopped then { c with piped := c.piped - 1, left := c.left + 1 }
        else { c with piped := c.piped - 1, serving := c.serving + 1 } }
  | .close core =>
    { w with cores := w.cores.modify core fun c =>
        if c.serving = 0 then c else { c with serving := c.serving - 1, left := c.left + 1 } }
  | .stop => { w with stopped := true }
  | .halt core => { w with cores := w.cores.modify core fun c => { c with stopped := true } }

/-- Every core's connections are counted, and the cores have at most `connections_max` open
between them. -/
def World.Sound (connections_max : Nat) (w : World) : Prop :=
  (∀ c ∈ w.cores, c.Counted) ∧ w.open ≤ connections_max

end Lanes.Http.Acceptor
