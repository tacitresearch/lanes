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

/-- What became of a connection handed to a core's pipe. -/
inductive Handed where
  | taken
  /-- The pipe holds as many connections as it can: the core has not read them. -/
  | full
  /-- The pipe cannot be written. -/
  | broken
  deriving DecidableEq, Repr

/-- Whether the core has the connection. One it does not have is refused, and counted for no
core. -/
def Handed.kept : Handed → Bool
  | .taken => true
  | .full => false
  | .broken => false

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
  /-- The connections in the core's pipe. -/
  piped : Nat := 0
  /-- The connections the core serves. -/
  serving : Nat := 0
  deriving DecidableEq, Repr

namespace Core

def estimate (c : Core) : Nat := held c.dealt c.seen

/-- The connections of the core that are open. -/
def «open» (c : Core) : Nat := c.piped + c.serving

/-- Every connection counted as given is closed, in the pipe or served, and the acceptor has
read no more closes than there were. -/
def Counted (c : Core) : Prop :=
  c.dealt = c.left + c.piped + c.serving ∧ c.seen ≤ c.left

end Core

structure World where
  cores : List Core
  /-- The server stops: the acceptor gives no more, and a core closes what it takes. -/
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- A server whose cores have started, or one of whose cores could not: it accepts nothing. -/
def World.start (cores : Nat) (started : Bool) : World :=
  { cores := List.replicate cores {}, stopped := !started }

def World.open (w : World) : Nat := (w.cores.map Core.open).sum

inductive Event where
  /-- A connection arrives, and if it is handed to a core, what its pipe answers: the pipe has
  the connection exactly when it answers `taken`, whatever the acceptor then counts. -/
  | accept (pipe : Handed)
  /-- The acceptor reads what a core has closed. -/
  | read (core : Nat)
  /-- A core takes a connection from its pipe. -/
  | take (core : Nat)
  /-- A connection a core serves closes. -/
  | close (core : Nat)
  | stop
  deriving DecidableEq, Repr

def step (connections_max : Nat) (w : World) : Event → World
  | .accept pipe =>
    if w.stopped then w
    else match decide connections_max (w.cores.map Core.estimate) with
      | .refuse => w
      | .hand core =>
        { w with cores := w.cores.modify core fun c =>
            { c with dealt := if pipe.kept then c.dealt + 1 else c.dealt
                     piped := if pipe = .taken then c.piped + 1 else c.piped } }
  | .read core => { w with cores := w.cores.modify core fun c => { c with seen := c.left } }
  | .take core =>
    { w with cores := w.cores.modify core fun c =>
        if c.piped = 0 then c
        else if w.stopped then { c with piped := c.piped - 1, left := c.left + 1 }
        else { c with piped := c.piped - 1, serving := c.serving + 1 } }
  | .close core =>
    { w with cores := w.cores.modify core fun c =>
        if c.serving = 0 then c else { c with serving := c.serving - 1, left := c.left + 1 } }
  | .stop => { w with stopped := true }

/-- Every core's connections are counted, and the cores have at most `connections_max` open
between them. -/
def World.Sound (connections_max : Nat) (w : World) : Prop :=
  (∀ c ∈ w.cores, c.Counted) ∧ w.open ≤ connections_max

end Lanes.Http.Acceptor
