/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.List.Lemmas

/-!
Which core of a server on loops gets a new connection (issue #415): the acceptor's decisions,
which `Lanes/Web/IO/Cores.lean` performs. `Lanes/Web/Http/AcceptSound.lean` proves them.
-/

@[expose] public section

namespace Lanes.Http.Acceptor

/-- The connections a core holds, as the acceptor counts them: those it gave the core, less
those the core had closed when the acceptor last read. -/
def held (dealt left : Nat) : Nat := dealt - left

/-- The first core that holds the fewest. -/
def fewest (held : List Nat) : Option Nat :=
  held.min?.map held.idxOf

/-- The core a new connection goes to: the first that holds the fewest, while the cores hold
fewer than `connections_max` between them. `none` refuses the connection. -/
def place (connections_max : Nat) (held : List Nat) : Option Nat :=
  if held.sum < connections_max then fewest held else none

/-- What the acceptor does with a connection it accepted. -/
inductive Act where
  | hand (core : Nat)
  | refuse
  deriving DecidableEq, Repr

/-- What became of a connection handed to a core's pipe. -/
inductive Handed where
  | taken
  /-- The pipe holds as many connections as it can: the core has not read them. -/
  | full
  deriving DecidableEq, Repr

def decide (connections_max : Nat) (held : List Nat) : Act :=
  match place connections_max held with
  | some core => .hand core
  | none => .refuse

/-- The connections given to each core after one was handed to `core`, and whether the
connection is refused after all. -/
def handed (dealt : Array Nat) (core : Nat) : Handed → Array Nat × Bool
  | .taken => (dealt.modify core (· + 1), false)
  | .full => (dealt, true)

/-- No two cores differ by more than one connection. -/
def Balanced (held : List Nat) : Prop :=
  ∀ a ∈ held, ∀ b ∈ held, a ≤ b + 1

end Lanes.Http.Acceptor
