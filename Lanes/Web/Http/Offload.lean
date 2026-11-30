/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.List.Lemmas

/-!
Work a request needs before it enters, run off its core's thread on a loop (issue #415): the
decisions that `Lanes/Web/IO/Cores.lean` performs, and their spec as a world (`World`, `step`).
`Lanes/Web/Http/OffloadSound.lean` proves it.
-/

@[expose] public section

namespace Lanes.Http.Offload

/-- A core's calls in flight, each by the number it was given, with what waits for it. -/
structure Pool (α : Type) where
  next : Nat := 0
  flying : List (Nat × α) := []

/-- A new call's number and the pool with it, holding `waiter`, while fewer than `max` are in
flight; `none` refuses the request. -/
def start (max : Nat) (waiter : α) (p : Pool α) : Option (Nat × Pool α) :=
  if p.flying.length < max then
    some (p.next, { next := p.next + 1, flying := (p.next, waiter) :: p.flying })
  else none

/-- What waited for call `id`, if it was in flight, and the pool without it. -/
def finish (id : Nat) (p : Pool α) : Option α × Pool α :=
  (p.flying.lookup id, { p with flying := p.flying.filter (·.1 != id) })

/-- What a request's work gave. -/
inductive Outcome (Q R : Type) where
  /-- The request enters, as the work made it. -/
  | enter (request : Q)
  /-- The work answers the request, and nothing enters. -/
  | answer (response : R)
  /-- The work threw. -/
  | failed
  deriving DecidableEq, Repr

/-- What the core does with a request whose work is done. -/
inductive Act (Q R : Type) where
  | enter (request : Q)
  | answer (response : R)
  /-- Answer that the request could not be prepared. -/
  | fail
  /-- Answer that the server is busy: it stopped while the work ran. -/
  | busy
  deriving DecidableEq, Repr

def classify (stopped : Bool) : Outcome Q R → Act Q R
  | .enter request => if stopped then .busy else .enter request
  | .answer response => .answer response
  | .failed => .fail

/-! ## A core and its calls -/

/-- One core's calls, and what became of the requests that reached it. -/
structure World where
  pool : Pool Unit := {}
  stopped : Bool := false
  arrived : Nat := 0
  /-- Answered `503` at the bound, with no call started. -/
  refused : Nat := 0
  entered : Nat := 0
  /-- Answered by their work, by its failure, or as busy after the stop. -/
  answered : Nat := 0

inductive Event where
  | arrive
  /-- A call's work is done, with `outcome`: any number, one in flight or not, as a late or
  doubled delivery would give. -/
  | done (id : Nat) (outcome : Outcome Unit Unit)
  | stop
  deriving DecidableEq, Repr

def step (max : Nat) (w : World) : Event → World
  | .arrive =>
    match start max () w.pool with
    | some (_, pool) => { w with pool, arrived := w.arrived + 1 }
    | none => { w with arrived := w.arrived + 1, refused := w.refused + 1 }
  | .done id outcome =>
    match finish id w.pool with
    | (none, _) => w
    | (some (), pool) =>
      match classify w.stopped outcome with
      | .enter _ => { w with pool, entered := w.entered + 1 }
      | .answer _ | .fail | .busy => { w with pool, answered := w.answered + 1 }
  | .stop => { w with stopped := true }

/-- At most `max` calls are in flight. -/
def World.Bounded (max : Nat) (w : World) : Prop :=
  w.pool.flying.length ≤ max

/-- Every request that reached the core was refused, waits for its call, entered or was
answered: none is lost and none is counted twice. -/
def World.Counted (w : World) : Prop :=
  w.arrived = w.refused + w.pool.flying.length + w.entered + w.answered

/-- Each call in flight has its own number, below every number not yet given, so a delivery is
taken for one call at most and a late one for none. -/
def World.Fresh (w : World) : Prop :=
  (w.pool.flying.map (·.1)).Nodup ∧ ∀ id ∈ w.pool.flying.map (·.1), id < w.pool.next

/-- No request enters after the stop. -/
def World.StopsEntry (before after : World) : Prop :=
  before.stopped = true → after.entered = before.entered

end Lanes.Http.Offload
