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

/-- The calls whose work runs, counted across every core: one more is allowed while the server
has not stopped and fewer than `max` run. -/
def take (stopped : Bool) (max running : Nat) : Option Nat :=
  if !stopped && running < max then some (running + 1) else none

/-- A core's calls whose requests wait, each by the number it was given, with what waits for
it. -/
structure Pool (α : Type) where
  next : Nat := 0
  flying : List (Nat × α) := []

/-- A new call's number, and the pool with `waiter` waiting for it. -/
def start (waiter : α) (p : Pool α) : Nat × Pool α :=
  (p.next, { next := p.next + 1, flying := (p.next, waiter) :: p.flying })

/-- What waited for call `id`, if anything still does, and the pool without it. -/
def finish (id : Nat) (p : Pool α) : Option α × Pool α :=
  (p.flying.lookup id, { p with flying := p.flying.filter (·.1 != id) })

/-- Everything that waits, and the pool with none: at the stop. -/
def drop (p : Pool α) : List α × Pool α :=
  (p.flying.map (·.2), { p with flying := [] })

/-- The calls whose requests have waited past their deadline at `now_ms`. -/
def overdue (now_ms : Nat) (p : Pool (α × Nat)) : List Nat :=
  (p.flying.filter fun (_, _, due_ms) => due_ms ≤ now_ms).map (·.1)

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
  deriving DecidableEq, Repr

def classify : Outcome Q R → Act Q R
  | .enter request => .enter request
  | .answer response => .answer response
  | .failed => .fail

/-- What the work's IO gave, as an outcome: the request, its answer, or its error. -/
def outcome : Except ε (Except R Q) → Outcome Q R
  | .ok (.ok request) => .enter request
  | .ok (.error response) => .answer response
  | .error _ => .failed

/-! ## A core and its calls -/

/-- One core's calls, each waited for by the request it is for, by that request's number; and
what became of the requests that reached the core. -/
structure World where
  pool : Pool Nat := {}
  /-- The calls whose work still runs, whether or not their request still waits. -/
  running : List Nat := []
  /-- What the calls whose work ended gave, in order, which the core has not yet taken. -/
  landed : List (Nat × Outcome Unit Unit) := []
  stopped : Bool := false
  arrived : Nat := 0
  /-- Answered `503` with no call started: at the bound, or after the stop. -/
  refused : Nat := 0
  entered : Nat := 0
  /-- Answered by their work, by its failure, or `503` at the stop. -/
  answered : Nat := 0
  /-- Answered `504` past their deadline. -/
  expired : Nat := 0
  /-- The requests given an answer or let in, by number, the last first. -/
  served : List Nat := []

inductive Event where
  /-- A request arrives while the other cores run `others` calls' work. -/
  | arrive (others : Nat)
  /-- A call's work is done with `outcome`, and its thread gives back its place: any number,
  one running or not. -/
  | done (id : Nat) (outcome : Outcome Unit Unit)
  /-- The core takes the first result that landed: its request, if it still waits, is served. -/
  | land
  /-- A call's request waits past its deadline: any number. -/
  | expire (id : Nat)
  | stop
  deriving DecidableEq, Repr

def step (max : Nat) (w : World) : Event → World
  | .arrive others =>
    let request := w.arrived
    let w := { w with arrived := w.arrived + 1 }
    match take w.stopped max (others + w.running.length) with
    | none => { w with refused := w.refused + 1, served := request :: w.served }
    | some _ =>
      let (id, pool) := start request w.pool
      { w with pool, running := id :: w.running }
  | .done id outcome =>
    if id ∉ w.running then w
    else { w with running := w.running.erase id, landed := w.landed ++ [(id, outcome)] }
  | .land =>
    match w.landed with
    | [] => w
    | (id, outcome) :: rest =>
      let w := { w with landed := rest }
      match finish id w.pool with
      | (none, _) => w
      | (some request, pool) =>
        match classify outcome with
        | .enter _ => { w with pool, entered := w.entered + 1, served := request :: w.served }
        | .answer _ | .fail =>
          { w with pool, answered := w.answered + 1, served := request :: w.served }
  | .expire id =>
    match finish id w.pool with
    | (none, _) => w
    | (some request, pool) =>
      { w with pool, expired := w.expired + 1, served := request :: w.served }
  | .stop =>
    let (waiting, pool) := drop w.pool
    { w with pool, stopped := true, answered := w.answered + waiting.length
             served := waiting.reverse ++ w.served }

/-- At most `max` of the core's calls' work runs; across the cores the one count of `take`
bounds them. -/
def World.Bounded (max : Nat) (w : World) : Prop :=
  w.running.length ≤ max

/-- Every request that reached the core was refused, waits for its call, entered, was answered
or expired. -/
def World.Counted (w : World) : Prop :=
  w.arrived = w.refused + w.pool.flying.length + w.entered + w.answered + w.expired

/-- Each call has its own number, below every number not yet given. -/
def World.Fresh (w : World) : Prop :=
  (w.pool.flying.map (·.1)).Nodup ∧ w.running.Nodup ∧ (∀ id ∈ w.running, id < w.pool.next)
    ∧ ∀ id ∈ w.pool.flying.map (·.1), id < w.pool.next

/-- Each request is waited for by one call at most or served once at most, never both, and
only after it arrived: no request is given another's result. -/
def World.Once (w : World) : Prop :=
  (w.pool.flying.map (·.2) ++ w.served).Nodup
    ∧ ∀ r ∈ w.pool.flying.map (·.2) ++ w.served, r < w.arrived

/-- No request enters after the stop. -/
def World.StopsEntry (before after : World) : Prop :=
  before.stopped = true → after.entered = before.entered

/-- After the stop no request waits for a call. -/
def World.Stopped (w : World) : Prop :=
  w.stopped = true → w.pool.flying = []

end Lanes.Http.Offload
