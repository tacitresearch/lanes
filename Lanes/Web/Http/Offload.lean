/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.List.Lemmas

/-!
Work in IO that a core's loop runs off its thread (issues #415, #555): the decisions that
`Lanes/Web/IO/Cores.lean` performs, and their spec as a world (`World`, `step`). A call's work
waits in one queue of the cores for one of a fixed set of threads, within one bound across the
cores; what its waiter is told is `Told`, whatever the work returns. A request's `arrive` is one
client (`classify`). `Lanes/Web/Http/OffloadSound.lean` proves it.
-/

@[expose] public section

namespace Lanes.Http.Offload

/-- The calls whose work waits or runs, counted across every core: one more is allowed while the
server has not stopped and fewer than `max` are. -/
def take (stopped : Bool) (max running : Nat) : Option Nat :=
  if !stopped && running < max then some (running + 1) else none

/-- Whether a thread runs the work of the call it took: not after the stop, and not once the
call's waiter no longer waits for it. -/
def runs (stopped waits : Bool) : Bool :=
  !stopped && waits

/-- A core's calls whose waiters wait, each by the number it was given, with what waits for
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

/-- The calls whose waiters have waited past their deadline at `now_ms`. -/
def overdue (now_ms : Nat) (p : Pool (α × Nat)) : List Nat :=
  (p.flying.filter fun (_, _, due_ms) => due_ms ≤ now_ms).map (·.1)

/-- What a call's work gave. -/
inductive Outcome (β : Type) where
  | done (result : β)
  /-- The work threw. -/
  | failed
  deriving DecidableEq, Repr

/-- What the work's IO gave, as an outcome. -/
def outcome : Except ε β → Outcome β
  | .ok result => .done result
  | .error _ => .failed

/-- What a call's waiter is told, once. -/
inductive Told (β : Type) where
  | done (result : β)
  | failed
  /-- Its deadline passed first. -/
  | expired
  /-- The server stopped first. -/
  | stopped
  /-- No call was started: at the bound, or after the stop. -/
  | refused
  deriving DecidableEq, Repr

def Outcome.told : Outcome β → Told β
  | .done result => .done result
  | .failed => .failed

/-! ## A request's `arrive`, a client -/

/-- What the core does with a request whose work in IO was told `told`. -/
inductive Act (Q R : Type) where
  | enter (request : Q)
  | answer (response : R)
  /-- Answer that the request could not be prepared. -/
  | fail
  /-- Answer that the request was not answered in time. -/
  | expire
  /-- Answer that the server is busy. -/
  | refuse
  deriving DecidableEq, Repr

/-- A request's work returns the request to let in, or its answer. -/
def classify : Told (Except R Q) → Act Q R
  | .done (.ok request) => .enter request
  | .done (.error response) => .answer response
  | .failed => .fail
  | .expired => .expire
  | .stopped | .refused => .refuse

/-! ## A core and its calls -/

/-- One core's calls, each waited for by the request it is for, by that request's number; and
what became of the requests that reached the core. -/
structure World where
  pool : Pool Nat := {}
  /-- The calls that hold a place of the bound: their work waits for a thread or runs. -/
  running : List Nat := []
  /-- The calls whose work waits for a thread, the oldest first. -/
  queued : List Nat := []
  /-- The calls whose work a thread runs. -/
  started : List Nat := []
  /-- What the calls whose work ended gave, in order, which the core has not yet taken. -/
  landed : List (Nat × Outcome Unit) := []
  stopped : Bool := false
  arrived : Nat := 0
  /-- Told `refused`, with no call started. -/
  refused : Nat := 0
  /-- Told what their work gave. -/
  delivered : Nat := 0
  expired : Nat := 0
  /-- Told `stopped`. -/
  dropped : Nat := 0
  /-- The requests told, by number, the last first. -/
  served : List Nat := []

inductive Event where
  /-- A request arrives while the other cores have `others` calls waiting or running. -/
  | arrive (others : Nat)
  /-- A thread takes the oldest queued call while the other cores' calls hold `others` of the
  threads; `late`, its clock says the call's deadline passed or the server stops before the core
  has told the call's waiter. -/
  | begin (others : Nat) (late : Bool)
  /-- A call's work is done with `outcome`, and its thread gives back its place: any number,
  one started or not. -/
  | done (id : Nat) (outcome : Outcome Unit)
  /-- The core takes the first result that landed: its request, if it still waits, is served. -/
  | land
  /-- A call's request waits past its deadline: any number. -/
  | expire (id : Nat)
  | stop
  deriving DecidableEq, Repr

def step (max threads : Nat) (w : World) : Event → World
  | .arrive others =>
    let request := w.arrived
    let w := { w with arrived := w.arrived + 1 }
    match take w.stopped max (others + w.running.length) with
    | none => { w with refused := w.refused + 1, served := request :: w.served }
    | some _ =>
      let (id, pool) := start request w.pool
      { w with pool, running := id :: w.running, queued := w.queued ++ [id] }
  | .begin others late =>
    match w.queued with
    | [] => w
    | id :: rest =>
      if threads ≤ others + w.started.length then w
      else if runs (w.stopped || late) (id ∈ w.pool.flying.map (·.1)) then
        { w with queued := rest, started := id :: w.started }
      else { w with queued := rest, running := w.running.erase id }
  | .done id outcome =>
    if id ∉ w.started then w
    else
      { w with running := w.running.erase id, started := w.started.erase id
               landed := w.landed ++ [(id, outcome)] }
  | .land =>
    match w.landed with
    | [] => w
    | (id, _) :: rest =>
      let w := { w with landed := rest }
      match finish id w.pool with
      | (none, _) => w
      | (some request, pool) =>
        { w with pool, delivered := w.delivered + 1, served := request :: w.served }
  | .expire id =>
    match finish id w.pool with
    | (none, _) => w
    | (some request, pool) =>
      { w with pool, expired := w.expired + 1, served := request :: w.served }
  | .stop =>
    let (waiting, pool) := drop w.pool
    { w with pool, stopped := true, dropped := w.dropped + waiting.length
             served := waiting.reverse ++ w.served }

/-- At most `max` of the core's calls wait or run; across the cores the one count of `take`
bounds them. -/
def World.Bounded (max : Nat) (w : World) : Prop :=
  w.running.length ≤ max

/-- At most `threads` of the core's calls' work runs; `begin` bounds the cores' together. -/
def World.Pooled (threads : Nat) (w : World) : Prop :=
  w.started.length ≤ threads

/-- Each call that holds a place waits for a thread or runs, not both. -/
def World.Placed (w : World) : Prop :=
  w.running.Perm (w.queued ++ w.started)

/-- Every request that reached the core was refused, waits for its call, was told its work's
result, expired or was dropped at the stop. -/
def World.Counted (w : World) : Prop :=
  w.arrived = w.refused + w.pool.flying.length + w.delivered + w.expired + w.dropped

/-- Each call has its own number, below every number not yet given. -/
def World.Fresh (w : World) : Prop :=
  (w.pool.flying.map (·.1)).Nodup ∧ w.running.Nodup ∧ (∀ id ∈ w.running, id < w.pool.next)
    ∧ ∀ id ∈ w.pool.flying.map (·.1), id < w.pool.next

/-- Each request is waited for by one call at most or served once at most, never both, and
only after it arrived: no request is given another's result. -/
def World.Once (w : World) : Prop :=
  (w.pool.flying.map (·.2) ++ w.served).Nodup
    ∧ ∀ r ∈ w.pool.flying.map (·.2) ++ w.served, r < w.arrived

/-- No result is delivered after the stop. -/
def World.StopsEntry (before after : World) : Prop :=
  before.stopped = true → after.delivered = before.delivered

/-- After the stop no request waits for a call. -/
def World.Stopped (w : World) : Prop :=
  w.stopped = true → w.pool.flying = []

end Lanes.Http.Offload
