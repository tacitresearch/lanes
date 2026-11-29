/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model

/-! What a store promises: the contract of `Db.Store` (`Lanes/Web/Store.lean`), over its model. -/

@[expose] public section

namespace Lanes.Db

/-- What crosses between a store and all that call it, in order: the calls sent and the replies
given. A record of the serving loop and one of tasks are the same kind of record (`record`). -/
abbrev Record (Q A : Type) := List (Call Q ⊕ Reply A)

namespace Record

variable {Q A : Type}

def calls (r : Record Q A) : List (Call Q) := r.filterMap fun
  | .inl c => some c
  | .inr _ => none

def Numbered (r : Record Q A) : Prop := (r.calls.map (·.id)).Nodup

end Record

/-- What the store sees of one event, through `port`. -/
def Port.seen {σ : Signature} {Q A : Type} (port : Port σ Q A) :
    Visible σ.In σ.Out → Option (Call Q ⊕ Reply A)
  | .input x => (port.replied x).map .inr
  | .output out => (port.call out).map .inl
  | .fire t => nomatch t

/-- The store's record of a run, read off what crosses the boundary of the system that calls it. -/
def Port.record {σ : Signature} {Q A : Type} (port : Port σ Q A)
    (visible : List (Visible σ.In σ.Out)) : Record Q A :=
  visible.filterMap port.seen

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- No id is given twice: not to two calls, and not twice to one. -/
def FreshIds (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) (r : Record Q A) : Prop :=
  (r.calls.flatMap fun c => (ctx c).block.toList).Nodup

/-- **The contract of a store**, of one record of the calls of `h` from the database `start`.
Each call is given one context, with fresh ids, and the model allows the record: a call that
took effect did so completely, at one moment between its request and its reply or, after
`unknown` or with no reply, at a later one. The programs opened on one store are parts of one
handler. -/
def Keeps (h : Handler Q A) (start : Db) (r : Record Q A) : Prop :=
  ∃ (ctx : Call Q → Handler.Ctx h.ids) (cfg : Config), FreshIds h ctx r ∧
    ((({ worlds := [{ db := start }] } : State Q A).run cfg h (fun c => [ctx c]) r).isSome)

/-- How long a store keeps what was committed. -/
inductive Lifetime where
  /-- Beyond every process: PostgreSQL, SQLite. -/
  | durable
  /-- Until the process ends: the store in memory. -/
  | process
  deriving DecidableEq, Repr

/-- The contract over the lives of a store, each a record. A durable store's lives are one
record, so a call with no reply when a life ended may still take effect in a later one, and a
fresh id is fresh in all of them. Each life of a store in memory begins at `start`. -/
def Lifetime.Keeps (lifetime : Lifetime) (h : Handler Q A) (start : Db)
    (lives : List (Record Q A)) : Prop :=
  match lifetime with
  | .durable => Db.Keeps h start lives.flatten
  | .process => ∀ life ∈ lives, Db.Keeps h start life

end Lanes.Db
