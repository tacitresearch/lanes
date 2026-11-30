/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model

/-! What a store promises: the contract of `Db.Store`, over its model. Theorems: `Lanes/Db/ContractSound.lean`. -/

@[expose] public section

namespace Lanes.Db

/-- Who calls a store: one of the callers of one process, such as a core's gate, the relay of a
server on tasks, or a worker. A process that starts again is another process. -/
structure Caller where
  process : Nat
  index : Nat
  deriving DecidableEq, Repr, Hashable

/-- A number for two. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b) + a

/-- The number of a caller's call among the calls of every caller. -/
def Caller.number (who : Caller) (id : Nat) : Nat := pair (pair who.process who.index) id

/-- What crosses between a store and its callers, in order: the calls sent and the replies given,
each under its caller's own number. -/
abbrev Record (Q A : Type) := List (Caller × (Call Q ⊕ Reply A))

/-- What crosses, under one numbering. -/
abbrev Flat (Q A : Type) := List (Call Q ⊕ Reply A)

variable {Q A : Type}

def Flat.calls (r : Flat Q A) : List (Call Q) := r.filterMap fun
  | .inl c => some c
  | .inr _ => none

namespace Record

def number (who : Caller) : Call Q ⊕ Reply A → Call Q ⊕ Reply A
  | .inl c => .inl { c with id := who.number c.id }
  | .inr p => .inr { p with id := who.number p.id }

def flat (r : Record Q A) : Flat Q A := r.map fun (who, e) => number who e

def ofProcess (r : Record Q A) (process : Nat) : Record Q A := r.filter (·.1.process = process)

def ofCaller (r : Record Q A) (who : Caller) : Flat Q A := (r.filter (·.1 = who)).map (·.2)

/-- Each caller numbers its calls apart. -/
def Numbered (r : Record Q A) : Prop := (r.flat.calls.map (·.id)).Nodup

end Record

/-- What one event of a system is to the store `port` calls. -/
def Port.seen {σ : Signature} (port : Port σ Q A) : Visible σ.In σ.Out → Option (Call Q ⊕ Reply A)
  | .input x => (port.replied x).map .inr
  | .output out => (port.call out).map .inl
  | .fire t => nomatch t

/-- A caller's part of a record, read off what crosses the boundary of the caller's system. -/
def Port.record {σ : Signature} (port : Port σ Q A) (visible : List (Visible σ.In σ.Out)) : Flat Q A :=
  visible.filterMap port.seen

/-- How long a store keeps what was committed. -/
inductive Lifetime where
  /-- Beyond every process: PostgreSQL, a file of SQLite. -/
  | durable
  /-- Until the process ends: the store in memory, SQLite's `:memory:`. -/
  | process
  deriving DecidableEq, Repr

/-- What a server says on standard error when it starts on a store of this lifetime. -/
def Lifetime.notice : Lifetime → Option String
  | .durable => none
  | .process => some "lanes: the store keeps what it commits only until this process ends"

variable [DecidableEq Q] [DecidableEq A]

/-- A run of a store that leaves this record, from `start`. A call takes effect whole, at one
moment, on the database of that moment: after it was sent, and before its reply unless it was
answered `unknown`, or not yet. A reply says what happened. A call is answered aborted, with the
reason, only if its transaction aborted so on the database of a moment before. `aborted` is what
aborted so far. -/
inductive Runs (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) (start : Db) :
    Flat Q A → World Q A → List (Nat × String) → Prop where
  | start : Runs h ctx start [] { db := start } []
  | call {r w aborted} (c : Call Q) : Runs h ctx start r w aborted →
      Runs h ctx start (r ++ [.inl c]) { w with pending := w.pending ++ [c] } aborted
  | effect {r w w' aborted} : Runs h ctx start r w aborted → w' ∈ w.effects h (fun c => [ctx c]) →
      Runs h ctx start r w' aborted
  | abort {r w aborted c why} : Runs h ctx start r w aborted → c ∈ w.pending →
      (h.txnAt (ctx c) c.request).run w.db = .error why →
      Runs h ctx start r w (aborted ++ [(c.id, why)])
  | reply {r w w' aborted} (p : Reply A) : Runs h ctx start r w aborted → w' ∈ w.answer p →
      (∀ why, p.result = .failed (.aborted why) → (p.id, why) ∈ aborted) →
      Runs h ctx start (r ++ [.inr p]) w' aborted

/-- No id is given twice: not to two calls, of whichever callers and processes, and not twice to
one. -/
def FreshIds (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) (r : Record Q A) : Prop :=
  (r.flat.calls.flatMap fun c => (ctx c).block.toList).Nodup

/-- **The contract of a store**, of a record of the calls of `h` by every caller and every
process that ever called it. Each call is given one context, and no id is given twice in all of
them. Some run of the store leaves the record: one run of a durable store, so that a call with
no reply when its process ended may yet take effect, and a run from `start` for each process of
a store that ends with its process. The programs started on one store are parts of `h`. -/
def Keeps (lifetime : Lifetime) (h : Handler Q A) (start : Db) (r : Record Q A) : Prop :=
  r.Numbered ∧ ∃ ctx : Call Q → Handler.Ctx h.ids, FreshIds h ctx r ∧
    match lifetime with
    | .durable => ∃ w aborted, Runs h ctx start r.flat w aborted
    | .process => ∀ process, ∃ w aborted, Runs h ctx start (r.ofProcess process).flat w aborted

end Lanes.Db
