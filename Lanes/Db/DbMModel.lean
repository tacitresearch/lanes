/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM
public import Lanes.Model.Spec
public import Lanes.Outside.Basic

/-!
# `SERIALIZABLE` `DbM` store models (`Store.spec`, `Store.sqlSpec`, and executable `Store.outside`)

Models a real `SERIALIZABLE` `DbM` store with arbitrary interleaved commands, serialization retries
and failures (`Outcome.failed`), typed domain aborts (`Outcome.aborted`), lost `COMMIT`s
(`Outcome.unknown` that may take effect late or never), and crash/restart recovery preserving the
durable committed state.

- `Store.spec` and `Store.sqlSpec` operate directly on any indexed GADT `CmdHandlerE S E Cmd`
  (respectively via pure `DbM.run` and via raw SQL execution `DbM.runViaSql`), for store-level
  all-runs invariant proofs (`Lanes/Db/DbMStoreSound.lean`).
- `Store.outside` and `Store.samples` provide the executable `Outside` environment for exhaustive
  model checking and reproducible DST with shrinking (`Lanes/Db/DbMCheck.lean`).
-/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Model

namespace Store

/-! ## Polymorphic GADT `SERIALIZABLE` store specification (`Store.spec` & `Store.sqlSpec`) -/

/-- A submitted command of arbitrary return type `R`, tagged with its call id. -/
inductive PackedCmd (Cmd : Type → Type) : Type 1 where
  | mk {R : Type} (id : Nat) (cmd : Cmd R) : PackedCmd Cmd

/-- A completed command's outcome waiting to be delivered to its caller. -/
inductive PackedOutcome (E : Type) : Type 1 where
  | mk {R : Type} (id : Nat) (outcome : Outcome E R) : PackedOutcome E

/-- Store state across concurrent callers, retries, lost commits, and crashes. -/
structure Snapshot (S E : Type) (Cmd : Type → Type) : Type 1 where
  /-- Durable committed database state (survives crashes and restarts). -/
  db : S
  /-- Commands sent and not yet committed, aborted, failed, or lost. -/
  pending : List (PackedCmd Cmd) := []
  /-- Commands that have already committed or aborted, awaiting reply delivery. -/
  done : List (PackedOutcome E) := []
  /-- Commands answered `.unknown` before taking effect (may still commit later, or never). -/
  lost : List (PackedCmd Cmd) := []
  /-- Number of crashes/restarts observed so far. -/
  crashes : Nat := 0

/-- Store transition events for an indexed GADT `Cmd : Type → Type`. -/
inductive Event (E : Type) (Cmd : Type → Type) : Type 1 where
  | send {R : Type} (id : Nat) (cmd : Cmd R)
  | commitPending {R : Type} (id : Nat) (cmd : Cmd R) (m : Moment) (ids : Nat → Int64)
  | abortPending {R : Type} (id : Nat) (cmd : Cmd R) (m : Moment) (ids : Nat → Int64) (e : E)
  | failPending {R : Type} (id : Nat) (cmd : Cmd R) (why : Failure)
  | losePending {R : Type} (id : Nat) (cmd : Cmd R)
  | commitLost {R : Type} (id : Nat) (cmd : Cmd R) (m : Moment) (ids : Nat → Int64)
  | dropLost {R : Type} (id : Nat) (cmd : Cmd R)
  | deliver {R : Type} (id : Nat) (outcome : Outcome E R)
  | loseReply {R : Type} (id : Nat) (outcome : Outcome E R)
  | crash (inFlightLost : List (PackedCmd Cmd))

/-- Nondeterministic removal of one matching element from a list. -/
inductive RemoveOne {α : Type u} (x : α) : List α → List α → Prop where
  | head (xs : List α) : RemoveOne x (x :: xs) xs
  | tail (y : α) {xs ys : List α} : RemoveOne x xs ys → RemoveOne x (y :: xs) (y :: ys)

/-- Single-step relation of a `SERIALIZABLE` `DbM` store executing `h : CmdHandlerE S E Cmd` via
`DbM.run`, admitting concurrent interleavings, retries/failures, typed aborts, lost commits, and
crashes. -/
inductive Step {S E : Type} {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) :
    Snapshot S E Cmd → Event E Cmd → Snapshot S E Cmd → Prop where
  | send {w : Snapshot S E Cmd} {R : Type} (id : Nat) (cmd : Cmd R) :
      Step h w (.send id cmd) { w with pending := w.pending ++ [.mk id cmd] }
  | commitPending {w : Snapshot S E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {a : R} {db' : S} {n' : Nat} :
      RemoveOne (.mk id cmd) w.pending rest →
      (h.run cmd).run m ids 0 w.db = .ok (a, db', n') →
      Step h w (.commitPending id cmd m ids)
        { w with db := db', pending := rest, done := w.done ++ [.mk id (.ok a)] }
  | abortPending {w : Snapshot S E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {e : E} :
      RemoveOne (.mk id cmd) w.pending rest →
      (h.run cmd).run m ids 0 w.db = .error e →
      Step h w (.abortPending id cmd m ids e)
        { w with pending := rest, done := w.done ++ [.mk id (.aborted e)] }
  | failPending {w : Snapshot S E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {why : Failure} {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.pending rest →
      Step h w (.failPending id cmd why) { w with pending := rest }
  | losePending {w : Snapshot S E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.pending rest →
      Step h w (.losePending id cmd)
        { w with pending := rest, lost := w.lost ++ [.mk id cmd] }
  | commitLost {w : Snapshot S E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {a : R} {db' : S} {n' : Nat} :
      RemoveOne (.mk id cmd) w.lost rest →
      (h.run cmd).run m ids 0 w.db = .ok (a, db', n') →
      Step h w (.commitLost id cmd m ids) { w with db := db', lost := rest }
  | dropLost {w : Snapshot S E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.lost rest →
      Step h w (.dropLost id cmd) { w with lost := rest }
  | deliver {w : Snapshot S E Cmd} {R : Type} {id : Nat} {outcome : Outcome E R}
      {rest : List (PackedOutcome E)} :
      RemoveOne (.mk id outcome) w.done rest →
      Step h w (.deliver id outcome) { w with done := rest }
  | loseReply {w : Snapshot S E Cmd} {R : Type} {id : Nat} {outcome : Outcome E R}
      {rest : List (PackedOutcome E)} :
      RemoveOne (.mk id outcome) w.done rest →
      Step h w (.loseReply id outcome) { w with done := rest }
  | crash {w : Snapshot S E Cmd} (inFlightLost : List (PackedCmd Cmd)) :
      (∀ c, c ∈ inFlightLost → c ∈ w.pending) →
      Step h w (.crash inFlightLost)
        { db := w.db, pending := [], done := [], lost := w.lost ++ inFlightLost,
          crashes := w.crashes + 1 }

/-- Store-level `Lanes.Model.Spec` for `h : CmdHandlerE S E Cmd` starting from `initDb`. -/
def spec {S E : Type} {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) (initDb : S) :
    Spec (Snapshot S E Cmd) (Event E Cmd) where
  init w := w = { db := initDb }
  Tr := Step h

/-- Single-step relation of the SQL-executing `SERIALIZABLE` store: executes every `DbM` command
purely via `DbM.runViaSql` on raw `Db` (ignoring `op.eval`), under the exact same concurrency,
retry, typed-abort, lost-commit, and crash fault model as `Step`. -/
inductive SqlStep {S E : Type} {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) :
    Snapshot Db E Cmd → Event E Cmd → Snapshot Db E Cmd → Prop where
  | send {w : Snapshot Db E Cmd} {R : Type} (id : Nat) (cmd : Cmd R) :
      SqlStep h w (.send id cmd) { w with pending := w.pending ++ [.mk id cmd] }
  | commitPending {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {a : R} {raw' : Db} {n' : Nat} :
      RemoveOne (.mk id cmd) w.pending rest →
      (h.run cmd).runViaSql m ids 0 w.db = .ok (a, raw', n') →
      SqlStep h w (.commitPending id cmd m ids)
        { w with db := raw', pending := rest, done := w.done ++ [.mk id (.ok a)] }
  | abortPending {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {e : E} :
      RemoveOne (.mk id cmd) w.pending rest →
      (h.run cmd).runViaSql m ids 0 w.db = .error (.aborted e) →
      SqlStep h w (.abortPending id cmd m ids e)
        { w with pending := rest, done := w.done ++ [.mk id (.aborted e)] }
  | failPending {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {why : Failure} {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.pending rest →
      SqlStep h w (.failPending id cmd why) { w with pending := rest }
  | losePending {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.pending rest →
      SqlStep h w (.losePending id cmd)
        { w with pending := rest, lost := w.lost ++ [.mk id cmd] }
  | commitLost {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {m : Moment} {ids : Nat → Int64} {rest : List (PackedCmd Cmd)} {a : R} {raw' : Db} {n' : Nat} :
      RemoveOne (.mk id cmd) w.lost rest →
      (h.run cmd).runViaSql m ids 0 w.db = .ok (a, raw', n') →
      SqlStep h w (.commitLost id cmd m ids) { w with db := raw', lost := rest }
  | dropLost {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {cmd : Cmd R}
      {rest : List (PackedCmd Cmd)} :
      RemoveOne (.mk id cmd) w.lost rest →
      SqlStep h w (.dropLost id cmd) { w with lost := rest }
  | deliver {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {outcome : Outcome E R}
      {rest : List (PackedOutcome E)} :
      RemoveOne (.mk id outcome) w.done rest →
      SqlStep h w (.deliver id outcome) { w with done := rest }
  | loseReply {w : Snapshot Db E Cmd} {R : Type} {id : Nat} {outcome : Outcome E R}
      {rest : List (PackedOutcome E)} :
      RemoveOne (.mk id outcome) w.done rest →
      SqlStep h w (.loseReply id outcome) { w with done := rest }
  | crash {w : Snapshot Db E Cmd} (inFlightLost : List (PackedCmd Cmd)) :
      (∀ c, c ∈ inFlightLost → c ∈ w.pending) →
      SqlStep h w (.crash inFlightLost)
        { db := w.db, pending := [], done := [], lost := w.lost ++ inFlightLost,
          crashes := w.crashes + 1 }

/-- SQL-level store `Spec` running every `DbM` command via `DbM.runViaSql` from raw `initRaw`. -/
def sqlSpec {S E : Type} {Cmd : Type → Type} (h : CmdHandlerE S E Cmd) (initRaw : Db) :
    Spec (Snapshot Db E Cmd) (Event E Cmd) where
  init w := w = { db := initRaw }
  Tr := SqlStep h

/-! ## Executable `Outside` model for `DbM` model checking & DST -/

/-- A call's execution context: `Moment` and deterministic base id for `freshId`. -/
structure CallCtx where
  moment : Moment := {}
  baseId : Int64 := 1
  deriving DecidableEq, Repr, Hashable

/-- Reply returned by the executable `DbM` store `Outside`: call id paired with 4-way `Outcome`. -/
structure Reply (E A : Type) where
  id : Nat
  outcome : Outcome E A
  deriving DecidableEq, Repr, Hashable

/-- Port connecting a `Process` to the executable `DbM` store `Outside`. -/
structure Port (In Out E Q A : Type) where
  call : Out → Option (Call Q)
  reply : Reply E A → In
  replied : In → Option (Reply E A)

/-- Bounds for the executable `DbM` store `Outside`. -/
structure Config where
  calls_max : Nat := 4
  deriving DecidableEq, Repr, Hashable

/-- One possible database state consistent with the replies observed so far. -/
structure World (S E Q A : Type) where
  db : S
  pending : List (Call Q) := []
  done : List (Nat × Outcome E A) := []
  lost : List (Call Q) := []
  refused : List Nat := []
  deriving DecidableEq, Hashable

/-- Nondeterministic set of worlds consistent with the trace observed so far. -/
structure State (S E Q A : Type) where
  worlds : List (World S E Q A)
  deriving DecidableEq, Hashable

/-- Deterministic `CallCtx` assigning each call `c` its own disjoint id block of stride `256`. -/
def ownCtx {Q : Type} (c : Call Q) : List CallCtx :=
  [{ moment := { now_ms := c.id * 1000, seed := UInt64.ofNat c.id },
     baseId := Int64.ofNat (c.id * 256 + 1) }]

namespace World

variable {S E Q A : Type} [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]

/-- Run one `TxnME` at `ctx` using lazy `IdMemo` allocation from `ctx.baseId`. -/
def runAt (txn : TxnME S E A) (ctx : CallCtx) (db : S) : Except E (A × S × Nat) :=
  (txn.runMemo ctx.moment { next := ctx.baseId } 0 db).1

/-- Worlds reached after one pending or lost call executes serially at one of its contexts.
Committed calls update `db` and record `.ok a`; aborted calls keep `db` unchanged and record
`.aborted e` (for pending calls) or drop cleanly (for lost calls). -/
def effects (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx)
    (w : World S E Q A) : List (World S E Q A) :=
  (w.pending.flatMap fun c => (ctxs c).map fun ctx =>
      match runAt (exec c.request) ctx w.db with
      | .ok (a, db', _) =>
        { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, .ok a)] }
      | .error e =>
        { w with pending := w.pending.erase c, done := w.done ++ [(c.id, .aborted e)] })
    ++ w.lost.flatMap fun c => (ctxs c).filterMap fun ctx =>
      match runAt (exec c.request) ctx w.db with
      | .ok (_, db', _) => some { w with db := db', lost := w.lost.erase c }
      | .error _ => none

/-- Every world reachable by letting pending or lost calls take effect in any serial order. -/
def expand (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) :
    Nat → World S E Q A → List (World S E Q A)
  | 0, w => [w]
  | fuel + 1, w => w :: (w.effects exec ctxs).flatMap (expand exec ctxs fuel)

def fuel (w : World S E Q A) : Nat := w.pending.length + w.lost.length

/-- Worlds admitting `r` right now, before any further call takes effect. -/
def answer (w : World S E Q A) (r : Reply E A) : List (World S E Q A) :=
  let pending := w.pending.find? (·.id == r.id)
  match r.outcome with
  | .ok a =>
    if w.done.contains (r.id, .ok a) then [{ w with done := w.done.erase (r.id, .ok a) }] else []
  | .aborted e =>
    if w.done.contains (r.id, .aborted e) then
      [{ w with done := w.done.erase (r.id, .aborted e) }]
    else []
  | .failed _ =>
    if w.refused.contains r.id then [{ w with refused := w.refused.erase r.id }]
    else match pending with
      | some c => [{ w with pending := w.pending.erase c }]
      | none => []
  | .unknown _ =>
    match pending, w.done.find? (·.1 == r.id) with
    | some c, _ => [{ w with pending := w.pending.erase c, lost := w.lost ++ [c] }]
    | none, some d => [{ w with done := w.done.erase d }]
    | none, none =>
      if w.refused.contains r.id then [{ w with refused := w.refused.erase r.id }] else []

def send (cfg : Config) (w : World S E Q A) (c : Call Q) : World S E Q A :=
  if w.pending.length + w.lost.length < cfg.calls_max then { w with pending := w.pending ++ [c] }
  else { w with refused := w.refused ++ [c.id] }

end World

variable {S E Q A : Type} [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]

def State.allow (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx)
    (s : State S E Q A) (r : Reply E A) : Option (State S E Q A) :=
  let worlds := List.eraseDups
    (s.worlds.flatMap fun w => (w.expand exec ctxs w.fuel).flatMap (·.answer r))
  if worlds.isEmpty then none else some { worlds }

def State.observe (cfg : Config) (s : State S E Q A) (c : Call Q) : State S E Q A :=
  { worlds := s.worlds.map (·.send cfg c) }

/-- Executable `Outside` for a `DbM` store starting from typed `start : S`. -/
def outside {In Out : Type} (cfg : Config) (exec : Q → TxnME S E A) (start : S)
    (port : Port In Out E Q A) (ctxs : Call Q → List CallCtx := ownCtx) :
    Outside In Out (State S E Q A) where
  init := { worlds := [{ db := start }] }
  allow s x := (port.replied x).bind (s.allow exec ctxs)
  observe s out := match port.call out with
    | some c => s.observe cfg c
    | none => s

/-- Replies the `DbM` store may deliver now, for `Check.search` and `Check.dstWithRole`. -/
def samples {In Out : Type} [BEq In] (exec : Q → TxnME S E A) (port : Port In Out E Q A)
    (failures losses : Bool) (s : State S E Q A)
    (ctxs : Call Q → List CallCtx := ownCtx) : List In :=
  List.eraseDups (s.worlds.flatMap fun w => (w.expand exec ctxs w.fuel).flatMap fun w =>
    let done := w.done.flatMap fun (id, out) =>
      ([out] ++ (if losses then [Outcome.unknown "commit outcome unknown"] else [])).map
        fun outcome => (id, outcome)
    let pending := w.pending.flatMap fun c =>
      ((if failures then [Outcome.failed Failure.conflict.describe] else []) ++
       (if losses then [Outcome.unknown "commit outcome unknown"] else [])).map
        fun outcome => (c.id, outcome)
    let refused := w.refused.map fun id => (id, Outcome.failed Failure.unavailable.describe)
    (done ++ pending ++ refused).map fun (id, outcome) => port.reply { id, outcome })

end Store

end Lanes.Db.DbM
