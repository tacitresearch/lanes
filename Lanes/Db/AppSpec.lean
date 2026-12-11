/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Lease
public import Lanes.Db.Prune

/-! Everything an application writes, in one record (`App.Spec`): its commands, its job workers and its prune tasks, and the one alphabet of transactions they run (`Spec.alphabet`). -/

@[expose] public section

namespace Lanes.App

open Lanes.Db

/-- Pure specification of a lease worker on one jobs table: its transactions are `handler`'s, and
its attempts run `program`. The IO adapter performing outside calls is bound separately at
`App.start` / `App.Config.workerCall`. -/
structure Worker (S E : Type) [DbState S] where
  W : Type
  A : Type
  [decW : DecidableEq W]
  [hashW : Hashable W]
  [decA : DecidableEq A]
  [hashA : Hashable A]
  queue : Jobs.Queue S W
  lease : Lease.Config A
  onEnd : Jobs.Ending W → TxnM S E Unit := fun _ => pure ()
  onAnswer : Jobs.Job W → A → Jobs.Verdict → TxnM S E Unit := fun _ _ _ => pure ()
  poll_ms : Nat := 1000

attribute [instance] Worker.decW Worker.hashW Worker.decA Worker.hashA

namespace Worker

variable {S E : Type} [DbState S]

def handler (w : Worker S E) : CmdHandler S E (Lease.Cmd w.W w.A) :=
  Lease.cmdHandler w.queue w.lease.jobs w.onEnd w.onAnswer

def workflow (w : Worker S E) (start : Lease.Start w.W) :
    Workflow S E (Lease.Call w.W) w.A (Lease.Result w.W) :=
  Lease.workflow w.queue w.lease w.onEnd start w.onAnswer

end Worker

/-- Every way an application writes: the router's commands run by `handler`, each worker's
rounds and attempts, and each prune task. `App.run` starts nothing else. -/
structure Spec (S E : Type) [DbState S] (Cmd : Type → Type) where
  handler : CmdHandler S E Cmd
  workers : List (Worker S E) := []
  prunes : List (PruneTask S E) := []

/-- Every transaction a `Spec` may run. -/
inductive Spec.Txn {S E : Type} [DbState S] {Cmd : Type → Type} (spec : Spec S E Cmd) :
    Type → Type where
  | command {R : Type} (c : Cmd R) : Spec.Txn spec R
  | worker {R : Type} (i : Fin spec.workers.length)
    (c : Lease.Cmd spec.workers[i].W spec.workers[i].A R) : Spec.Txn spec R
  /-- Answers the rows it deleted (`R = Nat`, as an equation so `Spec.Txn` stays in `Type`). -/
  | prune {R : Type} (i : Fin spec.prunes.length) (cutoff_ms : Int64) (deleted : Nat = R) :
    Spec.Txn spec R

/-- The one handler of every transaction of `spec`. -/
def Spec.alphabet {S E : Type} [DbState S] {Cmd : Type → Type} (spec : Spec S E Cmd) :
    CmdHandler S E spec.Txn where
  run
    | .command c => spec.handler.run c
    | .worker i c => spec.workers[i].handler.run c
    | .prune i cutoff_ms deleted => deleted ▸ spec.prunes[i].run cutoff_ms

/-- Empty write specification (`Db.NoCmd`) for store-less or read-only applications. -/
def Spec.unit {S E : Type} [DbState S] : Spec S E Db.NoCmd where
  handler := { run := fun c => nomatch c }

end Lanes.App
