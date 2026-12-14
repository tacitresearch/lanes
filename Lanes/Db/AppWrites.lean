/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Lease
public import Lanes.Db.Prune

/-!
Everything an application writes, in one record (`App.Writes`): its commands, its job workers and its prune tasks, and the one alphabet of transactions they run (`Writes.alphabet`).

Use it for an application's `writes`: its `CmdHandler` (`commands`), each `App.Worker` that works a
jobs table (`workers`, `Lanes.Db.Jobs`) and each prune task (`prunes`). `App.run` starts nothing
else, and a proof that every transaction keeps an invariant covers this one record
(`Writes.Preserves`). Instead of: a worker or a timer started beside the server, outside what the
proofs cover.
-/

@[expose] public section

namespace Lanes.App

open Lanes.Db

/-- Pure specification of a lease worker on one jobs table: its transactions are `handler`'s, and
its attempts run `workflow`. The IO that performs its outside calls is bound separately, as an
`App.BoundWorker`'s `call` (`App.Config.workers`, `App.start`). -/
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

/-- Every way an application writes to its database: the router's commands, run by `commands`,
each worker's rounds and attempts, and each prune task. `App.run` starts nothing else. -/
structure Writes (S E : Type) [DbState S] (Cmd : Type → Type) where
  commands : CmdHandler S E Cmd
  workers : List (Worker S E) := []
  prunes : List (PruneTask S E) := []

/-- Every transaction an `App.Writes` may run. -/
inductive Writes.Txn {S E : Type} [DbState S] {Cmd : Type → Type} (writes : Writes S E Cmd) :
    Type → Type where
  | command {R : Type} (c : Cmd R) : Writes.Txn writes R
  | worker {R : Type} (i : Fin writes.workers.length)
    (c : Lease.Cmd writes.workers[i].W writes.workers[i].A R) : Writes.Txn writes R
  /-- Answers the rows it deleted (`R = Nat`, as an equation so `Writes.Txn` stays in `Type`). -/
  | prune {R : Type} (i : Fin writes.prunes.length) (cutoff_ms : Int64) (deleted : Nat = R) :
    Writes.Txn writes R

/-- The one handler of every transaction of `writes`. -/
def Writes.alphabet {S E : Type} [DbState S] {Cmd : Type → Type} (writes : Writes S E Cmd) :
    CmdHandler S E writes.Txn where
  run
    | .command c => writes.commands.run c
    | .worker i c => writes.workers[i].handler.run c
    | .prune i cutoff_ms deleted => deleted ▸ writes.prunes[i].run cutoff_ms

/-- No writes (`Db.NoCmd`), for an application with no store or one that only reads. -/
def Writes.unit {S E : Type} [DbState S] : Writes S E Db.NoCmd where
  commands := { run := fun c => nomatch c }

end Lanes.App
