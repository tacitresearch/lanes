/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Serve
import Proofs.Charged

/-! Everything the shop writes with keeps every order with its charge: its router's commands, its charge worker's claims and finishes with `onChargeFinished` and `onChargeAnswered`, and its pruner's tasks, in every database the store may hold. -/

namespace Shop

open Lanes Lanes.Db

/-- **Pruning keeps every order charged**: each transaction of `Serve.pruneTasks` keeps `ShopInv`,
whatever its cutoff. -/
theorem pruneTasks_keep (config : Config) :
    ∀ t ∈ Serve.pruneTasks config, App.PruneKeeps t ShopInv := by
  intro t ht cutoff_ms m db h
  simp only [Serve.pruneTasks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · simp only [PruneTask.keys, Keys.pruneBeforeM, placed_ref, TableRef.wp_deleteWhereCount,
      ShopDb.placedRef_setMap]
    exact h
  · simp only [PruneTask.jobs, Jobs.Queue.pruneTerminalBeforeM, schedules_ref,
      TableRef.wp_deleteWhereCount, ShopDb.schedulesRef_setMap]
    exact h

/-- Each component of `Serve.spec` keeps `ShopInv`: the router's commands, both workers, and
every prune task. -/
theorem spec_keeps (config : Config) (stripe : Stripe.Account) (http : Http.Client.Config)
    (poll_ms : Nat) (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (Serve.spec config stripe http poll_ms onSchedule).Keeps ShopInv where
  commands := cmdHandler_preserves
  workers := by
    intro w hw
    simp only [Serve.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact workerHandler_preserves config
    · exact scheduleWorker_preserves config
  prunes := pruneTasks_keep config

/-- **Every order is charged**, in every database a transaction of the shop leaves. -/
theorem charged_preserves (config : Config) (stripe : Stripe.Account) (http : Http.Client.Config)
    (poll_ms : Nat) (onSchedule : Lease.Call String → Std.Async.Async Unit)
    {R : Type} (txn : (Serve.spec config stripe http poll_ms onSchedule).Txn R) :
    ∀ m db, ShopInv db →
      ((Serve.spec config stripe http poll_ms onSchedule).alphabet.run txn).wp
        (fun _ db' => Charged db') m db :=
  fun m db h =>
    DbM.wp_mono (App.Spec.preserves (spec_keeps config stripe http poll_ms onSchedule) txn m db h)
      fun _ _ h' => h'.2

/-- `AllKeyed ∧ Charged` holds in every database the store reaches across every sequence of the
shop's transactions: commands, the workers', and the pruner's. -/
theorem charged_store_always (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (DbM.Store.spec (Serve.spec config stripe http poll_ms onSchedule).alphabet
      ShopDb.empty).Invariant (fun w => ShopInv w.db) :=
  App.Spec.invariant shopInv_empty (spec_keeps config stripe http poll_ms onSchedule)

/-- Every raw database the store reaches, running every transaction of the shop as SQL, stores a
`ShopDb` satisfying `AllKeyed ∧ Charged`. -/
theorem charged_sql_always (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (DbM.Store.sqlSpec (Serve.spec config stripe http poll_ms onSchedule).alphabet
      (Db.Db.empty ShopDb.schema)).Invariant
      (fun w => ∃ db : ShopDb, Tables.Rep db w.db ∧ ShopInv db) :=
  App.Spec.invariant_sql ShopDb.rep_empty shopInv_empty
    (spec_keeps config stripe http poll_ms onSchedule)

end Shop
