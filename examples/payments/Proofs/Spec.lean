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
      fun _ _ h' => h'.2.1

/-- `ShopInv` holds in every database the store reaches across every sequence of the shop's
transactions: commands, the workers', and the pruner's. -/
theorem charged_store_always (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (DbM.Store.spec (Serve.spec config stripe http poll_ms onSchedule).alphabet
      ShopDb.empty).Invariant (fun w => ShopInv w.db) :=
  App.Spec.invariant shopInv_empty (spec_keeps config stripe http poll_ms onSchedule)

/-- Every raw database the store reaches, running every transaction of the shop as SQL, stores a
`ShopDb` satisfying `ShopInv`. -/
theorem charged_sql_always (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (DbM.Store.sqlSpec (Serve.spec config stripe http poll_ms onSchedule).alphabet
      (Db.Db.empty ShopDb.schema)).Invariant
      (fun w => ∃ db : ShopDb, Tables.Rep db w.db ∧ ShopInv db) :=
  App.Spec.invariant_sql ShopDb.rep_empty shopInv_empty
    (spec_keeps config stripe http poll_ms onSchedule)

/-- Pruning touches only `placed` and `schedules`, leaving `.paid` orders untouched. -/
theorem pruneTasks_stepKeep_paid (config : Config) :
    ∀ t ∈ Serve.pruneTasks config, App.PruneStepKeeps t ShopInv PaidMonotonic := by
  intro t ht cutoff_ms m db _
  simp only [Serve.pruneTasks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · simp only [PruneTask.keys, Keys.pruneBeforeM, placed_ref, TableRef.wp_deleteWhereCount,
      ShopDb.placedRef_setMap]
    exact paidMonotonic_refl db
  · simp only [PruneTask.jobs, Jobs.Queue.pruneTerminalBeforeM, schedules_ref,
      TableRef.wp_deleteWhereCount, ShopDb.schedulesRef_setMap]
    exact paidMonotonic_refl db

/-- Each component of `Serve.spec` keeps `.paid` orders and their amounts monotonic
(`PaidMonotonic`) from every `ShopInv` state. -/
theorem spec_stepKeeps_paid (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (Serve.spec config stripe http poll_ms onSchedule).StepKeeps ShopInv PaidMonotonic where
  commands := cmdHandler_stepPreserves_paid
  workers := by
    intro w hw
    simp only [Serve.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact workerHandler_stepPreserves_paid config
    · exact scheduleWorker_stepPreserves_paid config
  prunes := pruneTasks_stepKeep_paid config

/-- Every single SQL store step of the shop satisfies `PaidMonotonic` between its pre- and
post-state `ShopDb` representations. -/
theorem paid_step_sql (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit) :
    (DbM.Store.sqlSpec (Serve.spec config stripe http poll_ms onSchedule).alphabet
      (Db.Db.empty ShopDb.schema)).StepInvariant
      (fun raw raw' =>
        ∃ db db' : ShopDb,
          Tables.Rep db raw.db ∧ Tables.Rep db' raw'.db ∧
          ShopInv db ∧ ShopInv db' ∧ PaidMonotonic db db') :=
  App.Spec.stepInvariant_sql ShopDb.rep_empty shopInv_empty
    (spec_keeps config stripe http poll_ms onSchedule)
    (spec_stepKeeps_paid config stripe http poll_ms onSchedule)
    (hcrashT := fun s _ => paidMonotonic_refl s)

/-- Across any multi-step SQL history of commits and crashes from any reachable raw database
storing a `ShopInv` state where order `id` is `.paid`, the resulting raw database still stores
order `id` as `.paid` with the exact same `amount`. -/
theorem paid_monotonic_sql (config : Config) (stripe : Stripe.Account)
    (http : Http.Client.Config) (poll_ms : Nat)
    (onSchedule : Lease.Call String → Std.Async.Async Unit)
    {raw raw' : DbM.Store.Snapshot Db.Db}
    {ls : List (DbM.Store.Event (Serve.spec config stripe http poll_ms onSchedule).Txn)}
    (hmtr : (DbM.Store.sqlSpec (Serve.spec config stripe http poll_ms onSchedule).alphabet
      (Db.Db.empty ShopDb.schema)).MTr raw ls raw')
    {db : ShopDb} (hR : Tables.Rep db raw.db) (hI : ShopInv db)
    {id : Int64} {o : Order} (hget : db.orders.get id = some o) (hpaid : o.status = .paid) :
    ∃ db' : ShopDb, Tables.Rep db' raw'.db ∧ ShopInv db' ∧
      ∃ o' : Order, db'.orders.get id = some o' ∧ o'.status = .paid ∧ o'.amount = o.amount := by
  obtain ⟨db', hR', hI', hmono⟩ :=
    App.Spec.mtr_sql
      (spec_keeps config stripe http poll_ms onSchedule)
      (spec_stepKeeps_paid config stripe http poll_ms onSchedule)
      (fun _ h => h)
      (fun s _ => paidMonotonic_refl s)
      (fun s _ => paidMonotonic_refl s)
      (fun _ _ _ => paidMonotonic_trans)
      hmtr hR hI
  exact ⟨db', hR', hI', hmono id o hget hpaid⟩

end Shop
