/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Charged
import Shop.Web
import Lanes.Check.ServiceSound

/-! Everything the shop writes with keeps every order with its charge: its router's commands, its charge worker's claims and finishes with `onChargeFinished` and `onChargeAnswered`, and its pruner's tasks, in every database the store may hold. -/

namespace Shop

open Lanes Lanes.Db

/-- **Pruning keeps every order charged**: each transaction of `Shop.pruneTasks` keeps `ShopInv`,
whatever its cutoff. -/
theorem pruneTasks_preserve (config : Config) :
    ∀ t ∈ pruneTasks config, Db.PruneTask.Preserves t ShopInv := by
  intro t ht cutoff_ms m db h
  simp only [pruneTasks, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  show (placed.pruneBefore cutoff_ms).wp _ m db
  rw [placed.wp_pruneBefore]
  exact h

/-- Each component of `Shop.spec` keeps `ShopInv`: the router's commands, the charge worker, and
the prune task. -/
theorem spec_preserves (config : Config) :
    (spec config).Preserves ShopInv where
  commands := cmdHandler_preserves
  workers := by
    intro w hw
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact workerHandler_preserves config
  prunes := pruneTasks_preserve config

/-- **Every order is charged**, in every database a transaction of the shop leaves. -/
theorem charged_preserves (config : Config)
    {R : Type} (txn : (spec config).Txn R) :
    ∀ m db, ShopInv db →
      ((spec config).alphabet.run txn).wp
        (fun _ db' => Charged db') m db :=
  fun m db h =>
    DbM.wp_mono (App.Spec.preserves (spec_preserves config) txn m db h)
      fun _ _ h' => h'.2.1

/-- `ShopInv` holds in every database the store reaches across every sequence of the shop's
transactions: commands, the workers', and the pruner's. -/
theorem charged_store_always (config : Config) :
    (DbM.Semantics.spec (spec config).alphabet
      ShopDb.empty).Invariant (fun w => ShopInv w.db) :=
  App.Spec.invariant shopInv_empty (spec_preserves config)

/-- Every raw database the store reaches, running every transaction of the shop as SQL, stores a
`ShopDb` satisfying `ShopInv`. -/
theorem charged_sql_always (config : Config) :
    (DbM.Semantics.sqlSpec (spec config).alphabet
      (Db.Sql.State.empty ShopDb.schema)).Invariant
      (fun w => ∃ db : ShopDb, DbState.Stores w.db db ∧ ShopInv db) :=
  App.Spec.invariant_sql ShopDb.stores_empty shopInv_empty
    (spec_preserves config)

/-- Pruning touches only `placed`, leaving `.paid` orders untouched. -/
theorem pruneTasks_stepPreserve_paid (config : Config) :
    ∀ t ∈ pruneTasks config, Db.PruneTask.StepPreserves t ShopInv PaidMonotonic := by
  intro t ht cutoff_ms m db _
  simp only [pruneTasks, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  show (placed.pruneBefore cutoff_ms).wp _ m db
  rw [placed.wp_pruneBefore]
  exact paidMonotonic_refl db

/-- Each component of `Shop.spec` keeps `.paid` orders and their amounts monotonic
(`PaidMonotonic`) from every `ShopInv` state. -/
theorem spec_stepPreserves_paid (config : Config) :
    (spec config).StepPreserves ShopInv PaidMonotonic where
  commands := cmdHandler_stepPreserves_paid
  workers := by
    intro w hw
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact workerHandler_stepPreserves_paid config
  prunes := pruneTasks_stepPreserve_paid config

/-- Every single SQL store step of the shop satisfies `PaidMonotonic` between its pre- and
post-state `ShopDb` representations. -/
theorem paid_step_sql (config : Config) :
    (DbM.Semantics.sqlSpec (spec config).alphabet
      (Db.Sql.State.empty ShopDb.schema)).StepInvariant
      (fun raw raw' =>
        ∃ db db' : ShopDb,
          DbState.Stores raw.db db ∧ DbState.Stores raw'.db db' ∧
          ShopInv db ∧ ShopInv db' ∧ PaidMonotonic db db') :=
  App.Spec.stepInvariant_sql ShopDb.stores_empty shopInv_empty
    (spec_preserves config)
    (spec_stepPreserves_paid config)
    (hcrashT := fun s _ => paidMonotonic_refl s)

/-- Across any multi-step SQL history of commits and crashes from any reachable raw database
storing a `ShopInv` state where order `id` is `.paid`, the resulting raw database still stores
order `id` as `.paid` with the exact same `amount`. -/
theorem paid_monotonic_sql (config : Config)
    {raw raw' : DbM.Semantics.Snapshot Db.Sql.State}
    {ls : List (DbM.Semantics.Event (spec config).Txn)}
    (hmtr : (DbM.Semantics.sqlSpec (spec config).alphabet
      (Db.Sql.State.empty ShopDb.schema)).MTr raw ls raw')
    {db : ShopDb} (hR : DbState.Stores raw.db db) (hI : ShopInv db)
    {id : Int64} {o : Order} (hget : db.orders.get id = some o) (hpaid : o.status = .paid) :
    ∃ db' : ShopDb, DbState.Stores raw'.db db' ∧ ShopInv db' ∧
      ∃ o' : Order, db'.orders.get id = some o' ∧ o'.status = .paid ∧ o'.amount = o.amount := by
  obtain ⟨db', hR', hI', hmono⟩ :=
    App.Spec.mtr_sql
      (spec_preserves config)
      (spec_stepPreserves_paid config)
      (fun _ h => h)
      (fun s _ => paidMonotonic_refl s)
      (fun s _ => paidMonotonic_refl s)
      (fun _ _ _ => paidMonotonic_trans)
      hmtr hR hI
  exact ⟨db', hR', hI', hmono id o hget hpaid⟩

/-- **`ShopInv` holds across `Check.Service.ofApp` (`Shop.shopInv_ofApp`)**: HTTP requests through
`Web.router`, the `Shop.spec` charge worker, and the `Shop.pruneTasks` pruner preserve `ShopInv`
under arbitrary interleavings, crashes, store failures, and late `COMMIT`s. -/
theorem shopInv_ofApp {R D OE : Type} (config : Config) (settings : Web.Settings)
   
    (initDb : ShopDb) (requests : List Http.Request) (observe : Http.Response → R)
    (scenario : Check.Service.Scenario ShopDb := {})
    (outside : Model.Rpc.Server D (Check.Service.AppCall (spec config) Empty)
      (Check.Service.AppReply (spec config) Empty) OE :=
      by exact Model.Rpc.Server.any _ _)
    (answers : D → Nat → List (Check.Service.AppReply (spec config) Empty) := fun _ _ => [])
    (hinit : ShopInv initDb) :
    (Check.Service.model (Check.Service.ofApp (spec config) (Web.router config settings)
      initDb requests observe scenario outside answers)).toSpec.Invariant (fun s => ShopInv s.db) :=
  Check.Service.ofApp_invariant (spec config) (Web.router config settings) initDb requests
    observe scenario outside answers hinit (spec_preserves config)

end Shop
