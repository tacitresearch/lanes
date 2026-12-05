/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics.JobContract
import Proofs.Domain

/-! An order placed has its charge attempted at least once. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- Order `o` is in the orders table. -/
def Placed (o : Int64) (db : Db) : Prop :=
  ∃ x ∈ db.rows orders.table.name, orders.table.keyOf x = [.int o]

/-- No two charges have one id, and every order has the charge of its id. -/
def Charged (db : Db) : Prop :=
  charges.Functional db ∧ ∀ o, Placed o db → ∃ j ∈ charges.jobs db, j.id = o

/-- An operation that adds no order. -/
def AddsNoOrder (o : Op) : Prop :=
  o.table.name = orders.table.name →
    o.table = orders.table ∧ (∀ r, o ≠ .insert o.table r) ∧ ∀ r, o ≠ .upsert o.table r

theorem placed_of_update {row : Row} {rows : List Row} {x : Row}
    (hx : x ∈ ((Op.update orders.table row).onRows rows).2) : ∃ y ∈ rows, orders.table.keyOf y = orders.table.keyOf x := by
  simp only [Op.onRows] at hx
  split at hx
  · exact ⟨x, hx, rfl⟩
  · next hc =>
    have hany : rows.any (orders.table.hasKey (orders.table.keyOf row)) = true := by
      revert hc; cases rows.any (orders.table.hasKey (orders.table.keyOf row)) <;> simp
    obtain ⟨y, hy, hyk⟩ := List.any_eq_true.mp hany
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx
    split at hzx
    · subst hzx
      exact ⟨y, hy, by simpa [Table.hasKey] using hyk⟩
    · subst hzx; exact ⟨z, hz, rfl⟩

theorem placed_of_apply {op : Op} (hop : AddsNoOrder op) {db : Db} {r : op.Ret} {db' : Db}
    (ha : op.apply db = .ok (r, db')) {o : Int64} (h : Placed o db') : Placed o db := by
  obtain ⟨x, hx, hkey⟩ := h
  rw [Op.rows_apply op ha] at hx
  split at hx
  · next hw =>
    obtain ⟨-, hname⟩ := hw
    obtain ⟨htable, hins, hups⟩ := hop hname.symm
    rw [← hname] at hx
    cases op with
    | get t k => exact ⟨x, hx, hkey⟩
    | getForUpdate t k => exact ⟨x, hx, hkey⟩
    | scan s => exact ⟨x, hx, hkey⟩
    | count s => exact ⟨x, hx, hkey⟩
    | scanCols s cs => exact ⟨x, hx, hkey⟩
    | insert t row => exact absurd rfl (hins row)
    | upsert t row => exact absurd rfl (hups row)
    | delete t k =>
      rcases Op.onRows_sub _ _ x hx with h | h
      · exact ⟨x, h, hkey⟩
      · cases h
    | update t row =>
      simp only [Op.table] at htable
      subst htable
      obtain ⟨y, hy, hyk⟩ := placed_of_update hx
      exact ⟨y, hy, hyk.trans hkey⟩
  · exact ⟨x, hx, hkey⟩

/-- A transaction that adds no order adds no order. -/
theorem placed_of_run {α : Type} {t : Txn α} (ht : t.All AddsNoOrder) {db : Db} {a : α} {db' : Db}
    (hrun : t.run db = .ok (a, db')) {o : Int64} (h : Placed o db') : Placed o db :=
  ht.keeps (I := fun d => Placed o d → Placed o db)
    (fun _ hop _ _ _ hI ha hP => hI (placed_of_apply hop ha hP)) db a db' id hrun h

/-- A job of an id the table has, a transaction that keeps the table keeps. -/
theorem job_kept {α : Type} {t : Txn α} (ht : charges.Keeps t) {db : Db} {a : α} {db' : Db}
    (hF : charges.Functional db) (hrun : t.run db = .ok (a, db')) {k : Int64}
    (h : ∃ j ∈ charges.jobs db, j.id = k) : ∃ j ∈ charges.jobs db', j.id = k := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨j', hj', hid, -⟩ := (ht db a db' hF hrun).2 j.run j.work (Queue.has_of_mem hj)
  exact ⟨j', hj', hid⟩

/-- A transaction that keeps the table and adds no order keeps every order charged. -/
theorem charged_of_run {α : Type} {t : Txn α} (hkeeps : charges.Keeps t) (hadds : t.All AddsNoOrder)
    {db : Db} {a : α} {db' : Db} (hC : Charged db) (hrun : t.run db = .ok (a, db')) : Charged db' :=
  ⟨(hkeeps db a db' hC.1 hrun).1, fun o hP =>
    job_kept hkeeps hC.1 hrun (hC.2 o (placed_of_run hadds hrun hP))⟩

/-! ## Placing an order -/

/-- A transaction keeps `I`. -/
def KeepsI {α : Type} (I : Db → Prop) (t : Txn α) : Prop :=
  ∀ db a db', I db → t.run db = .ok (a, db') → I db'

theorem KeepsI.bind {α β : Type} {I : Db → Prop} {t : Txn α} {f : α → Txn β} (ht : KeepsI I t)
    (hf : ∀ a, KeepsI I (f a)) : KeepsI I (t.bind f) := fun db _ db' hI hrun => by
  obtain ⟨a, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  exact hf a db₁ _ db' (ht db a db₁ hI h₁) h₂

theorem KeepsI.pure {α : Type} {I : Db → Prop} (a : α) : KeepsI I (Txn.pure a) := fun _ _ _ hI h => by
  simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ hI

theorem KeepsI.abort {α : Type} {I : Db → Prop} (why : String) : KeepsI I (Txn.abort why : Txn α) :=
  fun _ _ _ _ h => by simp at h

theorem KeepsI.of_all {α : Type} {I : Db → Prop} {P : Op → Prop} {t : Txn α} (ht : t.All P)
    (hP : ∀ o, P o → ∀ db r db', I db → o.apply db = .ok (r, db') → I db') : KeepsI I t :=
  fun db a db' hI hrun => ht.keeps hP db a db' hI hrun

/-- Whether every order is charged depends on the orders and the charges alone. -/
theorem charged_congr {db db' : Db} (ho : db'.rows orders.table.name = db.rows orders.table.name)
    (hc : db'.rows charges.name = db.rows charges.name) (h : Charged db) : Charged db' := by
  have hj : charges.jobs db' = charges.jobs db := by simp only [Queue.jobs, hc]
  refine ⟨fun j hj₁ j' hj₂ => h.1 j (hj ▸ hj₁) j' (hj ▸ hj₂), fun o ⟨x, hx, hk⟩ => ?_⟩
  rw [hj]
  exact h.2 o ⟨x, ho ▸ hx, hk⟩

/-- An operation on the keys of orders placed touches neither orders nor charges. -/
theorem placed_keeps {op : Op} (hname : op.table.name = placed.name) {db : Db} {r : op.Ret} {db' : Db}
    (h : Charged db) (ha : op.apply db = .ok (r, db')) : Charged db' := by
  refine charged_congr ?_ ?_ h <;> rw [Op.rows_apply op ha, hname] <;> simp [placed, orders, charges]

/-- A run under a key keeps every order charged, if its body does. -/
theorem once_keeps {A : Type} {k : Keys A} (hk : k.name = placed.name) (key : String) {body : Txn A}
    {now_ms : Int64} (hbody : KeepsI Charged body) : KeepsI Charged (k.once key body now_ms) := by
  have hop : ∀ o : Op, o.table.name = k.name → ∀ db r db', Charged db → o.apply db = .ok (r, db') → Charged db' :=
    fun o ho _ _ _ h ha => placed_keeps (ho.trans hk) h ha
  unfold Keys.once
  refine KeepsI.bind (KeepsI.of_all (P := fun o => o.table.name = k.name) (TableOf.get_all _ _ rfl) hop) fun found => ?_
  cases found with
  | some p => exact KeepsI.pure _
  | none =>
    refine KeepsI.bind hbody fun a => KeepsI.bind (KeepsI.of_all (P := fun o => o.table.name = k.name) (Txn.All.single rfl) hop) fun b => ?_
    cases b
    · exact KeepsI.abort _
    · exact KeepsI.pure _

/-- An insert on the orders table that answered `false` changed nothing. -/
theorem insert_false {row : Row} {db : Db} {db' : Db}
    (ha : (Op.insert orders.table row).apply db = .ok (false, db')) : ∀ n, db'.rows n = db.rows n := by
  intro n
  have hr := (Op.apply_ok _ ha).2
  rw [Op.rows_apply _ ha]
  split
  · next hw =>
    obtain ⟨-, rfl⟩ := hw
    revert hr
    simp only [Op.onRows]
    split <;> intro hr
    · rfl
    · cases hr
  · rfl

/-- A job an insert answered `true` for is in the table. -/
theorem insert_true_mem {j : Job Charge} {db db' : Db}
    (h : (charges.rows.insert j).run db = .ok (true, db')) : j ∈ charges.jobs db' := by
  have ha := Txn.run_single h
  have hr := (Op.apply_ok _ ha).2
  have hrows := Queue.rows_other ha rfl
  simp only [Op.writes, ite_true] at hrows
  have hr' : ((Op.insert charges.rows.table (charges.rows.toRow j)).onRows (db.rows charges.name)).1 = true :=
    hr.symm
  rw [(Op.insert_onRows _ _ _ hr').1] at hrows
  have hmem : charges.toRow j ∈ db'.rows charges.name :=
    hrows ▸ (Table.mem_insertSorted _ _ _ _).mpr (.inl rfl)
  exact Queue.mem_jobs.mpr ⟨_, hmem, Queue.ofRow_toRow _ _⟩

/-- A transaction on the charges alone leaves the orders as they were. -/
theorem orders_kept {α : Type} {t : Txn α} (ht : t.All fun o => o.table = charges.table) {db : Db}
    {a : α} {db' : Db} (hrun : t.run db = .ok (a, db')) :
    db'.rows orders.table.name = db.rows orders.table.name :=
  ht.keeps (I := fun d => d.rows orders.table.name = db.rows orders.table.name)
    (fun o ho _ _ _ hI ha => by rw [Op.rows_apply o ha, ho]; simpa [charges, orders, Queue.table] using hI)
    db a db' rfl hrun

/-- Adding a job under the order's id that answers `added` puts it in the table, and keeps every
job and the orders. -/
theorem enqueue_added {o : Int64} {key : String} {w : Charge} {due created : Int64} {db db' : Db} {e : Int64}
    (hF : charges.Functional db)
    (hrun : (charges.enqueue o key w due 0 created).run db = .ok (.added e, db')) :
    (∃ j ∈ charges.jobs db', j.id = o) ∧ charges.Functional db' ∧
      (∀ k, (∃ j ∈ charges.jobs db, j.id = k) → ∃ j ∈ charges.jobs db', j.id = k) ∧
      db'.rows orders.table.name = db.rows orders.table.name := by
  refine ⟨?_, (Queue.enqueue_keeps o key w due 0 created db _ db' hF hrun).1,
    fun k h => job_kept (Queue.enqueue_keeps o key w due 0 created) hF hrun h,
    orders_kept (Queue.enqueue_all charges (fun _ h => h) o key w due 0 created) hrun⟩
  unfold Queue.enqueue at hrun
  obtain ⟨b, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  cases b with
  | true =>
    simp only [ite_true] at h₂
    obtain ⟨-, rfl⟩ := h₂
    exact ⟨_, insert_true_mem h₁, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h₂
    obtain ⟨js, db₂, -, h₄⟩ := Txn.run_bind_ok_inv h₂
    cases js <;> simp at h₄

/-- The orders table after an insert that answered `true`: the row, and the rows before. -/
theorem insert_true_rows {row : Row} {db db' : Db}
    (ha : (Op.insert orders.table row).apply db = .ok (true, db')) :
    (∀ x ∈ db'.rows orders.table.name, x = row ∨ x ∈ db.rows orders.table.name) ∧
      db'.rows charges.name = db.rows charges.name := by
  have hr' : ((Op.insert orders.table row).onRows (db.rows orders.table.name)).1 = true :=
    (Op.apply_ok _ ha).2.symm
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Op.rows_apply _ ha] at hx
    simp only [Op.writes, Op.table, true_and, ite_true, (Op.insert_onRows _ _ _ hr').1] at hx
    exact (Table.mem_insertSorted _ _ _ _).mp hx
  · rw [Op.rows_apply _ ha]
    simp [orders, charges, Op.table]

/-- **Placing an order keeps every order charged**: the order and the charge of its id are added
together. -/
theorem add_charged (now_ms o amount : Int64) : KeepsI Charged (add now_ms o amount) := by
  intro db b db' hC hrun
  unfold add at hrun
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  obtain rfl := (TableOf.get_reads _ _).run h₁
  cases r with
  | some _ => exact KeepsI.pure _ _ _ _ hC h₂
  | none =>
    obtain ⟨ins, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
    have ha := Txn.run_single h₃
    cases ins with
    | false =>
      have hsame := insert_false ha
      exact KeepsI.pure _ _ _ _ (charged_congr (hsame _) (hsame _) hC) h₄
    | true =>
      obtain ⟨hord, hch⟩ := insert_true_rows ha
      have hjobs : charges.jobs db₂ = charges.jobs db₁ := by simp only [Queue.jobs, hch]
      have hF₂ : charges.Functional db₂ := fun j hj j' hj' => hC.1 j (hjobs ▸ hj) j' (hjobs ▸ hj')
      simp only [ite_true] at h₄
      obtain ⟨e, db₃, h₅, h₆⟩ := Txn.run_bind_ok_inv h₄
      cases e with
      | already _ => simp at h₆
      | added e' =>
        obtain ⟨hjob, hF₃, hkept, hord₃⟩ := enqueue_added hF₂ h₅
        simp at h₆
        obtain ⟨-, rfl⟩ := h₆
        refine ⟨hF₃, fun o' ⟨x, hx, hk⟩ => ?_⟩
        rw [hord₃] at hx
        rcases hord x hx with rfl | hx
        · have ho : o = o' := by simpa [orders, Table.keyOf] using hk
          exact ho ▸ hjob
        · exact hkept o' (hjobs ▸ hC.2 o' ⟨x, hx, hk⟩)

theorem orders_get_noOrder (key : Row) : (orders.get key).All AddsNoOrder :=
  TableOf.get_all _ _ fun _ => ⟨rfl, (fun _ h => Op.noConfusion h), (fun _ h => Op.noConfusion h)⟩

theorem webhook_noOrder (w : Webhook) : (webhook w).All AddsNoOrder := by
  refine Txn.All.bind (orders_get_noOrder _) fun r => ?_
  cases r with
  | none => exact .pure _
  | some o =>
    simp only
    split
    · exact Txn.All.bind (Txn.All.map _ (TableOf.update_all _ _ fun _ =>
        ⟨rfl, (fun _ h => Op.noConfusion h), (fun _ h => Op.noConfusion h)⟩)) fun _ => .pure _
    · exact Txn.All.bind (.pure _) fun _ => .pure _

theorem status_noOrder (c : Handler.Ctx 0) (order : Int64) :
    (handler.txnAt c (.status order)).All AddsNoOrder := by
  rw [show handler.txnAt c (.status order) = _ from Query.txn_bind _ _, KeyOf.txn_queryGet]
  exact Txn.All.bind (orders_get_noOrder _) fun _ => .pure _

theorem worker_noOrder (config : Config) (r : Req) : (charges.handler config.jobs r).All AddsNoOrder :=
  Queue.handler_all charges (fun o h hn => absurd (h ▸ hn) (by decide)) config.jobs r

/-- **Every order is charged**, in every database the store may hold: every transaction of the
shop and of the worker keeps it. -/
theorem charged_preserves (config : Config) : Preserves (store config) Charged := by
  intro c x db a db' hC hrun
  cases x with
  | inr r =>
    obtain ⟨b, hb, -⟩ := Queue.run_map _ _ hrun
    exact charged_of_run (Queue.handler_keeps _ r) (worker_noOrder config r) hC hb
  | inl x =>
    obtain ⟨b, hb, -⟩ := Queue.run_map _ _ hrun
    cases x with
    | place key order amount =>
      exact KeepsI.bind (once_keeps rfl key (add_charged _ order amount))
        (fun v => by cases v <;> exact KeepsI.pure _) db b db' hC hb
    | webhook w => exact charged_of_run (Queue.keeps_of_adds (webhook_adds w)) (webhook_noOrder w) hC hb
    | status order =>
      exact charged_of_run (Queue.keeps_of_adds (shop_adds c _)) (status_noOrder c order) hC hb

/-- A charge the shop adds is pending and runs once, so its period trivially fits any horizon. -/
theorem adds_ready {horizon : Int64} {o : Op} (h : charges.Adds Added o) :
    charges.Adds (fun j => j.status = .pending ∧ (0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63)) o := by
  rcases h with h | h | ⟨j, hj, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j, ⟨hj.2, fun hpos => by rw [hj.1.2] at hpos; exact absurd hpos (by decide)⟩, rfl⟩)

open Contract in
/-- **An order placed is charged at least once.** In a fair run of the shop's worker that meets the
contract's assumptions from `n₀`, from a well-formed start (`StartReady`) where every order has its
charge (`Charged`), an order in every database the store may hold at a position after `n₀`, its
charge due early enough there, has its charge attempted at Stripe under the order's id, or given up
with its attempts spent. -/
theorem charged_at_least_once {D : Type} {clients : Outside sig D} {dbcfg : Db.Config} {config : Config}
    {start : Db} {maxDeliveries : Nat} {ctxs : Db.Call (Action ⊕ Req) → List (Handler.Ctx (store config).ids)}
    {env : EnvModel sig} {horizon : Int64}
    (hready : StartReady charges horizon start)
    (hstart : Charged start) {r : Contract.Run config.worker env}
    {store : Nat → Db.State (Action ⊕ Req) (Reply ⊕ Ans Charge)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (world clients dbcfg config start maxDeliveries ctxs) r n).map (·.1.2) = some (store n))
    {n₀ : Nat} (hfits : Fits config.worker horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon)
    (hcommits : StoreCommits r n₀ (min config.worker.claim_ms config.worker.jobs.lease_ms))
    (hanswered : Answered r n₀) {o : Int64}
    (hsettled : Settled config.worker charges handler ctxs o store n₀) {n : Nat} (hn : n₀ ≤ n)
    (hplaced : ∀ w ∈ (store n).worlds, Placed o w.db) (hdue : DueBy charges horizon o (store n)) :
    (∃ m, Attempted r o m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn charges config.jobs o w.db := by
  have hstore' : ∀ m, (seen (Worker.world clients dbcfg (Worker.handler config.worker charges handler) start
      ((service maxDeliveries).read Stripe.Answer.modelled) event ctxs) r m).map (·.1.2) = some (store m) :=
    hstore
  exact decided_attempted (cfg := config.worker) (q := charges) (app := handler)
    (clients := clients) (dbcfg := dbcfg) (start := start)
    (svc := (service maxDeliveries).read Stripe.Answer.modelled) (event := event) (ctxs := ctxs)
    hready (fun c x => (shop_adds c x).mono fun _ => adds_ready)
    (charged_preserves config) hstart (fun _ h hp => h.2 o hp) hfair hstore' hfits hsteady hclock
    hcommits hanswered hsettled hn hplaced hdue

end Shop
