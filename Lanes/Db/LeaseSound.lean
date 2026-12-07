/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.ServiceTasksSound
public import Lanes.Db.JobsSound
public import Lanes.Db.LeaseCheck

/-! The lease worker issues two transactions, so an invariant both preserve holds of every state of a service it runs in. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs
open Lanes.Check hiding Verdict

variable {W Db E A : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow) (cfg : Config A)
  (onFinish : Job W → Verdict → TxnME Db E Unit) {I : Db → Prop}

theorem record_keeps
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (job : Job W) (verdict : Verdict) :
    ∀ tries, Service.Keeps I (record (A := A) q ref cfg onFinish job verdict tries)
  | 0 => trivial
  | tries + 1 => by
    refine ⟨hfinish _ _ _, fun o => ?_⟩
    cases o
    · trivial
    · trivial
    · exact record_keeps hfinish job verdict tries
    · exact record_keeps hfinish job verdict tries

/-- A worker's task keeps what its claim and its finish preserve (`Service.invariant`). -/
theorem program_keeps (start : Start W)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length)
    (hclaim : ∀ limit,
      (claimDueM (E := E) q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I) :
    Service.Keeps I
      (program q ref cfg onFinish start hdueGet hdueSet hdueValid hstGet hstSet hstValid) := by
  cases start with
  | round limit =>
    refine ⟨hclaim limit, fun o => ?_⟩
    cases o <;> trivial
  | attempt job =>
    intro reply
    cases reply
    · exact record_keeps q ref cfg onFinish hfinish job _ _
    · exact record_keeps q ref cfg onFinish hfinish job _ _

/-! ## What a claim and a finish keep -/

section Keeps

variable {W S E : Type} [Tables S] (q : Queue W) [q.payload.Lawful] (ref : TableRef S Int64 JobRow)
  (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id) (cfg : Jobs.Config)

omit [q.payload.Lawful] in
theorem nowMs_keeps : q.KeepsM ref (DbM.nowMs : TxnME S E Int64) := by
  intro m ids i db a db' i' hwell hrun
  simp only [DbM.nowMs, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

include hkey in
theorem claimEachM_keeps (now_ms : Int64) :
    ∀ ids, q.KeepsM ref (claimEachM (E := E) q ref cfg now_ms ids)
  | [] => Queue.KeepsM.pure q ref []
  | id :: ids =>
    Queue.KeepsM.bind q (q.claimM_keeps ref hkey cfg id now_ms) fun _ =>
      Queue.KeepsM.bind q (claimEachM_keeps now_ms ids) fun _ => Queue.KeepsM.pure q ref _

include hkey in
/-- Every job a round claimed is in the table as claimed, under its run. -/
theorem claimEachM_has (now_ms : Int64) (m : Moment) (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' : Nat},
      Queue.IdWell ref db →
      (claimEachM (E := E) q ref cfg now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      ∀ j ∈ jobs, q.HasM ref db' j.run j.work
  | [], _, _, _, _, _, _, hrun => by
    simp only [claimEachM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -, -⟩ := hrun
    exact fun _ hj => nomatch hj
  | id :: ids, i, db, db', jobs, i', hwell, hrun => by
    unfold claimEachM at hrun
    rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
    cases hclaim : (q.claimM (E := E) ref cfg id now_ms).run m fresh i db with
    | error e => rw [hclaim] at hrun; cases hrun
    | ok res =>
      obtain ⟨job, db₁, i₁⟩ := res
      rw [hclaim] at hrun
      simp only [] at hrun
      rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
      cases hrest : (claimEachM (E := E) q ref cfg now_ms ids).run m fresh i₁ db₁ with
      | error e => rw [hrest] at hrun; cases hrun
      | ok res =>
        obtain ⟨rest, db₂, i₂⟩ := res
        rw [hrest] at hrun
        simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, -⟩ := hrun
        have hwell₁ := (q.claimM_keeps ref hkey cfg id now_ms m fresh i db job db₁ i₁ hwell hclaim).1
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain rfl : job = some j := by cases job <;> simp_all
          exact (claimEachM_keeps q ref hkey cfg now_ms ids m fresh i₁ db₁ rest db₂ i₂ hwell₁ hrest).2
            _ _ (q.claimM_has ref hkey cfg id now_ms m fresh i hwell hclaim)
        · exact claimEachM_has now_ms m fresh ids hwell₁ hrest j hj

variable (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
  (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
  (hdueValid : 3 < ref.table.columns.length)
  (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
  (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
  (hstValid : 4 < ref.table.columns.length)

include hkey in
theorem claimDueM_keeps (limit : Nat) :
    q.KeepsM ref
      (claimDueM (E := E) q ref cfg limit hdueGet hdueSet hdueValid hstGet hstSet hstValid) :=
  Queue.KeepsM.bind q (nowMs_keeps q ref) fun now_ms =>
    Queue.KeepsM.bind q (q.listDueM_keeps ref now_ms _ hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      fun ids => claimEachM_keeps q ref hkey cfg now_ms ids

include hkey in
theorem claimDueM_has (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : Queue.IdWell ref db)
    (hrun : (claimDueM (E := E) q ref cfg limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).run
      m fresh i db = .ok (jobs, db', i')) :
    ∀ j ∈ jobs, q.HasM ref db' j.run j.work := by
  unfold claimDueM at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  cases hlist : (q.listDueM (eff := .write) (E := E) ref (Int64.ofNat m.now_ms) (min limit cfg.batch_max)
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    exact claimEachM_has q ref hkey cfg _ m fresh ids
      (q.listDueM_keeps ref _ _ hdueGet hdueSet hdueValid hstGet hstSet hstValid m fresh i db ids db₁ i₁
        hwell hlist).1 hrun

include hkey in
theorem finishM_keeps (onFinish : Job W → Verdict → TxnME S E Unit)
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v)) (id lease : Int64) (verdict : Verdict) :
    q.KeepsM ref (finishM q ref cfg onFinish id lease verdict) :=
  Queue.KeepsM.bind q (nowMs_keeps q ref) fun now_ms =>
    q.finishWithM_keeps ref hkey cfg onFinish honFinish id lease now_ms verdict

end Keeps

/-! ## The leases a round claims -/

section Leases

variable {W S E : Type} [Tables S] (q : Queue W) (ref : TableRef S Int64 JobRow)
  (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
  (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
    ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
  (cfg : Jobs.Config)

/-- Two jobs held at once are not one job under one lease. -/
def LeaseApart (a b : Job W) : Prop := a.id = b.id → a.lease ≠ b.lease

/-- The job's row is in the table, its lease not behind the job's. -/
def Leased (db : S) (j : Job W) : Prop :=
  ∃ raw, (ref.getMap db).get j.id = some raw ∧ j.lease.toInt ≤ raw.lease.toInt

variable {ref} in
theorem Leased.mono {db db' : S} {j : Job W} (hmono : Queue.LeaseMonoM ref db db')
    (h : Leased ref db j) : Leased ref db' j :=
  let ⟨raw, hget, hle⟩ := h
  let ⟨raw', hget', hle'⟩ := hmono _ raw hget
  ⟨raw', hget', Int.le_trans hle hle'⟩

/-- A transaction keeps the ids, the keys apart and every lease from going back, of a table
whose leases are within `lease_max`. -/
def LeaseSafe {β : Type} (t : TxnME S E β) : Prop :=
  ∀ m ids i db a db' i', Queue.IdWell ref db → Queue.KeyNoClashM ref db →
    Queue.LeaseBoundM ref lease_max db → t.run m ids i db = .ok (a, db', i') →
    Queue.IdWell ref db' ∧ Queue.KeyNoClashM ref db' ∧ Queue.LeaseNonNegM ref db' ∧
      Queue.LeaseMonoM ref db db'

variable {ref} in
theorem LeaseSafe.of_keeps {β : Type} {t : TxnME S E β} (h : Queue.LeaseKeepsM ref t) :
    LeaseSafe ref t := fun m ids i db a db' i' hwell hnc hlb hrun =>
  h m ids i db a db' i' hwell hnc (fun id raw hget => (hlb id raw hget).1) hrun

theorem lease_max_room : lease_max + Scan.limit_max + 1 < 2 ^ 63 := by decide

variable {ref} in
/-- Leases that are not negative, in a table that fits, are within `lease_max`. -/
theorem leaseBound_of_fits {db : S} (hnn : Queue.LeaseNonNegM ref db) (hfits : fits ref db = true) :
    Queue.LeaseBoundM ref lease_max db := fun id raw hget =>
  ⟨hnn id raw hget, by
    have hmem : raw ∈ (ref.getMap db).rows :=
      List.mem_map.mpr ⟨_, (TableMap.get_some_iff_mem _ _ _).mp hget, rfl⟩
    simpa using List.all_eq_true.mp hfits raw hmem⟩

include hkey hclash_same in
/-- **Every job a round claims is under a lease no earlier claim gave.** Each is under its
row's lease or one behind it, past the lease its row had before the round, and no two are one
job under one lease; the leases of the table never go back. Of a table whose leases have room
for one increment for each id. -/
theorem claimEachM_leases (now_ms : Int64) (m : Moment) (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' B : Nat},
      Queue.IdWell ref db → Queue.KeyNoClashM ref db → Queue.LeaseBoundM ref B db →
      B + ids.length < 2 ^ 63 →
      (claimEachM (E := E) q ref cfg now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      Queue.IdWell ref db' ∧ Queue.KeyNoClashM ref db' ∧ Queue.LeaseBoundM ref (B + ids.length) db' ∧
        Queue.LeaseMonoM ref db db' ∧
        (∀ j ∈ jobs, Leased ref db' j ∧
          ∀ raw, (ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
        jobs.Pairwise LeaseApart
  | [], _, _, _, _, _, _, hwell, hnc, hlb, _, hrun => by
    simp only [claimEachM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, -⟩ := hrun
    exact ⟨hwell, hnc, hlb, Queue.LeaseMonoM.refl ref _, (fun _ hj => by cases hj), List.Pairwise.nil⟩
  | id :: ids, i, db, db', jobs, i', B, hwell, hnc, hlb, hroom, hrun => by
    unfold claimEachM at hrun
    rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
    cases hclaim : (q.claimM (E := E) ref cfg id now_ms).run m fresh i db with
    | error e => rw [hclaim] at hrun; cases hrun
    | ok res =>
      obtain ⟨job, db₁, i₁⟩ := res
      rw [hclaim] at hrun
      simp only [] at hrun
      rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
      cases hrest : (claimEachM (E := E) q ref cfg now_ms ids).run m fresh i₁ db₁ with
      | error e => rw [hrest] at hrun; cases hrun
      | ok res =>
        obtain ⟨rest, db₂, i₂⟩ := res
        rw [hrest] at hrun
        simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, -⟩ := hrun
        simp only [List.length_cons] at hroom
        obtain ⟨hwell₁, hnc₁, hlb₁, hmono₁, hjob⟩ :=
          q.claimM_lease_step ref hkey hclash_same cfg id now_ms m fresh i hwell hnc hlb
            (by omega) hclaim
        obtain ⟨hwell₂, hnc₂, hlb₂, hmono₂, hrests, hpair⟩ :=
          claimEachM_leases now_ms m fresh ids hwell₁ hnc₁ hlb₁ (by omega) hrest
        refine ⟨hwell₂, hnc₂, ?_, hmono₁.trans hmono₂, fun j hj => ?_, ?_⟩
        · rw [List.length_cons, show B + (ids.length + 1) = B + 1 + ids.length by omega]
          exact hlb₂
        · rcases List.mem_append.mp hj with hj | hj
          · obtain rfl : job = some j := by cases job <;> simp_all
            obtain ⟨⟨raw', hget', hlease'⟩, hpast⟩ := hjob j rfl
            exact ⟨Leased.mono hmono₂ ⟨raw', hget', by rw [hlease']; exact Int.le_refl _⟩, hpast⟩
          · refine ⟨(hrests j hj).1, fun raw hget => ?_⟩
            obtain ⟨raw₁, hget₁, hle₁⟩ := hmono₁ _ raw hget
            exact Int.lt_of_le_of_lt hle₁ ((hrests j hj).2 raw₁ hget₁)
        · refine List.pairwise_append.mpr ⟨?_, hpair, fun a ha b hb hid hlease => ?_⟩
          · cases job <;> simp
          · obtain rfl : job = some a := by cases job <;> simp_all
            obtain ⟨⟨raw', hget', hlease'⟩, -⟩ := hjob a rfl
            have := (hrests b hb).2 raw' (hid ▸ hget')
            rw [hlease', hlease] at this
            exact Int.lt_irrefl _ this

variable (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
  (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
  (hdueValid : 3 < ref.table.columns.length)
  (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
  (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
  (hstValid : 4 < ref.table.columns.length)

/-- A round is the claims of a listing no longer than one scan holds, at the moment's time. -/
theorem claimDueM_run (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat}
    (hrun : (claimDueM (E := E) q ref cfg limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).run
      m fresh i db = .ok (jobs, db', i')) :
    ∃ ids i₁, ids.length ≤ Scan.limit_max ∧
      (claimEachM (E := E) q ref cfg (Int64.ofNat m.now_ms) ids).run m fresh i₁ db =
        .ok (jobs, db', i') := by
  unfold claimDueM at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  cases hlist : (q.listDueM (eff := .write) (E := E) ref (Int64.ofNat m.now_ms) (min limit cfg.batch_max)
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    obtain ⟨rfl, hlen⟩ := q.listDueM_run ref _ _ hdueGet hdueSet hdueValid hstGet hstSet hstValid hlist
    exact ⟨ids, i₁, hlen, hrun⟩

include hkey hclash_same in
/-- **A round's claims are under leases no earlier claim gave** (`claimEachM_leases`), in a
table whose leases are within `lease_max`. -/
theorem claimDueM_leases (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : Queue.IdWell ref db) (hnc : Queue.KeyNoClashM ref db)
    (hlb : Queue.LeaseBoundM ref lease_max db)
    (hrun : (claimDueM (E := E) q ref cfg limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).run
      m fresh i db = .ok (jobs, db', i')) :
    Queue.IdWell ref db' ∧ Queue.KeyNoClashM ref db' ∧ Queue.LeaseNonNegM ref db' ∧
      Queue.LeaseMonoM ref db db' ∧
      (∀ j ∈ jobs, Leased ref db' j ∧
        ∀ raw, (ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
      jobs.Pairwise LeaseApart := by
  obtain ⟨ids, i₁, hlen, hrun⟩ :=
    claimDueM_run q ref cfg hdueGet hdueSet hdueValid hstGet hstSet hstValid limit hrun
  have hroom := lease_max_room
  obtain ⟨hwell', hnc', hlb', hmono, hjobs, hpair⟩ :=
    claimEachM_leases q ref hkey hclash_same cfg _ m fresh ids hwell hnc hlb (by omega) hrun
  exact ⟨hwell', hnc', fun id raw hget => (hlb' id raw hget).1, hmono, hjobs, hpair⟩

include hkey hclash_same in
/-- A finish keeps the leases from going back, when its hook does. -/
theorem finishM_leaseSafe (onFinish : Job W → Verdict → TxnME S E Unit)
    (honFinish : ∀ j v, Queue.LeaseKeepsM ref (onFinish j v)) (id lease : Int64) (verdict : Verdict) :
    LeaseSafe ref (finishM q ref cfg onFinish id lease verdict) := by
  intro m ids i db a db' i' hwell hnc hlb hrun
  unfold finishM at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  have hroom := lease_max_room
  exact q.finishWithM_lease_step ref hkey hclash_same cfg onFinish honFinish id lease _ verdict m ids i
    hwell hnc hlb (by omega) hrun

end Leases

/-! ## Only a finish records a job done -/

section Done

variable {W S E : Type} [Tables S] (q : Queue W) (ref : TableRef S Int64 JobRow) (cfg : Jobs.Config)

theorem nowMs_keepsDone : q.KeepsDoneM ref (DbM.nowMs : TxnME S E Int64) := by
  intro m ids i db a db' i' hrun j hj
  simp only [DbM.nowMs, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨j, hj, rfl⟩

theorem claimEachM_keepsDone (now_ms : Int64) :
    ∀ ids, q.KeepsDoneM ref (claimEachM (E := E) q ref cfg now_ms ids)
  | [] => Queue.KeepsDoneM.pure q ref []
  | id :: ids =>
    Queue.KeepsDoneM.bind q (q.claimM_keepsDone ref cfg id now_ms) fun _ =>
      Queue.KeepsDoneM.bind q (claimEachM_keepsDone now_ms ids) fun _ => Queue.KeepsDoneM.pure q ref _

variable (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
  (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
  (hdueValid : 3 < ref.table.columns.length)
  (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
  (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
  (hstValid : 4 < ref.table.columns.length)

/-- **No round records a job done.** -/
theorem claimDueM_keepsDone (limit : Nat) :
    q.KeepsDoneM ref
      (claimDueM (E := E) q ref cfg limit hdueGet hdueSet hdueValid hstGet hstSet hstValid) :=
  Queue.KeepsDoneM.bind q (nowMs_keepsDone q ref) fun now_ms =>
    Queue.KeepsDoneM.bind q
      (fun m ids i db a db' i' hrun j hj => by
        obtain ⟨rfl, -⟩ := q.listDueM_run ref _ _ hdueGet hdueSet hdueValid hstGet hstSet hstValid hrun
        exact ⟨j, hj, rfl⟩)
      fun ids => claimEachM_keepsDone q ref cfg now_ms ids

/-- **A finish records a job done only on verdict `ok`, under the attempt's run.** A job done
after the finish of an attempt whose job the table holds under its run was done before it, or
is under the attempt's run and the verdict was `ok`. -/
theorem finishM_done (onFinish : Job W → Verdict → TxnME S E Unit)
    (honFinish : ∀ j v, q.KeepsDoneM ref (onFinish j v)) (job : Job W) (verdict : Verdict)
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {counted : Bool} {i' : Nat}
    (hhas : q.HasM ref db job.run job.work)
    (hrun : (finishM q ref cfg onFinish job.id job.lease verdict).run m ids i db =
      .ok (counted, db', i'))
    {j' : Job W} (hj' : q.DoneM ref db' j') :
    (∃ j₀, q.DoneM ref db j₀ ∧ j₀.run = j'.run) ∨ (verdict = .ok ∧ job.run = j'.run) := by
  unfold finishM at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  refine (q.finishWithM_done ref cfg onFinish honFinish _ _ _ verdict hrun hj').imp (fun h => h) ?_
  rintro ⟨hv, raw, j, hget, hdec, hevery, hjrun⟩
  obtain ⟨raw₀, j₀, hget₀, hdec₀, hid₀, -, -, hruns₀⟩ := hhas
  rw [show job.run.job = job.id from rfl, hget, Option.some.injEq] at hget₀
  subst hget₀
  rw [hdec, Option.some.injEq] at hdec₀
  subst hdec₀
  exact ⟨hv, hjrun ▸ Run.ext hid₀.symm (hruns₀ hevery).symm⟩

end Done

/-! ## An outside that records its answers -/

section Answers

variable {K Q A R D OE : Type}

/-- Call `id` was sent under key `k`: its route is to a slot under `k`. -/
def Routed (d : Idempotent.State K Q A D) (id : Nat) (k : K) : Prop :=
  ∃ r slot, d.routes.find? (·.call == id) = some r ∧ d.slots[r.slot]? = some slot ∧ slot.key = some k

/-- The effect under key `k` has been answered. -/
def Answered (d : Idempotent.State K Q A D) (k : K) : Prop :=
  ∃ slot ∈ d.slots, slot.key = some k ∧ slot.result.isSome = true

/-- Every route is of a call sent before call `n`. -/
def Below (d : Idempotent.State K Q A D) (n : Nat) : Prop := ∀ r ∈ d.routes, r.call < n

/-- A server that records the answers `ok` picks, as `Idempotent.server` does those that are
not refusals: once a call under a key is answered so, the key's effect is answered, for good. -/
structure Records (srv : Model.Rpc.Server (Idempotent.State K Q A D) (Idempotent.Keyed K Q) R OE)
    (ok : R → Bool) : Prop where
  init : srv.init.routes = []
  receive : ∀ {d n deadline_ms k request}, Below d n →
    Below (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) (n + 1) ∧
    Routed (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) n k ∧
    (∀ id k', Routed d id k' → Routed (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) id k') ∧
    ∀ k', Answered d k' → Answered (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) k'
  answer : ∀ {d id a d'}, srv.answer d id a = some d' →
    (∀ n, Below d n → Below d' n) ∧ (∀ id' k, Routed d id' k → Routed d' id' k) ∧
    (∀ k, Answered d k → Answered d' k) ∧ ∀ k, Routed d id k → ok a = true → Answered d' k
  event : ∀ {d e d'}, srv.event d e = some d' →
    (∀ n, Below d n → Below d' n) ∧ (∀ id k, Routed d id k → Routed d' id k) ∧
    ∀ k, Answered d k → Answered d' k

theorem Routed.below {d : Idempotent.State K Q A D} {id n : Nat} {k : K} (h : Routed d id k)
    (hbelow : Below d n) : id < n := by
  obtain ⟨r, -, hfind, -⟩ := h
  have := hbelow r (List.mem_of_find?_eq_some hfind)
  have hcall := List.find?_some hfind
  simp only [beq_iff_eq] at hcall
  omega

/-- A route added for call `n` leaves the routes of earlier calls, over slots that grew. -/
theorem Routed.cons {d d' : Idempotent.State K Q A D} {id n : Nat} {k : K} {route : Idempotent.Route}
    (h : Routed d id k) (hbelow : Below d n) (hcall : route.call = n)
    (hroutes : d'.routes = route :: d.routes)
    (hslots : ∀ (i : Nat) slot, d.slots[i]? = some slot → d'.slots[i]? = some slot) : Routed d' id k := by
  have hlt := h.below hbelow
  obtain ⟨r, slot, hfind, hslot, hkey⟩ := h
  refine ⟨r, slot, ?_, hslots _ _ hslot, hkey⟩
  rw [hroutes, List.find?_cons_of_neg (by simp [hcall]; omega)]
  exact hfind

variable [DecidableEq K] [DecidableEq Q] [DecidableEq A]

theorem records_receive (inner : Model.Rpc.Server D Q A OE) (refusal : A → Bool)
    {d : Idempotent.State K Q A D} {n deadline_ms : Nat} {k : K} {request : Q} (hbelow : Below d n) :
    Below ((Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) (n + 1) ∧
    Routed ((Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) n k ∧
    (∀ id k', Routed d id k' →
      Routed ((Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) id k') ∧
    ∀ k', Answered d k' →
      Answered ((Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) k' := by
  have hnext : ∀ (route : Idempotent.Route) (routes : List Idempotent.Route), route.call = n →
      ∀ r ∈ route :: d.routes, r.call < n + 1 := by
    intro route _ hcall r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · have := hbelow r hr; omega
  simp only [Idempotent.server]
  split
  · next slotAt hholder =>
    simp only [Idempotent.holder, Option.bind_some] at hholder
    obtain ⟨hlt, hkey, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hholder
    refine ⟨hnext _ d.routes rfl, ⟨_, d.slots[slotAt], List.find?_cons_of_pos (by simp), ?_, ?_⟩,
      fun id k' h => Routed.cons h hbelow rfl rfl fun _ _ hs => hs, fun _ h => h⟩
    · exact List.getElem?_eq_getElem hlt
    · simpa using hkey
  · refine ⟨hnext _ d.routes rfl,
      ⟨_, ⟨some k, request, none⟩, List.find?_cons_of_pos (by simp), by simp, rfl⟩,
      fun id k' h => Routed.cons h hbelow rfl rfl fun i slot hs => ?_, fun k' ⟨slot, hmem, h⟩ =>
        ⟨slot, List.mem_append_left _ hmem, h⟩⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1).trans hs

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
/-- A slot's first answer, recorded: the routes lead where they led, and what was answered is. -/
theorem records_set {d d' : Idempotent.State K Q A D} {i : Nat} {slot : Idempotent.Slot K Q A} {a : A}
    (hslot : d.slots[i]? = some slot) (hnone : slot.result = none) (hroutes : d'.routes = d.routes)
    (hslots : d'.slots = d.slots.set i { slot with result := some a }) :
    (∀ id k, Routed d id k → Routed d' id k) ∧ (∀ k, Answered d k → Answered d' k) ∧
      ∀ k, slot.key = some k → Answered d' k := by
  have hlt : i < d.slots.length := (List.getElem?_eq_some_iff.mp hslot).1
  refine ⟨?_, ?_, fun k hkey => ⟨{ slot with result := some a },
    hslots ▸ List.mem_of_getElem? (List.getElem?_set_self hlt), hkey, rfl⟩⟩
  · rintro id k ⟨r, slot', hroute, hslot', hkey'⟩
    rw [← hroutes] at hroute
    by_cases hsame : i = r.slot
    · refine ⟨r, { slot with result := some a }, hroute, ?_, ?_⟩
      · rw [hslots, ← hsame]; exact List.getElem?_set_self hlt
      · rw [← hsame, hslot, Option.some.injEq] at hslot'
        exact hslot' ▸ hkey'
    · refine ⟨r, slot', hroute, ?_, hkey'⟩
      rw [hslots, List.getElem?_set_ne hsame]; exact hslot'
  · rintro k ⟨slot', hmem, hkey', hresult⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
    have hne : i ≠ j := by
      rintro rfl
      rw [hslot, Option.some.injEq] at hj
      subst hj
      simp [hnone] at hresult
    exact ⟨slot', hslots ▸ List.mem_of_getElem? (i := j) (by
      rw [List.getElem?_set_ne hne]; exact hj), hkey', hresult⟩

theorem records_answer (inner : Model.Rpc.Server D Q A OE) (refusal : A → Bool) (ok : A → Bool)
    (hok : ∀ a, refusal a = true → ok a = false) {d d' : Idempotent.State K Q A D} {id : Nat} {a : A}
    (hanswer : (Idempotent.server inner refusal).answer d id a = some d') :
    (∀ n, Below d n → Below d' n) ∧ (∀ id' k, Routed d id' k → Routed d' id' k) ∧
    (∀ k, Answered d k → Answered d' k) ∧ ∀ k, Routed d id k → ok a = true → Answered d' k := by
  simp only [Idempotent.server] at hanswer
  split at hanswer
  · simp at hanswer
  · next r hroute =>
    split at hanswer
    · next hrefused =>
      obtain rfl := Option.some.inj hanswer
      refine ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ hpicked => ?_⟩
      simp only [Bool.and_eq_true] at hrefused
      rw [hok a hrefused.2] at hpicked
      cases hpicked
    · split at hanswer
      · simp at hanswer
      · split at hanswer
        · simp at hanswer
        · next slot hslot =>
          have hmine : ∀ k, Routed d id k → slot.key = some k := by
            rintro k ⟨r', slot', hroute', hslot', hkey'⟩
            rw [hroute, Option.some.injEq] at hroute'
            subst hroute'
            rw [hslot, Option.some.injEq] at hslot'
            exact hslot' ▸ hkey'
          split at hanswer
          · next first hfirst =>
            split at hanswer
            · obtain rfl := Option.some.inj hanswer
              exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun k hrouted _ =>
                ⟨slot, List.mem_of_getElem? hslot, hmine k hrouted, by simp [hfirst]⟩⟩
            · simp at hanswer
          · next hnone =>
            obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hanswer
            obtain ⟨hrouted, hanswered, hnew⟩ := records_set
              (d' := { d with slots := d.slots.set r.slot { slot with result := some a }, inner := s })
              hslot hnone rfl rfl
            exact ⟨fun _ h => h, hrouted, hanswered, fun k hk _ => hnew k (hmine k hk)⟩

/-- **`Idempotent.server` records the answers that are not refusals.** -/
theorem records (inner : Model.Rpc.Server D Q A OE) (refusal : A → Bool) (ok : A → Bool)
    (hok : ∀ a, refusal a = true → ok a = false) :
    Records (K := K) (Idempotent.server inner refusal) ok where
  init := rfl
  receive hbelow := records_receive inner refusal hbelow
  answer hanswer := records_answer inner refusal ok hok hanswer
  event hevent := by
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hevent
    exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
/-- A server read through an adapter records the replies that read as answers it records. -/
theorem Records.read {T : Type}
    {srv : Model.Rpc.Server (Idempotent.State K Q A D) (Idempotent.Keyed K Q) A OE} {ok : A → Bool}
    (h : Records srv ok) (read : T → Model.Rpc.Reply A) (picked : T → Bool)
    (hpicked : ∀ t, picked t = true → ∃ a, read t = .answer a ∧ ok a = true) :
    Records (srv.read read) picked where
  init := h.init
  receive := h.receive
  answer := by
    intro d id t d' hanswer
    simp only [Lanes.Model.Rpc.Server.read] at hanswer
    split at hanswer
    · next a hread =>
      obtain ⟨hbelow, hrouted, hanswered, hnew⟩ := h.answer hanswer
      refine ⟨hbelow, hrouted, hanswered, fun k hk ht => hnew k hk ?_⟩
      obtain ⟨a', hread', hok⟩ := hpicked t ht
      rw [hread, Model.Rpc.Reply.answer.injEq] at hread'
      exact hread' ▸ hok
    · next hread =>
      obtain rfl := Option.some.inj hanswer
      refine ⟨fun _ hb => hb, fun _ _ hr => hr, fun _ ha => ha, fun _ _ ht => ?_⟩
      obtain ⟨a', hread', -⟩ := hpicked t ht
      rw [hread] at hread'
      cases hread'
  event := h.event

end Answers

/-! ## A proof about workers beside an application's tasks -/

section Beside

variable {F W S E A R M D OE : Type} [Tables S]

abbrev Seat (F W S E A R : Type) [Tables S] :=
  Service.Seat (F ⊕ Of W) S E (Call W) A (R ⊕ Result W)

/-- The jobs a task holds: the one it attempts, or those its round claimed. -/
def held (seat : Seat F W S E A R) : List (Job W) :=
  match seat.start, seat.left with
  | .inr (_, .attempt job), _ => [job]
  | .inr (_, .round _), .done (.inr (.claimed jobs)) => jobs
  | _, _ => []

/-- What a step of the outside keeps: each job claimed, each call sent, and each verdict that may
be recorded. -/
def Later (Claimed : S → Held W M D → Job W → Prop) (Sent : Held W M D → Nat → Job W → Prop)
    (May : S → Held W M D → Job W → Verdict → Prop) (db : S) (d d' : Held W M D) : Prop :=
  (∀ j, Claimed db d j → Claimed db d' j) ∧ (∀ id j, Sent d id j → Sent d' id j) ∧
    ∀ j v, May db d j v → May db d' j v

variable (q : Queue W) (ref : TableRef S Int64 JobRow) (front : F → Program S E (Call W) A R)
  (workers : Nat) (cfg : Config A) (onFinish : Job W → Verdict → TxnME S E Unit) (db : S)
  (outside : Model.Rpc.Server (Held W M D) (Idempotent.Keyed Run W) A OE)
  (answers : Held W M D → Nat → List A) (todo : List F) (events : Held W M D → List (OE × List F))
  (faults : Service.Faults) (idleRounds : Bool) (tasks_max : Nat)
  (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
  (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
  (hdueValid : 3 < ref.table.columns.length)
  (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
  (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
  (hstValid : 4 < ref.table.columns.length)

local notation "theApp" =>
  beside q ref front workers cfg onFinish db outside answers todo events faults idleRounds tasks_max
    hdueGet hdueSet hdueValid hstGet hstSet hstValid

/-- A proof about the workers and the application: `World` of the database and the outside,
`Claimed` of each job a task holds, `Pair` of each two held, `Sent` of the call an attempt waits
on, `May` of the verdict an attempt records, `Txn` of each other transaction that may commit.
The fields after them are what the claim, the finish, the application's transactions and the
outside must keep. -/
structure Proof where
  World : S → Held W M D → Nat → Prop
  Claimed : S → Held W M D → Job W → Prop
  Pair : Job W → Job W → Prop := fun _ _ => True
  Sent : Held W M D → Nat → Job W → Prop := fun _ _ _ => True
  May : S → Held W M D → Job W → Verdict → Prop := fun _ _ _ _ => True
  Txn : ∀ {β : Type}, TxnME S E β → Prop
  fits : S → Bool := fun _ => true
  symm : ∀ {a b}, Pair a b → Pair b a
  init : World db outside.init 0
  fronts : ∀ f, Service.Front Txn (front f)
  claims : ∀ limit,
    Txn (claimDueM (E := E) q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid)
  commit : ∀ {db d n β} {t : TxnME S E β} {moment firstId a db' used}, Txn t → World db d n →
    t.run moment (Service.ids firstId) 0 db = .ok (a, db', used) → fits db' = true →
    World db' d n ∧ (∀ j, Claimed db d j → Claimed db' d j) ∧ ∀ j v, May db d j v → May db' d j v
  finish : ∀ {db d n job verdict moment firstId counted db' used}, May db d job verdict →
    World db d n →
    (finishM q ref cfg.jobs onFinish job.id job.lease verdict).run moment (Service.ids firstId) 0 db =
      .ok (counted, db', used) → fits db' = true →
    World db' d n ∧ (∀ j, Claimed db d j → Claimed db' d j) ∧ ∀ j v, May db d j v → May db' d j v
  claim : ∀ {db d n limit moment firstId jobs db' used}, World db d n →
    (claimDueM (E := E) q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).run
      moment (Service.ids firstId) 0 db = .ok (jobs, db', used) → fits db' = true →
    (∀ j ∈ jobs, Claimed db' d j ∧ ∀ j₀, Claimed db d j₀ → Pair j j₀) ∧ jobs.Pairwise Pair
  send : ∀ {db d n job deadline_ms}, World db d n → Claimed db d job →
    World db ((keyed outside).receive d ⟨n, deadline_ms, ⟨job.run, job.work⟩⟩) (n + 1) ∧
    Sent ((keyed outside).receive d ⟨n, deadline_ms, ⟨job.run, job.work⟩⟩) n job ∧
    Later Claimed Sent May db d ((keyed outside).receive d ⟨n, deadline_ms, ⟨job.run, job.work⟩⟩)
  answer : ∀ {db d n job id a d'}, World db d n → Claimed db d job → Sent d id job →
    outside.answer d id a = some d' →
    World db d' n ∧ May db d' job (cfg.classify a) ∧ Later Claimed Sent May db d d'
  unanswered : ∀ {db d n job why}, World db d n → Claimed db d job → May db d job (.retry why)
  event : ∀ {db d n e d'}, World db d n → outside.event d e = some d' →
    World db d' n ∧ Later Claimed Sent May db d d'

variable {q ref front workers cfg onFinish db outside answers todo events faults idleRounds tasks_max
  hdueGet hdueSet hdueValid hstGet hstSet hstValid}

namespace Proof

variable (P : Proof q ref front cfg onFinish db outside hdueGet hdueSet hdueValid hstGet hstSet hstValid)

/-- A transaction that may commit, now or late: one `Txn` admits, or the finish of a verdict
that may be recorded. -/
inductive Late (db : S) (d : Held W M D) : ∀ {β : Type}, TxnME S E β → Prop
  | txn {β : Type} {t : TxnME S E β} : P.Txn t → Late db d t
  | finish {job : Job W} {verdict : Verdict} : P.May db d job verdict →
    Late db d (finishM q ref cfg.jobs onFinish job.id job.lease verdict)

variable {P} in
theorem Late.mono {db db' : S} {d d' : Held W M D} {β : Type} {t : TxnME S E β}
    (hmay : ∀ j v, P.May db d j v → P.May db' d' j v) (h : P.Late db d t) : P.Late db' d' t := by
  cases h with
  | txn h => exact .txn h
  | finish h => exact .finish (hmay _ _ h)

/-- Of a task in flight: the jobs it holds are claimed, and its program is at a step of its
start's; an attempt that waits on a call sent it, and one that records a verdict may. -/
def Task (db : S) (d : Held W M D) (seat : Seat F W S E A R) : Prop :=
  (∀ j ∈ held seat, P.Claimed db d j) ∧
  match seat.start with
  | .inl _ => ∃ p, Service.Front (Q := Call W) (A := A) (R := R) P.Txn p ∧ seat.left = p.map .inl
  | .inr (_, .round limit) =>
    seat.left = (program q ref cfg onFinish (.round limit)
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).map .inr
    ∨ ∃ jobs, seat.left = .done (.inr (.claimed jobs)) ∧ jobs.Pairwise P.Pair
  | .inr (_, .attempt job) =>
    (seat.left = (attempt q ref cfg onFinish job).map .inr ∧ ∀ id, seat.call = some id → P.Sent d id job)
    ∨ (∃ verdict tries, seat.left = (record q ref cfg onFinish job verdict tries).map .inr ∧
      P.May db d job verdict)
    ∨ ∃ result, seat.left = .done (.inr result) ∧ follow result = []

variable {P} in
theorem Task.mono {db db' : S} {d d' : Held W M D} {seat : Seat F W S E A R}
    (hclaimed : ∀ j, P.Claimed db d j → P.Claimed db' d' j)
    (hsent : ∀ id j, P.Sent d id j → P.Sent d' id j)
    (hmay : ∀ j v, P.May db d j v → P.May db' d' j v) (h : P.Task db d seat) :
    P.Task db' d' seat := by
  obtain ⟨start, call, left⟩ := seat
  obtain ⟨hheld, hshape⟩ := h
  refine ⟨fun j hj => hclaimed j (hheld j hj), ?_⟩
  rcases start with f | ⟨worker, limit | job⟩
  · exact hshape
  · exact hshape
  · rcases hshape with ⟨hleft, hcall⟩ | ⟨verdict, tries, hleft, hverdict⟩ | hdone
    · exact .inl ⟨hleft, fun id hid => hsent id job (hcall id hid)⟩
    · exact .inr (.inl ⟨verdict, tries, hleft, hmay job verdict hverdict⟩)
    · exact .inr (.inr hdone)

def Apart (a b : Seat F W S E A R) : Prop := ∀ j ∈ held a, ∀ j' ∈ held b, P.Pair j j'

theorem rounds_round {workers : Nat} {jobs : Jobs.Config} {inFlight : List (Of W)} {x : Of W}
    (h : x ∈ rounds workers jobs inFlight) : ∃ worker limit, x = (worker, .round limit) := by
  simp only [rounds, List.mem_flatMap, List.mem_range, Option.mem_toList, Option.map_eq_some_iff] at h
  obtain ⟨worker, -, start, hnext, rfl⟩ := h
  simp only [next] at hnext
  split at hnext
  · exact ⟨worker, _, by rw [← Option.some.inj hnext]⟩
  · cases hnext

theorem task_begin {db : S} {d : Held W M D} {x : F ⊕ Of W}
    (hx : x ∈ (theApp).todo ∨ ∃ now_ms inFlight, x ∈ (theApp).recur db now_ms inFlight) :
    P.Task db d ⟨x, none, (theApp).task x⟩ ∧ held (⟨x, none, (theApp).task x⟩ : Seat F W S E A R) = [] := by
  rcases hx with hx | ⟨now_ms, inFlight, hx⟩
  · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨⟨(fun _ hj => nomatch hj), front f, P.fronts f, rfl⟩, rfl⟩
  · simp only [beside] at hx
    split at hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨worker, limit, rfl⟩ := rounds_round hy
      exact ⟨⟨(fun _ hj => nomatch hj), .inl rfl⟩, rfl⟩
    · cases hx

/-- A round that ended starts an attempt of each job it claimed, and an attempt starts nothing. -/
theorem task_done {db : S} {d : Held W M D} {x : F ⊕ Of W} {c : Option Nat} {result : R ⊕ Result W}
    (hT : P.Task db d ⟨x, c, .done result⟩) :
    (∀ y ∈ (theApp).follow x result, P.Task db d ⟨y, none, (theApp).task y⟩ ∧
      ∀ z : Seat F W S E A R, P.Apart ⟨x, c, .done result⟩ z → P.Apart ⟨y, none, (theApp).task y⟩ z) ∧
    ((theApp).follow x result).Pairwise fun y y' =>
      P.Apart ⟨y, none, (theApp).task y⟩ ⟨y', none, (theApp).task y'⟩ := by
  obtain ⟨hheld, hshape⟩ := hT
  rcases x with f | ⟨worker, limit | job⟩
  · exact ⟨(fun _ hy => nomatch hy), .nil⟩
  · rcases hshape with hshape | ⟨jobs, hshape, hpair⟩
    · cases hshape
    · cases hshape
      refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨start, hstart, rfl⟩ := List.mem_map.mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hstart
        refine ⟨⟨fun j' hj' => ?_, .inl ⟨rfl, fun _ hid => nomatch hid⟩⟩, fun z hz j' hj' => ?_⟩
        · obtain rfl := List.mem_singleton.mp hj'
          exact hheld _ hj
        · obtain rfl := List.mem_singleton.mp hj'
          exact hz _ hj
      · show (((Lease.follow (.claimed jobs)).map fun start => Sum.inr (worker, start)) :
          List (F ⊕ Of W)).Pairwise _
        simp only [Lease.follow, List.map_map, List.pairwise_map]
        refine hpair.imp fun {a b} hab j hj j' hj' => ?_
        obtain rfl := List.mem_singleton.mp hj
        obtain rfl := List.mem_singleton.mp hj'
        exact hab
  · have hnone : (theApp).follow (.inr (worker, .attempt job)) result = [] := by
      rcases hshape with ⟨hshape, -⟩ | ⟨verdict, tries, hshape, -⟩ | ⟨res, hshape, hfollow⟩
      · cases hshape
      · cases tries with
        | zero => cases hshape; rfl
        | succ tries => cases hshape
      · cases hshape
        show (Lease.follow res).map _ = []
        rw [hfollow]; rfl
    rw [hnone]
    exact ⟨(fun _ hy => nomatch hy), .nil⟩

/-- A task at a transaction: the transaction may commit, and the task goes on whatever the
store answers. -/
theorem task_txn {db : S} {d : Held W M D} {n : Nat} {x : F ⊕ Of W} {c : Option Nat} {β : Type}
    {t : TxnME S E β} {k : Outcome E β → Program S E (Call W) A (R ⊕ Result W)}
    (hworld : P.World db d n) (hT : P.Task db d ⟨x, c, .txn t k⟩) :
    P.Late db d t ∧
    (∀ o, (∀ a, o ≠ .ok a) → P.Task db d ⟨x, c, k o⟩ ∧
      ∀ z : Seat F W S E A R, P.Apart ⟨x, c, .txn t k⟩ z → P.Apart ⟨x, c, k o⟩ z) ∧
    ∀ moment firstId a db' used, t.run moment (Service.ids firstId) 0 db = .ok (a, db', used) →
      P.fits db' = true → P.Task db' d ⟨x, c, k (.ok a)⟩ ∧
        ∀ z : Seat F W S E A R, P.Task db d z → P.Apart ⟨x, c, .txn t k⟩ z →
          P.Apart ⟨x, c, k (.ok a)⟩ z := by
  obtain ⟨hheld, hshape⟩ := hT
  rcases x with f | ⟨worker, limit | job⟩
  · obtain ⟨p, hfront, hshape⟩ := hshape
    cases p with
    | txn t' k' =>
      cases hshape
      exact ⟨.txn hfront.1,
        fun o _ => ⟨⟨(fun _ hj => nomatch hj), k' o, hfront.2 o, rfl⟩, fun z _ _ hj => nomatch hj⟩,
        fun _ _ a _ _ _ _ =>
          ⟨⟨(fun _ hj => nomatch hj), k' (.ok a), hfront.2 _, rfl⟩, fun z _ _ _ hj => nomatch hj⟩⟩
    | _ => cases hshape
  · rcases hshape with hshape | ⟨jobs, hshape, -⟩
    · cases hshape
      refine ⟨.txn (P.claims limit), fun o ho => ?_, fun moment firstId jobs db' used hrun hfits => ?_⟩
      · have hleft : ∀ c', P.Task db d (⟨.inr (worker, .round limit), c', .done (.inr (.claimed []))⟩ :
            Seat F W S E A R) := fun _ => ⟨(fun _ hj => nomatch hj), .inr ⟨[], rfl, .nil⟩⟩
        cases o with
        | ok a => exact absurd rfl (ho a)
        | aborted _ | failed _ | unknown _ => exact ⟨hleft c, fun z _ _ hj => nomatch hj⟩
      · obtain ⟨hjobs, hpair⟩ := P.claim hworld hrun hfits
        exact ⟨⟨fun j hj => (hjobs j hj).1, .inr ⟨jobs, rfl, hpair⟩⟩,
          fun z hz _ j hj j' hj' => (hjobs j hj).2 j' (hz.1 j' hj')⟩
    · cases hshape
  · have hjob : P.Claimed db d job := hheld job (List.mem_singleton.mpr rfl)
    rcases hshape with ⟨hshape, -⟩ | ⟨verdict, tries, hshape, hmay⟩ | ⟨res, hshape, -⟩
    · cases hshape
    · cases tries with
      | zero => cases hshape
      | succ tries =>
        cases hshape
        have hnext : ∀ (db₁ : S) (o : Outcome E Bool), P.Claimed db₁ d job →
            P.May db₁ d job verdict → ∀ c',
            P.Task db₁ d (⟨.inr (worker, .attempt job), c',
              (match o with
                | .ok counted => (.done (.finished counted) : Program S E (Call W) A (Result W))
                | .aborted _ => .done .abandoned
                | .failed _ | .unknown _ => record q ref cfg onFinish job verdict tries).map .inr⟩ :
              Seat F W S E A R) := by
          intro db₁ o hjob₁ hmay₁ c'
          refine ⟨fun j hj => ?_, ?_⟩
          · obtain rfl := List.mem_singleton.mp hj; exact hjob₁
          · cases o with
            | ok counted => exact .inr (.inr ⟨_, rfl, rfl⟩)
            | aborted _ => exact .inr (.inr ⟨_, rfl, rfl⟩)
            | failed _ | unknown _ => exact .inr (.inl ⟨verdict, tries, rfl, hmay₁⟩)
        refine ⟨.finish hmay, fun o _ => ⟨hnext db o hjob hmay c, fun z hz => hz⟩,
          fun moment firstId a db' used hrun hfits => ⟨?_, fun z _ hz => hz⟩⟩
        obtain ⟨-, hclaimed, hmay'⟩ := P.finish hmay hworld hrun hfits
        exact hnext db' (.ok a) (hclaimed job hjob) (hmay' _ _ hmay) c
    · cases hshape

/-- The proof as one by tasks (`Service.Tasks`). -/
def tasks : Service.Tasks (theApp) where
  World := P.World
  Task db d _ seat := P.Task db d seat
  Apart := P.Apart
  Txn db d _ t := P.Late db d t
  fits := P.fits
  symm h j hj j' hj' := P.symm (h j' hj' j hj)
  init := P.init
  begin _ hx := by
    obtain ⟨htask, hheld⟩ := P.task_begin hx
    exact ⟨htask, fun z _ j hj => by rw [hheld] at hj; cases hj⟩
  done _ hT := by
    obtain ⟨hys, hpair⟩ := P.task_done hT
    exact ⟨fun y hy => ⟨(hys y hy).1, fun z _ hz => (hys y hy).2 z hz⟩, hpair⟩
  query := by
    intro db d n x c β t k _ ⟨hheld, hshape⟩ o
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | query t' k' =>
        cases hshape
        exact ⟨⟨(fun _ hj => nomatch hj), k' o, hfront o, rfl⟩, fun z _ _ hj => nomatch hj⟩
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · rcases hshape with ⟨hshape, -⟩ | ⟨verdict, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
      · cases tries <;> cases hshape
      · cases hshape
  watch := by
    intro db d n x c β t k _ ⟨hheld, hshape⟩ o
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | watch t' k' =>
        cases hshape
        exact ⟨⟨(fun _ hj => nomatch hj), k' o, hfront o, rfl⟩, fun z _ _ hj => nomatch hj⟩
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · rcases hshape with ⟨hshape, -⟩ | ⟨verdict, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
      · cases tries <;> cases hshape
      · cases hshape
  txn hworld hT := P.task_txn hworld hT
  commit := by
    intro db d n β t moment firstId a db' used htxn hworld hrun hfits
    have hkeep : P.World db' d n ∧ (∀ j, P.Claimed db d j → P.Claimed db' d j) ∧
        ∀ j v, P.May db d j v → P.May db' d j v := by
      cases htxn with
      | txn h => exact P.commit h hworld hrun hfits
      | finish h => exact P.finish h hworld hrun hfits
    exact ⟨hkeep.1, fun z hz => hz.mono hkeep.2.1 (fun _ _ h => h) hkeep.2.2,
      fun _ ht => ht.mono hkeep.2.2⟩
  send := by
    intro db d n x request deadline_ms k hworld ⟨hheld, hshape⟩
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | call _ _ _ => exact (hfront : False).elim
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · have hjob : P.Claimed db d job := hheld job (List.mem_singleton.mpr rfl)
      rcases hshape with ⟨hshape, -⟩ | ⟨verdict, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
        obtain ⟨hworld', hsent, hlater⟩ := P.send (deadline_ms := cfg.attempt_ms) hworld hjob
        refine ⟨hworld', ⟨fun j hj => ?_, .inl ⟨rfl, fun id hid => ?_⟩⟩,
          fun z hz => hz.mono hlater.1 hlater.2.1 hlater.2.2, fun z hz => hz,
          fun _ ht => ht.mono hlater.2.2⟩
        · obtain rfl := List.mem_singleton.mp hj
          exact hlater.1 _ hjob
        · obtain rfl := Option.some.inj hid
          exact hsent
      · cases tries <;> cases hshape
      · cases hshape
  answer := by
    intro db d n x id request deadline_ms k a d' hworld ⟨hheld, hshape⟩ hanswer
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | call _ _ _ => exact (hfront : False).elim
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · have hjob : P.Claimed db d job := hheld job (List.mem_singleton.mpr rfl)
      rcases hshape with ⟨hshape, hsent⟩ | ⟨verdict, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
        obtain ⟨hworld', hmay, hlater⟩ := P.answer hworld hjob (hsent id rfl) hanswer
        refine ⟨hworld', ⟨fun j hj => ?_, .inr (.inl ⟨_, _, rfl, hmay⟩)⟩,
          fun z hz => hz.mono hlater.1 hlater.2.1 hlater.2.2, fun z hz => hz,
          fun _ ht => ht.mono hlater.2.2⟩
        obtain rfl := List.mem_singleton.mp hj
        exact hlater.1 _ hjob
      · cases tries <;> cases hshape
      · cases hshape
  unanswered := by
    intro db d n x id request deadline_ms k hworld ⟨hheld, hshape⟩
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | call _ _ _ => exact (hfront : False).elim
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · have hjob : P.Claimed db d job := hheld job (List.mem_singleton.mpr rfl)
      rcases hshape with ⟨hshape, -⟩ | ⟨verdict, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
        exact ⟨⟨hheld, .inr (.inl ⟨_, _, rfl, P.unanswered hworld hjob⟩)⟩, fun z hz => hz⟩
      · cases tries <;> cases hshape
      · cases hshape
  event := by
    intro db d n e xs d' hworld hmem hevent
    obtain ⟨⟨e', fs⟩, -, heq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hworld', hlater⟩ := P.event hworld hevent
    refine ⟨hworld', fun z hz => hz.mono hlater.1 hlater.2.1 hlater.2.2, fun x hx => ?_, ?_,
      fun _ ht => ht.mono hlater.2.2⟩
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨(fun _ hj => nomatch hj), front f, P.fronts f, rfl⟩, fun z _ _ hj => nomatch hj⟩
    · rw [List.pairwise_map]
      exact List.pairwise_of_forall fun _ _ _ hj => nomatch hj

end Proof

/-- The request is under a key, for a job of the table with that work, under one of its runs
so far. -/
def ClaimedFor (q : Queue W) (ref : TableRef S Int64 JobRow) (db : S) (r : Option Run × W) : Prop :=
  ∃ run, r.1 = some run ∧ q.HasM ref db run r.2

/-- A transaction keeps `I` and every job of the table, from a database in `I`. -/
def Safe (I : S → Prop) (q : Queue W) (ref : TableRef S Int64 JobRow) {β : Type}
    (t : TxnME S E β) : Prop :=
  ∀ m ids i db a db' i', I db → Queue.IdWell ref db → t.run m ids i db = .ok (a, db', i') →
    I db' ∧ Queue.IdWell ref db' ∧ ∀ run w, q.HasM ref db run w → q.HasM ref db' run w

theorem Safe.of_keeps {I : S → Prop} {β : Type} {t : TxnME S E β} (hI : t.Preserves I)
    (hkeeps : q.KeepsM ref t) : Safe I q ref t := fun m ids i db a db' i' hdb hwell hrun =>
  ⟨hI.run_ok hdb hrun, hkeeps m ids i db a db' i' hwell hrun⟩

/-- A `Safe` transaction that commits keeps `I`, the ids, and each call's job in the table. -/
theorem safe_commit {I : S → Prop} {β : Type} {t : TxnME S E β} {db db' : S} {d : Held W M D}
    {moment : Moment} {ids : Nat → Int64} {a : β} {used : Nat} (htxn : Safe I q ref t)
    (hworld : I db ∧ Queue.IdWell ref db ∧ Idempotent.Holds (ClaimedFor q ref db) d)
    (hrun : t.run moment ids 0 db = .ok (a, db', used)) :
    (I db' ∧ Queue.IdWell ref db' ∧ Idempotent.Holds (ClaimedFor q ref db') d) ∧
      (∀ j : Job W, q.HasM ref db j.run j.work → q.HasM ref db' j.run j.work) ∧
      ∀ (_ : Job W) (_ : Verdict), True → True :=
  have hkeep := htxn _ _ _ _ _ _ _ hworld.1 hworld.2.1 hrun
  ⟨⟨hkeep.1, hkeep.2.1, hworld.2.2.1, fun r hr =>
    let ⟨run, hk, hh⟩ := hworld.2.2.2 r hr
    ⟨run, hk, hkeep.2.2 _ _ hh⟩⟩, fun _ hj => hkeep.2.2 _ _ hj, fun _ _ h => h⟩

/-- The proof that every call the outside received is for a claimed job. The application's
transactions keep `I` and every job of the table (`Safe`), the claim and the finish keep `I`,
and the finish's hook keeps every job. -/
def claimed [q.payload.Lawful] (I : S → Prop) (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id) (hI : I db)
    (hwell : Queue.IdWell ref db) (hslotted : Idempotent.Slotted outside)
    (hfront : ∀ f, Service.Front (fun {_} t => Safe I q ref t) (front f))
    (hclaim : ∀ limit, (claimDueM (E := E) q ref cfg.jobs limit
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v)) :
    Proof q ref front cfg onFinish db outside hdueGet hdueSet hdueValid hstGet hstSet hstValid where
  World db d _ := I db ∧ Queue.IdWell ref db ∧ Idempotent.Holds (ClaimedFor q ref db) d
  Claimed db _ j := q.HasM ref db j.run j.work
  Txn t := Safe I q ref t
  symm _ := trivial
  init := ⟨hI, hwell, by simp [Idempotent.Holds, Idempotent.requests, hslotted.init]⟩
  fronts := hfront
  claims limit := .of_keeps (hclaim limit)
    (claimDueM_keeps q ref hkey cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid limit)
  commit htxn hworld hrun _ := safe_commit htxn hworld hrun
  finish _ hworld hrun _ :=
    safe_commit (.of_keeps (hfinish _ _ _) (finishM_keeps q ref hkey cfg.jobs onFinish honFinish _ _ _))
      hworld hrun
  claim hworld hrun _ :=
    ⟨fun j hj =>
      ⟨claimDueM_has q ref hkey cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid _
        hworld.2.1 hrun j hj, fun _ _ => trivial⟩, List.pairwise_of_forall fun _ _ => trivial⟩
  send hworld hjob :=
    ⟨⟨hworld.1, hworld.2.1, hslotted.receive hworld.2.2 ⟨_, rfl, hjob⟩⟩, trivial,
      fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  answer hworld _ _ hanswer :=
    ⟨⟨hworld.1, hworld.2.1, hslotted.answer hworld.2.2 hanswer⟩, trivial,
      fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  unanswered _ _ := trivial
  event hworld hevent :=
    ⟨⟨hworld.1, hworld.2.1, hslotted.event hworld.2.2 hevent⟩, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- **Every call the outside received is for a claimed job, and no two share a key.** In every
state of workers beside an application whose transactions keep `I` and the jobs of the table:
`I` holds, each effect the outside may have had is under a key, for a job of the table with that
work under one of its runs so far, and no two effects are under one key. -/
theorem calls_claimed [q.payload.Lawful] [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)] (I : S → Prop)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id) (hI : I db)
    (hwell : Queue.IdWell ref db) (hslotted : Idempotent.Slotted outside)
    (hfront : ∀ f, Service.Front (fun {_} t => Safe I q ref t) (front f))
    (hclaim : ∀ limit, (claimDueM (E := E) q ref cfg.jobs limit
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v)) :
    (Service.model (theApp)).toSpec.Invariant fun s =>
      I s.db ∧ Queue.IdWell ref s.db ∧ Idempotent.Holds (ClaimedFor q ref s.db) s.outside :=
  fun s hs =>
    ((claimed I hkey hI hwell hslotted hfront hclaim hfinish honFinish).tasks.invariant_all
      (fun _ => rfl) s hs).world

/-- A transaction that commits from a table within `lease_max` to one that fits leaves it
within `lease_max`, with every job held still not ahead of its row. -/
theorem leaseSafe_commit {β : Type} {t : TxnME S E β} {db db' : S} {moment : Moment}
    {ids : Nat → Int64} {a : β} {used : Nat} (htxn : LeaseSafe ref t)
    (hworld : Queue.IdWell ref db ∧ Queue.KeyNoClashM ref db ∧ Queue.LeaseBoundM ref lease_max db)
    (hrun : t.run moment ids 0 db = .ok (a, db', used)) (hfits : fits ref db' = true) :
    (Queue.IdWell ref db' ∧ Queue.KeyNoClashM ref db' ∧ Queue.LeaseBoundM ref lease_max db') ∧
      (∀ j : Job W, Leased ref db j → Leased ref db' j) ∧
      ∀ (_ : Job W) (_ : Verdict), True → True :=
  have h := htxn _ _ _ _ _ _ _ hworld.1 hworld.2.1 hworld.2.2 hrun
  ⟨⟨h.1, h.2.1, leaseBound_of_fits h.2.2.1 hfits⟩, fun _ hj => hj.mono h.2.2.2, fun _ _ hm => hm⟩

/-- A job claimed past its row's earlier lease is apart from every job that was not ahead of
its row. -/
theorem apart_of_past {db : S} {j j₀ : Job W}
    (hpast : ∀ raw, (ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt)
    (hheld : Leased ref db j₀) : LeaseApart j j₀ := fun hid hlease => by
  obtain ⟨raw, hget, hle⟩ := hheld
  have := hpast raw (hid ▸ hget)
  rw [hlease] at this
  omega

/-- The proof that no two jobs held are one job under one lease. The application's transactions
and the finish's hook keep the ids, the keys apart and every lease from going back
(`Queue.LeaseKeepsM`); the runs are those whose leases stay within `lease_max` (`fits`). -/
def leased (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (hwell : Queue.IdWell ref db) (hnc : Queue.KeyNoClashM ref db)
    (hlb : Queue.LeaseBoundM ref lease_max db)
    (hfront : ∀ f, Service.Front (fun {_} t => Queue.LeaseKeepsM ref t) (front f))
    (honFinish : ∀ j v, Queue.LeaseKeepsM ref (onFinish j v)) :
    Proof q ref front cfg onFinish db outside hdueGet hdueSet hdueValid hstGet hstSet hstValid where
  World db _ _ := Queue.IdWell ref db ∧ Queue.KeyNoClashM ref db ∧ Queue.LeaseBoundM ref lease_max db
  Claimed db _ j := Leased ref db j
  Pair := LeaseApart
  Txn t := LeaseSafe ref t
  fits := fits ref
  symm h hid hlease := h hid.symm hlease.symm
  init := ⟨hwell, hnc, hlb⟩
  fronts f := (hfront f).imp fun _ ht => .of_keeps ht
  claims limit := fun _ _ _ _ _ _ _ hwell hnc hlb hrun =>
    have h := claimDueM_leases q ref hkey hclash_same cfg.jobs
      hdueGet hdueSet hdueValid hstGet hstSet hstValid limit hwell hnc hlb hrun
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  commit htxn hworld hrun hfits := leaseSafe_commit htxn hworld hrun hfits
  finish _ hworld hrun hfits :=
    leaseSafe_commit (finishM_leaseSafe q ref hkey hclash_same cfg.jobs onFinish honFinish _ _ _)
      hworld hrun hfits
  claim hworld hrun _ :=
    have h := claimDueM_leases q ref hkey hclash_same cfg.jobs
      hdueGet hdueSet hdueValid hstGet hstSet hstValid _ hworld.1 hworld.2.1 hworld.2.2 hrun
    ⟨fun j hj => ⟨(h.2.2.2.2.1 j hj).1, fun _ hheld => apart_of_past (h.2.2.2.2.1 j hj).2 hheld⟩,
      h.2.2.2.2.2⟩
  send hworld _ := ⟨hworld, trivial, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  answer hworld _ _ _ := ⟨hworld, trivial, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  unanswered _ _ := trivial
  event hworld _ := ⟨hworld, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- Of jobs no two of which are one job under one lease, at most one is of a given job under a
given lease. -/
theorem apart_filter {l : List (Job W)} (h : l.Pairwise LeaseApart) (p : Job W → Bool)
    (hp : ∀ a b, p a = true → p b = true → a.id = b.id ∧ a.lease = b.lease) :
    (l.filter p).length ≤ 1 := by
  have hf := h.sublist (List.filter_sublist (p := p))
  match hl : l.filter p with
  | [] => simp
  | [_] => simp
  | a :: b :: rest =>
    rw [hl] at hf
    have ha : p a = true := (List.mem_filter.mp (hl ▸ List.mem_cons_self)).2
    have hb : p b = true :=
      (List.mem_filter.mp (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
    exact absurd (hp a b ha hb).2 ((List.pairwise_cons.mp hf).1 b List.mem_cons_self (hp a b ha hb).1)

/-- A transaction that keeps the jobs and records none done keeps what the outside answered of
every job done. -/
theorem answered_commit [q.payload.Lawful] {β : Type} {t : TxnME S E β} {db db' : S} {d : Held W M D}
    {n : Nat} {moment : Moment} {ids : Nat → Int64} {a : β} {used : Nat}
    (hkeeps : q.KeepsM ref t)
    (hdone : ∀ j, q.DoneM ref db' j → Answered d j.run)
    (hworld : Queue.IdWell ref db ∧ Below d n ∧ ∀ j, q.DoneM ref db j → Answered d j.run)
    (hrun : t.run moment ids 0 db = .ok (a, db', used)) :
    (Queue.IdWell ref db' ∧ Below d n ∧ ∀ j, q.DoneM ref db' j → Answered d j.run) ∧
      (∀ j : Job W, q.HasM ref db j.run j.work → q.HasM ref db' j.run j.work) ∧
      ∀ (j : Job W) (v : Verdict),
        q.HasM ref db j.run j.work ∧ (v = .ok → Answered d j.run) →
        q.HasM ref db' j.run j.work ∧ (v = .ok → Answered d j.run) :=
  have hk := hkeeps _ _ _ _ _ _ _ hworld.1 hrun
  ⟨⟨hk.1, hworld.2.1, hdone⟩, fun _ h => hk.2 _ _ h, fun _ _ h => ⟨hk.2 _ _ h.1, h.2⟩⟩

/-- The proof that a job recorded done had the call of its run answered. The application's
transactions and the finish's hook keep every job of the table and record none done, and the
outside records the answers the worker reads as `ok` (`Records`). -/
def answered [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hwell : Queue.IdWell ref db) (hnone : ∀ j, ¬ q.DoneM ref db j)
    (hrecords : Records outside fun a => decide (cfg.classify a = .ok))
    (hfront : ∀ f, Service.Front (fun {_} t => q.KeepsM ref t ∧ q.KeepsDoneM ref t) (front f))
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v))
    (hhook : ∀ j v, q.KeepsDoneM ref (onFinish j v)) :
    Proof q ref front cfg onFinish db outside hdueGet hdueSet hdueValid hstGet hstSet hstValid where
  World db d n := Queue.IdWell ref db ∧ Below d n ∧ ∀ j, q.DoneM ref db j → Answered d j.run
  Claimed db _ j := q.HasM ref db j.run j.work
  Sent d id j := Routed d id j.run
  May db d j v := q.HasM ref db j.run j.work ∧ (v = .ok → Answered d j.run)
  Txn t := q.KeepsM ref t ∧ q.KeepsDoneM ref t
  symm _ := trivial
  init := ⟨hwell, by simp [Below, hrecords.init], fun j hj => absurd hj (hnone j)⟩
  fronts := hfront
  claims limit :=
    ⟨claimDueM_keeps q ref hkey cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid limit,
      claimDueM_keepsDone q ref cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid limit⟩
  commit htxn hworld hrun _ :=
    answered_commit htxn.1 (fun j hj =>
      let ⟨j₀, hj₀, hsame⟩ := htxn.2 _ _ _ _ _ _ _ hrun j hj
      hsame ▸ hworld.2.2 j₀ hj₀) hworld hrun
  finish hmay hworld hrun _ :=
    answered_commit (finishM_keeps q ref hkey cfg.jobs onFinish honFinish _ _ _) (fun j hj =>
      match finishM_done q ref cfg.jobs onFinish hhook _ _ hmay.1 hrun hj with
      | .inl ⟨j₀, hj₀, hsame⟩ => hsame ▸ hworld.2.2 j₀ hj₀
      | .inr ⟨hv, hsame⟩ => hsame ▸ hmay.2 hv) hworld hrun
  claim hworld hrun _ :=
    ⟨fun j hj =>
      ⟨claimDueM_has q ref hkey cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid _
        hworld.1 hrun j hj, fun _ _ => trivial⟩, List.pairwise_of_forall fun _ _ => trivial⟩
  send hworld _ :=
    have h := hrecords.receive hworld.2.1
    ⟨⟨hworld.1, h.1, fun j hj => h.2.2.2 _ (hworld.2.2 j hj)⟩, h.2.1, fun _ hj => hj,
      fun id _ hs => h.2.2.1 id _ hs, fun _ _ hm => ⟨hm.1, fun hv => h.2.2.2 _ (hm.2 hv)⟩⟩
  answer hworld hjob hsent hanswer :=
    have h := hrecords.answer hanswer
    ⟨⟨hworld.1, h.1 _ hworld.2.1, fun j hj => h.2.2.1 _ (hworld.2.2 j hj)⟩,
      ⟨hjob, fun hv => h.2.2.2 _ hsent (decide_eq_true hv)⟩, fun _ hj => hj,
      fun id _ hs => h.2.1 id _ hs, fun _ _ hm => ⟨hm.1, fun hv => h.2.2.1 _ (hm.2 hv)⟩⟩
  unanswered _ hjob := ⟨hjob, fun hv => nomatch hv⟩
  event hworld hevent :=
    have h := hrecords.event hevent
    ⟨⟨hworld.1, h.1 _ hworld.2.1, fun j hj => h.2.2 _ (hworld.2.2 j hj)⟩, fun _ hj => hj,
      fun id _ hs => h.2.1 id _ hs, fun _ _ hm => ⟨hm.1, fun hv => h.2.2 _ (hm.2 hv)⟩⟩

section Views

variable [DecidableEq W]

/-- **`ClaimedOnly` and `OncePerRun` hold of the workers.** In every state of workers beside an
application whose transactions keep `I` and the jobs of the table, every call the outside
received is for a job of the table under one of its runs so far, and the outside had at most
one effect for each run. -/
theorem claimedOnly_oncePerRun [q.payload.Lawful] [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)] (I : S → Prop)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id) (hI : I db)
    (hwell : Queue.IdWell ref db) (hslotted : Idempotent.Slotted outside)
    (hfront : ∀ f, Service.Front (fun {_} t => Safe I q ref t) (front f))
    (hclaim : ∀ limit, (claimDueM (E := E) q ref cfg.jobs limit
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v)) :
    (Service.model (theApp)).toSpec.Invariant fun s =>
      ClaimedOnly (World.view q ref s) = true ∧ OncePerRun (World.view q ref s) = true := by
  intro s hs
  obtain ⟨-, -, hnodup, hgood⟩ :=
    calls_claimed (workers := workers) (answers := answers) (todo := todo) (events := events)
      (faults := faults) (idleRounds := idleRounds) (tasks_max := tasks_max) I hkey hI hwell
      hslotted hfront hclaim hfinish honFinish s hs
  have hslot : ∀ slot ∈ s.outside.slots, ∃ run, slot.key = some run ∧ q.HasM ref s.db run slot.request :=
    fun slot hmem => hgood (slot.key, slot.request) (List.mem_map.mpr ⟨slot, hmem, rfl⟩)
  refine ⟨?_, ?_⟩
  · simp only [ClaimedOnly, World.view, List.all_eq_true, List.any_eq_true]
    intro slot hmem
    obtain ⟨run, hkeyed, raw, j, hget, hdec, hid, hwork, hruns, -⟩ := hslot slot hmem
    refine ⟨j, ?_, ?_⟩
    · exact List.mem_filterMap.mpr
        ⟨raw, List.mem_map.mpr ⟨_, (TableMap.get_some_iff_mem _ _ _).mp hget, rfl⟩, hdec⟩
    · simp [hkeyed, hid, hwork, hruns]
  · simp only [OncePerRun, World.view, List.all_eq_true, Bool.and_eq_true]
    intro slot hmem
    obtain ⟨run, hkeyed, -⟩ := hslot slot hmem
    refine ⟨by simp [hkeyed], ?_⟩
    have hsub : ((s.outside.slots.filter (·.key == slot.key)).filterMap (·.key)).Sublist
        (s.outside.slots.filterMap (·.key)) := (List.filter_sublist).filterMap _
    have hnd : ((s.outside.slots.filter (·.key == slot.key)).filterMap (·.key)).Nodup :=
      hsub.nodup (by simpa [Idempotent.requests, List.filterMap_map, Function.comp_def] using hnodup)
    have hall : (s.outside.slots.filter (·.key == slot.key)).filterMap (·.key) =
        List.replicate (s.outside.slots.filter (·.key == slot.key)).length run := by
      have : ∀ x ∈ s.outside.slots.filter (·.key == slot.key), x.key = some run := fun x hx => by
        have := (List.mem_filter.mp hx).2
        rw [← hkeyed]; simpa using this
      generalize s.outside.slots.filter (·.key == slot.key) = picked at this
      induction picked with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filterMap_cons, this x List.mem_cons_self, List.length_cons,
          List.replicate_succ, ih fun y hy => this y (List.mem_cons_of_mem _ hy)]
    rw [hall] at hnd
    exact decide_eq_true (List.nodup_replicate.mp hnd)

omit [DecidableEq W] in
/-- **`OneLease` holds of the workers: no two attempts in flight are of one job under one
lease.** In every state of workers beside an application whose transactions keep the ids, the
keys apart and every lease from going back, reached by runs whose leases stay within
`lease_max`: at most one attempt in flight holds the lease its job's pending row has, and no
two hold one lease of one job, whatever the row has. -/
theorem oneLease [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)]
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (hwell : Queue.IdWell ref db) (hnc : Queue.KeyNoClashM ref db)
    (hlb : Queue.LeaseBoundM ref lease_max db)
    (hfront : ∀ f, Service.Front (fun {_} t => Queue.LeaseKeepsM ref t) (front f))
    (honFinish : ∀ j v, Queue.LeaseKeepsM ref (onFinish j v)) :
    ((Service.model (theApp)).toSpecWith fun s => fits ref s.db).Invariant fun s =>
      OneLease (World.view q ref s) = true ∧ LeasesApart (World.view q ref s) = true := by
  intro s hs
  have hholds := ((leased (front := front) (cfg := cfg) (outside := outside) hkey hclash_same hwell
    hnc hlb hfront honFinish).tasks (workers := workers) (answers := answers) (todo := todo)
    (events := events) (faults := faults) (idleRounds := idleRounds)
    (tasks_max := tasks_max)).invariant s hs
  have hapart : (World.view q ref s).attempts.Pairwise LeaseApart := by
    refine List.Pairwise.filterMap _ (fun r r' hrr a ha b hb => ?_) hholds.apart
    have hstart : ∀ (r : Service.Running (F ⊕ Of W) S A) (j : Job W),
        (match r.start with
          | .inr (_, .attempt job) => some job
          | .inr (_, .round _) | .inl _ => none) = some j →
        j ∈ held ((theApp).seat r) := by
      intro r j hj
      unfold Service.App.seat held
      split at hj
      · obtain rfl := Option.some.inj hj
        simp_all
      · cases hj
      · cases hj
    exact hrr a (hstart r a ha) b (hstart r' b hb)
  refine ⟨?_, ?_⟩
  · simp only [OneLease, List.all_eq_true, decide_eq_true_eq]
    intro j _
    refine apart_filter hapart _ fun a b ha hb => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
    exact ⟨ha.1.1.trans hb.1.1.symm, ha.1.2.trans hb.1.2.symm⟩
  · simp only [LeasesApart, List.all_eq_true, decide_eq_true_eq]
    intro a _
    refine apart_filter hapart _ fun b c hb hc => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hb hc
    exact ⟨hb.1.trans hc.1.symm, hb.2.trans hc.2.symm⟩

omit [DecidableEq W] in
/-- **`DoneAnswered` holds of the workers.** In every state of workers beside an application
whose transactions keep every job of the table and record none done, with an outside that
records the answers the worker reads as `ok`: a job recorded done had the call of its run
answered, whatever crashes, fails, is not answered or commits late. -/
theorem doneAnswered [q.payload.Lawful] [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)]
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hwell : Queue.IdWell ref db) (hnone : ∀ j, ¬ q.DoneM ref db j)
    (hrecords : Records outside fun a => decide (cfg.classify a = .ok))
    (hfront : ∀ f, Service.Front (fun {_} t => q.KeepsM ref t ∧ q.KeepsDoneM ref t) (front f))
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v))
    (hhook : ∀ j v, q.KeepsDoneM ref (onFinish j v)) :
    (Service.model (theApp)).toSpec.Invariant fun s => DoneAnswered (World.view q ref s) = true := by
  intro s hs
  have hworld := (((answered (front := front) hkey hwell hnone hrecords hfront honFinish hhook).tasks
    (workers := workers) (answers := answers) (todo := todo) (events := events) (faults := faults)
    (idleRounds := idleRounds) (tasks_max := tasks_max)).invariant_all (fun _ => rfl) s hs).world
  simp only [DoneAnswered, World.view, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  intro j hj
  by_cases hdone : j.status = .done
  · obtain ⟨raw, hraw, hdec⟩ := List.mem_filterMap.mp hj
    obtain ⟨⟨id, raw'⟩, hentry, rfl⟩ := List.mem_map.mp hraw
    obtain ⟨slot, hmem, hkeyed, hresult⟩ :=
      hworld.2.2 j ⟨id, raw', (TableMap.get_some_iff_mem _ _ _).mpr hentry, hdec, hdone⟩
    exact .inr ⟨slot, hmem, hkeyed, hresult⟩
  · exact .inl hdone

end Views

end Beside

end Lanes.Db.Lease
