/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.ServiceTasksSound
public import Lanes.Db.JobsSound
public import Lanes.Db.LeaseCheck

/-! The lease worker issues two transactions, a claim and a finish: what they keep of the jobs, the leases a round claims, and that only a finish records a job done. -/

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
    (layout : JobRow.Layout ref.codec.of)
    (hclaim : ∀ limit,
      (claimDueM (E := E) q ref cfg.jobs limit layout).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I) :
    Service.Keeps I
      (program q ref cfg onFinish start layout) := by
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

omit [q.payload.Lawful] in
/-- The claims of `id :: ids` are the claim of `id`, then those of `ids`. -/
theorem claimEachM_cons_run {now_ms id : Int64} {ids : List Int64} {m : Moment} {fresh : Nat → Int64}
    {i i' : Nat} {db db' : S} {jobs : List (Job W)}
    (hrun : (claimEachM (E := E) q ref cfg now_ms (id :: ids)).run m fresh i db = .ok (jobs, db', i')) :
    ∃ job db₁ i₁ rest,
      (q.claimM (E := E) ref cfg id now_ms).run m fresh i db = .ok (job, db₁, i₁) ∧
      (claimEachM (E := E) q ref cfg now_ms ids).run m fresh i₁ db₁ = .ok (rest, db', i') ∧
      jobs = job.toList ++ rest := by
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
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      exact ⟨job, db₁, i₁, rest, rfl, hrest, rfl⟩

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
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEachM_cons_run q ref cfg hrun
    have hwell₁ := (q.claimM_keeps ref hkey cfg id now_ms m fresh i db job db₁ i₁ hwell hclaim).1
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain rfl : job = some j := by cases job <;> simp_all
      exact (claimEachM_keeps q ref hkey cfg now_ms ids m fresh i₁ db₁ rest db' i' hwell₁ hrest).2
        _ _ (q.claimM_has ref hkey cfg id now_ms m fresh i hwell hclaim)
    · exact claimEachM_has now_ms m fresh ids hwell₁ hrest j hj

variable (layout : JobRow.Layout ref.codec.of)

include hkey in
theorem claimDueM_keeps (limit : Nat) :
    q.KeepsM ref
      (claimDueM (E := E) q ref cfg limit layout) :=
  Queue.KeepsM.bind q (nowMs_keeps q ref) fun now_ms =>
    Queue.KeepsM.bind q (q.listDueM_keeps ref now_ms _ layout)
      fun ids => claimEachM_keeps q ref hkey cfg now_ms ids

include hkey in
theorem claimDueM_has (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : Queue.IdWell ref db)
    (hrun : (claimDueM (E := E) q ref cfg limit layout).run
      m fresh i db = .ok (jobs, db', i')) :
    ∀ j ∈ jobs, q.HasM ref db' j.run j.work := by
  unfold claimDueM at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  cases hlist : (q.listDueM (eff := .write) (E := E) ref (Int64.ofNat m.now_ms) (min limit cfg.batch_max)
      layout).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    exact claimEachM_has q ref hkey cfg _ m fresh ids
      (q.listDueM_keeps ref _ _ layout m fresh i db ids db₁ i₁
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

variable {ref} in
/-- The job a claim gave and the jobs the round's later claims gave: each under its row's lease
or one behind it, past the lease its row had before the claim, and no two one job under one
lease. -/
theorem leased_cons {db db₁ db₂ : S} {job : Option (Job W)} {rest : List (Job W)}
    (hmono₁ : Queue.LeaseMonoM ref db db₁) (hmono₂ : Queue.LeaseMonoM ref db₁ db₂)
    (hjob : ∀ j, job = some j →
      (∃ raw, (ref.getMap db₁).get j.id = some raw ∧ raw.lease = j.lease) ∧
      ∀ raw, (ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt)
    (hrests : ∀ j ∈ rest, Leased ref db₂ j ∧
      ∀ raw, (ref.getMap db₁).get j.id = some raw → raw.lease.toInt < j.lease.toInt)
    (hpair : rest.Pairwise LeaseApart) :
    (∀ j ∈ job.toList ++ rest, Leased ref db₂ j ∧
      ∀ raw, (ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
      (job.toList ++ rest).Pairwise LeaseApart := by
  refine ⟨fun j hj => ?_, List.pairwise_append.mpr ⟨?_, hpair, fun a ha b hb hid hlease => ?_⟩⟩
  · rcases List.mem_append.mp hj with hj | hj
    · obtain rfl : job = some j := by cases job <;> simp_all
      obtain ⟨⟨raw', hget', hlease'⟩, hpast⟩ := hjob j rfl
      exact ⟨Leased.mono hmono₂ ⟨raw', hget', by rw [hlease']; exact Int.le_refl _⟩, hpast⟩
    · refine ⟨(hrests j hj).1, fun raw hget => ?_⟩
      obtain ⟨raw₁, hget₁, hle₁⟩ := hmono₁ _ raw hget
      exact Int.lt_of_le_of_lt hle₁ ((hrests j hj).2 raw₁ hget₁)
  · cases job <;> simp
  · obtain rfl : job = some a := by cases job <;> simp_all
    obtain ⟨⟨raw', hget', hlease'⟩, -⟩ := hjob a rfl
    have := (hrests b hb).2 raw' (hid ▸ hget')
    rw [hlease', hlease] at this
    exact Int.lt_irrefl _ this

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
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEachM_cons_run q ref cfg hrun
    simp only [List.length_cons] at hroom
    obtain ⟨hwell₁, hnc₁, hlb₁, hmono₁, hjob⟩ :=
      q.claimM_lease_step ref hkey hclash_same cfg id now_ms m fresh i hwell hnc hlb
        (by omega) hclaim
    obtain ⟨hwell₂, hnc₂, hlb₂, hmono₂, hrests, hpair⟩ :=
      claimEachM_leases now_ms m fresh ids hwell₁ hnc₁ hlb₁ (by omega) hrest
    refine ⟨hwell₂, hnc₂, ?_, hmono₁.trans hmono₂, leased_cons hmono₁ hmono₂ hjob hrests hpair⟩
    rw [List.length_cons, show B + (ids.length + 1) = B + 1 + ids.length by omega]
    exact hlb₂

variable (layout : JobRow.Layout ref.codec.of)

/-- A round is the claims of a listing no longer than one scan holds, at the moment's time. -/
theorem claimDueM_run (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat}
    (hrun : (claimDueM (E := E) q ref cfg limit layout).run
      m fresh i db = .ok (jobs, db', i')) :
    ∃ ids i₁, ids.length ≤ Scan.limit_max ∧
      (claimEachM (E := E) q ref cfg (Int64.ofNat m.now_ms) ids).run m fresh i₁ db =
        .ok (jobs, db', i') := by
  unfold claimDueM at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, Queue.dbm_run_bind] at hrun
  cases hlist : (q.listDueM (eff := .write) (E := E) ref (Int64.ofNat m.now_ms) (min limit cfg.batch_max)
      layout).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    obtain ⟨rfl, hlen⟩ := q.listDueM_run ref _ _ layout hlist
    exact ⟨ids, i₁, hlen, hrun⟩

include hkey hclash_same in
/-- **A round's claims are under leases no earlier claim gave** (`claimEachM_leases`), in a
table whose leases are within `lease_max`. -/
theorem claimDueM_leases (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : Queue.IdWell ref db) (hnc : Queue.KeyNoClashM ref db)
    (hlb : Queue.LeaseBoundM ref lease_max db)
    (hrun : (claimDueM (E := E) q ref cfg limit layout).run
      m fresh i db = .ok (jobs, db', i')) :
    Queue.IdWell ref db' ∧ Queue.KeyNoClashM ref db' ∧ Queue.LeaseNonNegM ref db' ∧
      Queue.LeaseMonoM ref db db' ∧
      (∀ j ∈ jobs, Leased ref db' j ∧
        ∀ raw, (ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
      jobs.Pairwise LeaseApart := by
  obtain ⟨ids, i₁, hlen, hrun⟩ :=
    claimDueM_run q ref cfg layout limit hrun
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

variable (layout : JobRow.Layout ref.codec.of)

/-- **No round records a job done.** -/
theorem claimDueM_keepsDone (limit : Nat) :
    q.KeepsDoneM ref
      (claimDueM (E := E) q ref cfg limit layout) :=
  Queue.KeepsDoneM.bind q (nowMs_keepsDone q ref) fun now_ms =>
    Queue.KeepsDoneM.bind q
      (fun m ids i db a db' i' hrun j hj => by
        obtain ⟨rfl, -⟩ := q.listDueM_run ref _ _ layout hrun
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

end Lanes.Db.Lease
