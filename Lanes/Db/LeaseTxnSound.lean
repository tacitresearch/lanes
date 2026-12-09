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

variable {W Db E A : Type} [Tables Db] (q : Queue Db W) (cfg : Config A)
  (onEnd : Ending W → TxnM Db E Unit) {I : Db → Prop}

theorem record_keeps
    {onAnswer : Job W → A → Verdict → TxnM Db E Unit}
    (hfinish : ∀ job verdict answer, (finishM q cfg.jobs onEnd job verdict answer onAnswer).Preserves I)
    (job : Job W) (verdict : Verdict) (answer : Option A) :
    ∀ tries, Service.Keeps I (record (A := A) q cfg onEnd job verdict tries answer onAnswer)
  | 0 => trivial
  | tries + 1 => by
    refine ⟨hfinish _ _ _, fun o => ?_⟩
    simp only
    split
    · trivial
    · exact record_keeps hfinish job verdict answer tries

/-- A worker's task keeps what its claim and its finish preserve (`Service.invariant`). -/
theorem program_keeps (start : Start W)
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ())
    (hclaim : ∀ limit, (claimDueM q cfg.jobs onEnd limit).Preserves I)
    (hfinish : ∀ job verdict answer, (finishM q cfg.jobs onEnd job verdict answer onAnswer).Preserves I) :
    Service.Keeps I
      (program q cfg onEnd start onAnswer) := by
  cases start with
  | round limit =>
    refine ⟨hclaim limit, fun o => ?_⟩
    cases o <;> trivial
  | attempt job =>
    intro reply
    cases reply
    · exact record_keeps q cfg onEnd hfinish job _ _ _
    · exact record_keeps q cfg onEnd hfinish job _ _ _

/-- **Lease-fencing of `onAnswer`**: when `finishWithM` returns `false` (for example on a stale
lease), `finishM` commits `(false, db₁, i₁)` without executing `onAnswer`. -/
theorem finishM_uncounted {W S E A : Type} [Tables S] (q : Queue S W) (cfg : Jobs.Config)
    (onEnd : Ending W → TxnM S E Unit) (job : Job W) (verdict : Verdict) (answer : Option A)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit)
    {m : Moment} {ids : Nat → Int64} {i i₁ : Nat} {db db₁ : S}
    (hfalse : (q.finishWithM cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).run
      m ids i db = .ok (false, db₁, i₁)) :
    (finishM q cfg onEnd job verdict answer onAnswer).run m ids i db = .ok (false, db₁, i₁) := by
  unfold finishM
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [DbM.nowMs, DbM.run]
  rw [DbM.bind_eq, DbM.run_bind, hfalse]
  cases answer <;> rfl

/-! ## What a claim and a finish keep -/

section Keeps

variable {W S E : Type} [Tables S] (q : Queue S W) [q.payload.Lawful] (cfg : Jobs.Config)
  {onEnd : Ending W → TxnM S E Unit}

omit [q.payload.Lawful] in
theorem nowMs_keeps : q.KeepsM (DbM.nowMs : TxnM S E Int64) := by
  intro m ids i db a db' i' hwell hrun
  simp only [DbM.nowMs, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

omit [q.payload.Lawful] in
/-- The claims of `id :: ids` are the claim of `id`, then those of `ids`. -/
theorem claimEachM_cons_run {now_ms id : Int64} {ids : List Int64} {m : Moment} {fresh : Nat → Int64}
    {i i' : Nat} {db db' : S} {jobs : List (Job W)}
    (hrun : (claimEachM q cfg onEnd now_ms (id :: ids)).run m fresh i db = .ok (jobs, db', i')) :
    ∃ job db₁ i₁ rest,
      (q.claimM cfg onEnd id now_ms).run m fresh i db = .ok (job, db₁, i₁) ∧
      (claimEachM q cfg onEnd now_ms ids).run m fresh i₁ db₁ = .ok (rest, db', i') ∧
      jobs = job.toList ++ rest := by
  unfold claimEachM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hclaim : (q.claimM cfg onEnd id now_ms).run m fresh i db with
  | error e => rw [hclaim] at hrun; cases hrun
  | ok res =>
    obtain ⟨job, db₁, i₁⟩ := res
    rw [hclaim] at hrun
    simp only [] at hrun
    rw [DbM.bind_eq, DbM.run_bind] at hrun
    cases hrest : (claimEachM q cfg onEnd now_ms ids).run m fresh i₁ db₁ with
    | error e => rw [hrest] at hrun; cases hrun
    | ok res =>
      obtain ⟨rest, db₂, i₂⟩ := res
      rw [hrest] at hrun
      simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      exact ⟨job, db₁, i₁, rest, rfl, hrest, rfl⟩

theorem claimEachM_keeps (honEnd : ∀ e, q.KeepsM (onEnd e)) (now_ms : Int64) :
    ∀ ids, q.KeepsM (claimEachM q cfg onEnd now_ms ids)
  | [] => Queue.KeepsM.pure q []
  | id :: ids =>
    Queue.KeepsM.bind q (q.claimM_keeps cfg honEnd id now_ms) fun _ =>
      Queue.KeepsM.bind q (claimEachM_keeps honEnd now_ms ids) fun _ => Queue.KeepsM.pure q _

/-- Every job a round claimed is in the table as claimed, under its run. -/
theorem claimEachM_has (honEnd : ∀ e, q.KeepsM (onEnd e)) (now_ms : Int64) (m : Moment)
    (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' : Nat},
      q.IdWell db →
      (claimEachM q cfg onEnd now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      ∀ j ∈ jobs, q.HasM db' j.run j.work
  | [], _, _, _, _, _, _, hrun => by
    simp only [claimEachM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -, -⟩ := hrun
    exact fun _ hj => nomatch hj
  | id :: ids, i, db, db', jobs, i', hwell, hrun => by
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEachM_cons_run q cfg hrun
    have hwell₁ := (q.claimM_keeps cfg honEnd id now_ms m fresh i db job db₁ i₁ hwell hclaim).1
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain rfl : job = some j := by cases job <;> simp_all
      exact (claimEachM_keeps q cfg honEnd now_ms ids m fresh i₁ db₁ rest db' i' hwell₁ hrest).2
        _ _ (q.claimM_has cfg onEnd id now_ms m fresh i hwell hclaim)
    · exact claimEachM_has honEnd now_ms m fresh ids hwell₁ hrest j hj

theorem claimDueM_keeps (honEnd : ∀ e, q.KeepsM (onEnd e)) (limit : Nat) :
    q.KeepsM (claimDueM q cfg onEnd limit) :=
  Queue.KeepsM.bind q (nowMs_keeps q) fun now_ms =>
    Queue.KeepsM.bind q (q.listDueM_keeps now_ms _)
      fun ids => claimEachM_keeps q cfg honEnd now_ms ids

theorem claimDueM_has (honEnd : ∀ e, q.KeepsM (onEnd e)) (limit : Nat) {m : Moment}
    {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db)
    (hrun : (claimDueM q cfg onEnd limit).run
      m fresh i db = .ok (jobs, db', i')) :
    ∀ j ∈ jobs, q.HasM db' j.run j.work := by
  unfold claimDueM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hlist : (q.listDueM (eff := .write) (E := E) (Int64.ofNat m.now_ms) (min limit cfg.batch_max)).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    exact claimEachM_has q cfg honEnd _ m fresh ids
      (q.listDueM_keeps _ _ m fresh i db ids db₁ i₁
        hwell hlist).1 hrun

theorem finishM_keeps {A : Type} (honEnd : ∀ e, q.KeepsM (onEnd e))
    (job : Job W) (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit := fun _ _ _ => pure ())
    (honAnswer : ∀ j a v, q.KeepsM (onAnswer j a v) := by
      intro _ _ _; exact Queue.KeepsM.pure _ ()) :
    q.KeepsM (finishM q cfg onEnd job verdict answer onAnswer) := by
  refine Queue.KeepsM.bind q (nowMs_keeps q) fun now_ms => ?_
  refine Queue.KeepsM.bind q
    (q.finishWithM_keeps cfg onEnd honEnd job.id job.lease now_ms verdict) fun counted => ?_
  cases counted <;> cases answer <;>
    first
    | exact Queue.KeepsM.pure q _
    | exact Queue.KeepsM.bind q (honAnswer job _ verdict) fun _ => Queue.KeepsM.pure q true

end Keeps

/-! ## The leases a round claims -/

section Leases

variable {W S E : Type} [Tables S] (q : Queue S W)
  (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
    q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
  (cfg : Jobs.Config) {onEnd : Ending W → TxnM S E Unit}

/-- Two jobs held at once are not one job under one lease. -/
def LeaseApart (a b : Job W) : Prop := a.id = b.id → a.lease ≠ b.lease

/-- The job's row is in the table, its lease not behind the job's. -/
def Leased (db : S) (j : Job W) : Prop :=
  ∃ raw, (q.ref.getMap db).get j.id = some raw ∧ j.lease.toInt ≤ raw.lease.toInt

variable {q} in
theorem Leased.mono {db db' : S} {j : Job W} (hmono : q.LeaseMonoM db db')
    (h : Leased q db j) : Leased q db' j :=
  let ⟨raw, hget, hle⟩ := h
  let ⟨raw', hget', hle'⟩ := hmono _ raw hget
  ⟨raw', hget', Int.le_trans hle hle'⟩

/-- A transaction keeps the ids, the keys apart and every lease from going back, of a table
whose leases are within `lease_max`. -/
def LeaseSafe {β : Type} (t : TxnM S E β) : Prop :=
  ∀ m ids i db a db' i', q.IdWell db → q.KeyNoClashM db →
    q.LeaseBoundM lease_max db → t.run m ids i db = .ok (a, db', i') →
    q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseNonNegM db' ∧
      q.LeaseMonoM db db'

variable {q} in
theorem LeaseSafe.of_keeps {β : Type} {t : TxnM S E β} (h : q.LeaseKeepsM t) :
    LeaseSafe q t := fun m ids i db a db' i' hwell hnc hlb hrun =>
  h m ids i db a db' i' hwell hnc (fun id raw hget => (hlb id raw hget).1) hrun

theorem lease_max_room : lease_max + Scan.limit_max + 1 < 2 ^ 63 := by decide

variable {q} in
/-- Leases that are not negative, in a table that fits, are within `lease_max`. -/
theorem leaseBound_of_fits {db : S} (hnn : q.LeaseNonNegM db) (hfits : fits q db = true) :
    q.LeaseBoundM lease_max db := fun id raw hget =>
  ⟨hnn id raw hget, by
    have hmem : raw ∈ (q.ref.getMap db).rows :=
      List.mem_map.mpr ⟨_, (TableMap.get_some_iff_mem _ _ _).mp hget, rfl⟩
    simpa using List.all_eq_true.mp hfits raw hmem⟩

variable {q} in
/-- The job a claim gave and the jobs the round's later claims gave: each under its row's lease
or one behind it, past the lease its row had before the claim, and no two one job under one
lease. -/
theorem leased_cons {db db₁ db₂ : S} {job : Option (Job W)} {rest : List (Job W)}
    (hmono₁ : q.LeaseMonoM db db₁) (hmono₂ : q.LeaseMonoM db₁ db₂)
    (hjob : ∀ j, job = some j →
      (∃ raw, (q.ref.getMap db₁).get j.id = some raw ∧ raw.lease = j.lease) ∧
      ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt)
    (hrests : ∀ j ∈ rest, Leased q db₂ j ∧
      ∀ raw, (q.ref.getMap db₁).get j.id = some raw → raw.lease.toInt < j.lease.toInt)
    (hpair : rest.Pairwise LeaseApart) :
    (∀ j ∈ job.toList ++ rest, Leased q db₂ j ∧
      ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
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

include hclash_same in
/-- **Every job a round claims is under a lease no earlier claim gave.** Each is under its
row's lease or one behind it, past the lease its row had before the round, and no two are one
job under one lease; the leases of the table never go back. Of a table whose leases have room
for one increment for each id, with a hook that keeps the leases from going back and within
their bound. -/
theorem claimEachM_leases (honEnd : ∀ e, q.LeaseKeepsM (onEnd e))
    (hbound : ∀ e, q.BoundKeepsM (onEnd e)) (now_ms : Int64) (m : Moment) (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' B : Nat},
      q.IdWell db → q.KeyNoClashM db → q.LeaseBoundM B db →
      B + ids.length < 2 ^ 63 →
      (claimEachM q cfg onEnd now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseBoundM (B + ids.length) db' ∧
        q.LeaseMonoM db db' ∧
        (∀ j ∈ jobs, Leased q db' j ∧
          ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
        jobs.Pairwise LeaseApart
  | [], _, _, _, _, _, _, hwell, hnc, hlb, _, hrun => by
    simp only [claimEachM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, -⟩ := hrun
    exact ⟨hwell, hnc, hlb, Queue.LeaseMonoM.refl q _, (fun _ hj => by cases hj), List.Pairwise.nil⟩
  | id :: ids, i, db, db', jobs, i', B, hwell, hnc, hlb, hroom, hrun => by
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEachM_cons_run q cfg hrun
    simp only [List.length_cons] at hroom
    obtain ⟨hwell₁, hnc₁, hlb₁, hmono₁, hjob⟩ :=
      q.claimM_lease_step hclash_same cfg honEnd hbound id now_ms m fresh i hwell hnc hlb
        (by omega) hclaim
    obtain ⟨hwell₂, hnc₂, hlb₂, hmono₂, hrests, hpair⟩ :=
      claimEachM_leases honEnd hbound now_ms m fresh ids hwell₁ hnc₁ hlb₁ (by omega) hrest
    refine ⟨hwell₂, hnc₂, ?_, Queue.LeaseMonoM.trans q hmono₁ hmono₂, leased_cons hmono₁ hmono₂ hjob hrests hpair⟩
    rw [List.length_cons, show B + (ids.length + 1) = B + 1 + ids.length by omega]
    exact hlb₂

/-- A round is the claims of a listing no longer than one scan holds, at the moment's time. -/
theorem claimDueM_run (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat}
    (hrun : (claimDueM q cfg onEnd limit).run
      m fresh i db = .ok (jobs, db', i')) :
    ∃ ids i₁, ids.length ≤ Scan.limit_max ∧
      (claimEachM q cfg onEnd (Int64.ofNat m.now_ms) ids).run m fresh i₁ db =
        .ok (jobs, db', i') := by
  unfold claimDueM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hlist : (q.listDueM (eff := .write) (E := E) (Int64.ofNat m.now_ms) (min limit cfg.batch_max)).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    obtain ⟨rfl, hlen⟩ := q.listDueM_run _ _ hlist
    exact ⟨ids, i₁, hlen, hrun⟩

include hclash_same in
/-- **A round's claims are under leases no earlier claim gave** (`claimEachM_leases`), in a
table whose leases are within `lease_max`. -/
theorem claimDueM_leases (honEnd : ∀ e, q.LeaseKeepsM (onEnd e))
    (hbound : ∀ e, q.BoundKeepsM (onEnd e)) (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db) (hnc : q.KeyNoClashM db)
    (hlb : q.LeaseBoundM lease_max db)
    (hrun : (claimDueM q cfg onEnd limit).run
      m fresh i db = .ok (jobs, db', i')) :
    q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseNonNegM db' ∧
      q.LeaseMonoM db db' ∧
      (∀ j ∈ jobs, Leased q db' j ∧
        ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
      jobs.Pairwise LeaseApart := by
  obtain ⟨ids, i₁, hlen, hrun⟩ :=
    claimDueM_run q cfg limit hrun
  have hroom := lease_max_room
  obtain ⟨hwell', hnc', hlb', hmono, hjobs, hpair⟩ :=
    claimEachM_leases q hclash_same cfg honEnd hbound _ m fresh ids hwell hnc hlb (by omega) hrun
  exact ⟨hwell', hnc', fun id raw hget => (hlb' id raw hget).1, hmono, hjobs, hpair⟩

include hclash_same in
/-- A finish keeps the leases from going back, when its hooks do. -/
theorem finishM_leaseSafe {A : Type} (honEnd : ∀ e, q.LeaseKeepsM (onEnd e))
    (job : Job W) (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit := fun _ _ _ => pure ())
    (honAnswer : ∀ j a v, q.LeaseKeepsM (onAnswer j a v) := by
      intro _ _ _; exact Queue.LeaseKeepsM.pure _ ()) :
    LeaseSafe q (finishM q cfg onEnd job verdict answer onAnswer) := by
  intro m ids i db b db' i' hwell hnc hlb hrun
  unfold finishM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hfin : (q.finishWithM cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).run m ids i db with
  | error e => rw [hfin] at hrun; cases hrun
  | ok res =>
    obtain ⟨counted, db₁, i₁⟩ := res
    rw [hfin] at hrun
    have hroom := lease_max_room
    obtain ⟨hwell₁, hnc₁, hnn₁, hmono₁⟩ :=
      q.finishWithM_lease_step hclash_same cfg onEnd honEnd job.id job.lease _ verdict m ids i
        hwell hnc hlb (by omega) hfin
    cases counted <;> cases answer
    · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact ⟨hwell₁, hnc₁, hnn₁, hmono₁⟩
    · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact ⟨hwell₁, hnc₁, hnn₁, hmono₁⟩
    · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact ⟨hwell₁, hnc₁, hnn₁, hmono₁⟩
    · rename_i ans
      simp only [] at hrun
      rw [DbM.bind_eq, DbM.run_bind] at hrun
      cases hans : (onAnswer job ans verdict).run m ids i₁ db₁ with
      | error e => rw [hans] at hrun; cases hrun
      | ok res₂ =>
        obtain ⟨_, db₂, i₂⟩ := res₂
        rw [hans] at hrun
        simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        obtain ⟨hwell₂, hnc₂, hnn₂, hmono₂⟩ :=
          honAnswer job ans verdict m ids i₁ db₁ _ db₂ i₂ hwell₁ hnc₁ hnn₁ hans
        exact ⟨hwell₂, hnc₂, hnn₂, Queue.LeaseMonoM.trans q hmono₁ hmono₂⟩

end Leases

/-! ## Only a finish records a job done -/

section Done

variable {W S E : Type} [Tables S] (q : Queue S W) (cfg : Jobs.Config)
  {onEnd : Ending W → TxnM S E Unit}

theorem nowMs_keepsDone : q.KeepsDoneM (DbM.nowMs : TxnM S E Int64) := by
  intro m ids i db a db' i' hrun j hj
  simp only [DbM.nowMs, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨j, hj, rfl⟩

theorem claimEachM_keepsDone (hhook : ∀ e, q.KeepsDoneM (onEnd e)) (now_ms : Int64) :
    ∀ ids, q.KeepsDoneM (claimEachM q cfg onEnd now_ms ids)
  | [] => Queue.KeepsDoneM.pure q []
  | id :: ids =>
    Queue.KeepsDoneM.bind q (q.claimM_keepsDone cfg hhook id now_ms) fun _ =>
      Queue.KeepsDoneM.bind q (claimEachM_keepsDone hhook now_ms ids) fun _ =>
        Queue.KeepsDoneM.pure q _

/-- **No round records a job done**, when its hook records none. -/
theorem claimDueM_keepsDone (hhook : ∀ e, q.KeepsDoneM (onEnd e)) (limit : Nat) :
    q.KeepsDoneM (claimDueM q cfg onEnd limit) :=
  Queue.KeepsDoneM.bind q (nowMs_keepsDone q) fun now_ms =>
    Queue.KeepsDoneM.bind q
      (fun m ids i db a db' i' hrun j hj => by
        obtain ⟨rfl, -⟩ := q.listDueM_run _ _ hrun
        exact ⟨j, hj, rfl⟩)
      fun ids => claimEachM_keepsDone q cfg hhook now_ms ids

/-- **A finish records a job done only on verdict `ok`, under the attempt's run.** A job done
after the finish of an attempt whose job the table holds under its run was done before it, or
is under the attempt's run and the verdict was `ok`. -/
theorem finishM_done {A : Type} (honEnd : ∀ e, q.KeepsDoneM (onEnd e)) (job : Job W)
    (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit := fun _ _ _ => pure ())
    (honAnswer : ∀ j a v, q.KeepsDoneM (onAnswer j a v) := by
      intro _ _ _; exact Queue.KeepsDoneM.pure _ ())
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {counted : Bool} {i' : Nat}
    (hhas : q.HasM db job.run job.work)
    (hrun : (finishM q cfg onEnd job verdict answer onAnswer).run m ids i db =
      .ok (counted, db', i'))
    {j' : Job W} (hj' : q.DoneM db' j') :
    (∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run) ∨ (verdict = .ok ∧ job.run = j'.run) := by
  unfold finishM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hfin : (q.finishWithM cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).run m ids i db with
  | error e => rw [hfin] at hrun; cases hrun
  | ok res =>
    obtain ⟨c, db₁, i₁⟩ := res
    rw [hfin] at hrun
    have ⟨j₁, hj₁, heq₁⟩ : ∃ j₁, q.DoneM db₁ j₁ ∧ j₁.run = j'.run := by
      cases c <;> cases answer
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun; exact ⟨j', hj', rfl⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun; exact ⟨j', hj', rfl⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun; exact ⟨j', hj', rfl⟩
      · rename_i ans
        simp only [] at hrun
        rw [DbM.bind_eq, DbM.run_bind] at hrun
        cases hans : (onAnswer job ans verdict).run m ids i₁ db₁ with
        | error e => rw [hans] at hrun; cases hrun
        | ok res₂ =>
          obtain ⟨_, db₂, i₂⟩ := res₂
          rw [hans] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact honAnswer job ans verdict m ids i₁ db₁ _ db₂ i₂ hans j' hj'
    refine (q.finishWithM_done cfg onEnd honEnd _ _ _ verdict hfin hj₁).imp
      (fun ⟨j₀, hj₀, h₀⟩ => ⟨j₀, hj₀, h₀.trans heq₁⟩) ?_
    rintro ⟨hv, raw, j, hget, hdec, hevery, hjrun⟩
    obtain ⟨raw₀, j₀, hget₀, hdec₀, hid₀, -, -, hruns₀⟩ := hhas
    rw [show job.run.job = job.id from rfl, hget, Option.some.injEq] at hget₀
    subst hget₀
    rw [hdec, Option.some.injEq] at hdec₀
    subst hdec₀
    exact ⟨hv, (hjrun.trans heq₁) ▸ Run.ext hid₀.symm (hruns₀ hevery).symm⟩

end Done

end Lanes.Db.Lease
