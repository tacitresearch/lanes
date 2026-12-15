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

variable {W Db E A : Type} [DbState Db] (q : Queue Db W) (cfg : Config A)
  (onEnd : Ending W → TxnM Db E Unit) {I : Db → Prop}

theorem record_preserves
    {onAnswer : Job W → A → Verdict → TxnM Db E Unit}
    (hfinish : ∀ job verdict answer, (finish q cfg.jobs onEnd job verdict answer onAnswer).Preserves I)
    (job : Job W) (verdict : Verdict) (answer : Option A) :
    ∀ tries, Service.Preserves I (record (A := A) q cfg onEnd job verdict tries answer onAnswer)
  | 0 => trivial
  | tries + 1 => by
    refine ⟨hfinish _ _ _, fun o => ?_⟩
    simp only
    split
    · trivial
    · exact record_preserves hfinish job verdict answer tries

/-- A worker's task keeps what its claim and its finish preserve (`Service.invariant`). -/
theorem program_preserves (start : Start W)
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ())
    (hclaim : ∀ limit, (claimDue q cfg.jobs onEnd limit).Preserves I)
    (hfinish : ∀ job verdict answer, (finish q cfg.jobs onEnd job verdict answer onAnswer).Preserves I) :
    Service.Preserves I
      (workflow q cfg onEnd start onAnswer) := by
  cases start with
  | round limit =>
    refine ⟨hclaim limit, fun o => ?_⟩
    cases o <;> trivial
  | attempt job =>
    intro reply
    cases reply
    · exact record_preserves q cfg onEnd hfinish job _ _ _
    · exact record_preserves q cfg onEnd hfinish job _ _ _

/-- **Lease-fencing of `onAnswer`**: when `finishWith` returns `false` (for example on a stale
lease), `finish` commits `(false, db₁, i₁)` without executing `onAnswer`. -/
theorem finish_uncounted {W S E A : Type} [DbState S] (q : Queue S W) (cfg : Jobs.Config)
    (onEnd : Ending W → TxnM S E Unit) (job : Job W) (verdict : Verdict) (answer : Option A)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit)
    {m : Moment} {ids : Nat → Int64} {i i₁ : Nat} {db db₁ : S}
    (hfalse : (q.finishWith cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).run
      m ids i db = .ok (false, db₁, i₁)) :
    (finish q cfg onEnd job verdict answer onAnswer).run m ids i db = .ok (false, db₁, i₁) := by
  unfold finish
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [DbM.nowMs, DbM.run]
  rw [DbM.bind_eq, DbM.run_bind, hfalse]
  cases answer <;> rfl

/-! ## Step rules for the worker's transactions

What every claim keeps, a round keeps; what the finish and the answer's hook keep, `finish` keeps.
A proof about a worker states its own facts of `Queue.claim`, `Queue.finishWith` and `onAnswer`
(`Queue.wp_claim`, `Queue.wp_finishWith`) and takes the walk over the round from here. -/

section StepRules

variable {W S E : Type} [DbState S] (q : Queue S W) (cfg : Jobs.Config)
  (onEnd : Ending W → TxnM S E Unit)

theorem wp_claimEach (now_ms : Int64) {P : S → Prop} (m : Moment)
    (hclaim : ∀ id db, P db → (q.claim cfg onEnd id now_ms).wp (fun _ db' => P db') m db) :
    ∀ (ids : List Int64) (db : S), P db →
      (claimEach q cfg onEnd now_ms ids).wp (fun _ db' => P db') m db
  | [], _, h => by
    unfold claimEach
    rw [DbM.pure_eq, DbM.wp_pure]
    exact h
  | id :: ids, db, h => by
    unfold claimEach
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (hclaim id db h) fun _ db₁ h₁ => ?_
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (wp_claimEach now_ms m hclaim ids db₁ h₁) fun _ _ h₂ => ?_
    rw [DbM.pure_eq, DbM.wp_pure]
    exact h₂

/-- **A round keeps what each of its claims keeps**, at the round's moment. -/
theorem wp_claimDue (limit : Nat) {P : S → Prop} (m : Moment) (db : S) (h : P db)
    (hclaim : ∀ id db₁, P db₁ →
      (q.claim cfg onEnd id (Int64.ofNat m.now_ms)).wp (fun _ db' => P db') m db₁) :
    (claimDue q cfg onEnd limit).wp (fun _ db' => P db') m db := by
  unfold claimDue
  rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs, DbM.bind_eq, DbM.wp_bind]
  unfold Queue.listDue
  db_wp
  exact wp_claimEach q cfg onEnd _ m hclaim _ db h

/-- **A finish keeps what its record and its answer's hook keep**: `onAnswer` is asked only for
the answer given, on the database the record left. -/
theorem wp_finish {A : Type} (job : Job W) (verdict : Verdict) (answer : Option A)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit) {P : S → Prop} (m : Moment) (db : S)
    (hrecord : (q.finishWith cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).wp
      (fun _ db' => P db') m db)
    (hanswer : ∀ a db₁, answer = some a → P db₁ →
      (onAnswer job a verdict).wp (fun _ db' => P db') m db₁) :
    (finish q cfg onEnd job verdict answer onAnswer).wp (fun _ db' => P db') m db := by
  unfold finish
  rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs, DbM.bind_eq, DbM.wp_bind]
  refine DbM.wp_mono hrecord fun counted db₁ h₁ => ?_
  cases counted <;> cases answer
  · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact h₁
  · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact h₁
  · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact h₁
  · dsimp only
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (hanswer _ db₁ rfl h₁) fun _ _ h₂ => ?_
    rw [DbM.pure_eq, DbM.wp_pure]
    exact h₂

/-- **Both worker transactions keep `P`** when every claim, every record and the answer's hook do:
the step rule for `Lease.cmdHandler`, with no walk over `claimDue` or `finish`. -/
theorem wp_cmdHandler {A R : Type} (onAnswer : Job W → A → Verdict → TxnM S E Unit)
    (cmd : Cmd W A R) {P : S → Prop} (m : Moment) (db : S) (h : P db)
    (hclaim : ∀ id db₁, P db₁ →
      (q.claim cfg onEnd id (Int64.ofNat m.now_ms)).wp (fun _ db' => P db') m db₁)
    (hrecord : ∀ id lease verdict,
      (q.finishWith cfg onEnd id lease (Int64.ofNat m.now_ms) verdict).wp (fun _ db' => P db') m db)
    (hanswer : ∀ job a verdict db₁, P db₁ →
      (onAnswer job a verdict).wp (fun _ db' => P db') m db₁) :
    ((cmdHandler q cfg onEnd onAnswer).run cmd).wp (fun _ db' => P db') m db := by
  cases cmd with
  | claim limit => exact wp_claimDue q cfg onEnd limit m db h hclaim
  | finish job verdict answer =>
    exact wp_finish q cfg onEnd job verdict answer onAnswer m db (hrecord _ _ _)
      fun a db₁ _ h₁ => hanswer job a verdict db₁ h₁

/-- **Both worker transactions keep a fact that a row written again in place, `onEnd` and
`onAnswer` keep.** When `P` keeps the table's ids well and holds after the table's row at one id is
written again under that id (`Queue.Reworked`), after `onEnd` and after `onAnswer`, a claim and a
finish keep `P`: a proof about a worker states those three facts and no step of the claim or
the finish. -/
theorem wp_cmdHandler_reworked [q.payload.Lawful] {A R : Type}
    (onAnswer : Job W → A → Verdict → TxnM S E Unit) (cmd : Cmd W A R) {P : S → Prop} (m : Moment)
    (db : S) (h : P db) (hwell : ∀ db₁, P db₁ → q.IdWell db₁)
    (hrework : ∀ db₁ t', P db₁ → q.Reworked (q.ref.getMap db₁) t' → P (q.ref.setMap db₁ t'))
    (hend : ∀ e db₁, P db₁ → (onEnd e).wp (fun _ db' => P db') m db₁)
    (hanswer : ∀ job a verdict db₁, P db₁ →
      (onAnswer job a verdict).wp (fun _ db' => P db') m db₁) :
    ((cmdHandler q cfg onEnd onAnswer).run cmd).wp (fun _ db' => P db') m db :=
  wp_cmdHandler q cfg onEnd onAnswer cmd m db h
    (fun id db₁ h₁ => q.wp_claim_reworked cfg onEnd id _ m db₁ h₁ (hwell db₁ h₁)
      (hrework db₁ · h₁) hend)
    (fun id lease verdict => q.wp_finishWith_reworked cfg onEnd id lease _ verdict m db h
      (hwell db h) (hrework db · h) hend)
    hanswer

end StepRules

/-! ## What a claim and a finish keep -/

section Keeps

variable {W S E : Type} [DbState S] (q : Queue S W) [q.payload.Lawful] (cfg : Jobs.Config)
  {onEnd : Ending W → TxnM S E Unit}

omit [q.payload.Lawful] in
theorem nowMs_keeps : q.Keeps (DbM.nowMs : TxnM S E Int64) := by
  intro m ids i db a db' i' hwell hrun
  simp only [DbM.nowMs, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

omit [q.payload.Lawful] in
/-- The claims of `id :: ids` are the claim of `id`, then those of `ids`. -/
theorem claimEach_cons_run {now_ms id : Int64} {ids : List Int64} {m : Moment} {fresh : Nat → Int64}
    {i i' : Nat} {db db' : S} {jobs : List (Job W)}
    (hrun : (claimEach q cfg onEnd now_ms (id :: ids)).run m fresh i db = .ok (jobs, db', i')) :
    ∃ job db₁ i₁ rest,
      (q.claim cfg onEnd id now_ms).run m fresh i db = .ok (job, db₁, i₁) ∧
      (claimEach q cfg onEnd now_ms ids).run m fresh i₁ db₁ = .ok (rest, db', i') ∧
      jobs = job.toList ++ rest := by
  unfold claimEach at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hclaim : (q.claim cfg onEnd id now_ms).run m fresh i db with
  | error e => rw [hclaim] at hrun; cases hrun
  | ok res =>
    obtain ⟨job, db₁, i₁⟩ := res
    rw [hclaim] at hrun
    simp only [] at hrun
    rw [DbM.bind_eq, DbM.run_bind] at hrun
    cases hrest : (claimEach q cfg onEnd now_ms ids).run m fresh i₁ db₁ with
    | error e => rw [hrest] at hrun; cases hrun
    | ok res =>
      obtain ⟨rest, db₂, i₂⟩ := res
      rw [hrest] at hrun
      simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      exact ⟨job, db₁, i₁, rest, rfl, hrest, rfl⟩

theorem claimEach_keeps (honEnd : ∀ e, q.Keeps (onEnd e)) (now_ms : Int64) :
    ∀ ids, q.Keeps (claimEach q cfg onEnd now_ms ids)
  | [] => Queue.Keeps.pure q []
  | id :: ids =>
    Queue.Keeps.bind q (q.claim_keeps cfg honEnd id now_ms) fun _ =>
      Queue.Keeps.bind q (claimEach_keeps honEnd now_ms ids) fun _ => Queue.Keeps.pure q _

/-- Every job a round claimed is in the table as claimed, under its run. -/
theorem claimEach_has (honEnd : ∀ e, q.Keeps (onEnd e)) (now_ms : Int64) (m : Moment)
    (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' : Nat},
      q.IdWell db →
      (claimEach q cfg onEnd now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      ∀ j ∈ jobs, q.Has db' j.run j.work
  | [], _, _, _, _, _, _, hrun => by
    simp only [claimEach, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -, -⟩ := hrun
    exact fun _ hj => nomatch hj
  | id :: ids, i, db, db', jobs, i', hwell, hrun => by
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEach_cons_run q cfg hrun
    have hwell₁ := (q.claim_keeps cfg honEnd id now_ms m fresh i db job db₁ i₁ hwell hclaim).1
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain rfl : job = some j := by cases job <;> simp_all
      exact (claimEach_keeps q cfg honEnd now_ms ids m fresh i₁ db₁ rest db' i' hwell₁ hrest).2
        _ _ (q.claim_has cfg onEnd id now_ms m fresh i hwell hclaim)
    · exact claimEach_has honEnd now_ms m fresh ids hwell₁ hrest j hj

theorem claimDue_keeps (honEnd : ∀ e, q.Keeps (onEnd e)) (limit : Nat) :
    q.Keeps (claimDue q cfg onEnd limit) :=
  Queue.Keeps.bind q (nowMs_keeps q) fun now_ms =>
    Queue.Keeps.bind q (q.listDue_keeps now_ms _)
      fun ids => claimEach_keeps q cfg honEnd now_ms ids

theorem claimDue_has (honEnd : ∀ e, q.Keeps (onEnd e)) (limit : Nat) {m : Moment}
    {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db)
    (hrun : (claimDue q cfg onEnd limit).run
      m fresh i db = .ok (jobs, db', i')) :
    ∀ j ∈ jobs, q.Has db' j.run j.work := by
  unfold claimDue at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hlist : (q.listDue (eff := .write) (E := E) (Int64.ofNat m.now_ms) (min limit cfg.batch_max)).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    exact claimEach_has q cfg honEnd _ m fresh ids
      (q.listDue_keeps _ _ m fresh i db ids db₁ i₁
        hwell hlist).1 hrun

theorem finish_keeps {A : Type} (honEnd : ∀ e, q.Keeps (onEnd e))
    (job : Job W) (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit := fun _ _ _ => pure ())
    (honAnswer : ∀ j a v, q.Keeps (onAnswer j a v) := by
      intro _ _ _; exact Queue.Keeps.pure _ ()) :
    q.Keeps (finish q cfg onEnd job verdict answer onAnswer) := by
  refine Queue.Keeps.bind q (nowMs_keeps q) fun now_ms => ?_
  refine Queue.Keeps.bind q
    (q.finishWith_keeps cfg onEnd honEnd job.id job.lease now_ms verdict) fun counted => ?_
  cases counted <;> cases answer <;>
    first
    | exact Queue.Keeps.pure q _
    | exact Queue.Keeps.bind q (honAnswer job _ verdict) fun _ => Queue.Keeps.pure q true

end Keeps

/-! ## The leases a round claims -/

section Leases

variable {W S E : Type} [DbState S] (q : Queue S W)
  (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
    q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
  (cfg : Jobs.Config) {onEnd : Ending W → TxnM S E Unit}

/-- Two jobs held at once are not one job under one lease. -/
def LeaseApart (a b : Job W) : Prop := a.id = b.id → a.lease ≠ b.lease

/-- The job's row is in the table, its lease not behind the job's. -/
def Leased (db : S) (j : Job W) : Prop :=
  ∃ raw, (q.ref.getMap db).get j.id = some raw ∧ j.lease.toInt ≤ raw.lease.toInt

variable {q} in
theorem Leased.mono {db db' : S} {j : Job W} (hmono : q.LeaseMono db db')
    (h : Leased q db j) : Leased q db' j :=
  let ⟨raw, hget, hle⟩ := h
  let ⟨raw', hget', hle'⟩ := hmono _ raw hget
  ⟨raw', hget', Int.le_trans hle hle'⟩

/-- A transaction keeps the ids, the keys apart and every lease from going back, of a table
whose leases are within `lease_max`. -/
def LeaseSafe {β : Type} (t : TxnM S E β) : Prop :=
  ∀ m ids i db a db' i', q.IdWell db → q.KeyNoClash db →
    q.LeaseBound lease_max db → t.run m ids i db = .ok (a, db', i') →
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseNonNeg db' ∧
      q.LeaseMono db db'

variable {q} in
theorem LeaseSafe.of_keeps {β : Type} {t : TxnM S E β} (h : q.LeaseKeeps t) :
    LeaseSafe q t := fun m ids i db a db' i' hwell hnc hlb hrun =>
  h m ids i db a db' i' hwell hnc (fun id raw hget => (hlb id raw hget).1) hrun

theorem lease_max_room : lease_max + Sql.Scan.limit_max + 1 < 2 ^ 63 := by decide

variable {q} in
/-- Leases that are not negative, in a table that fits, are within `lease_max`. -/
theorem leaseBound_of_fits {db : S} (hnn : q.LeaseNonNeg db) (hfits : fits q db = true) :
    q.LeaseBound lease_max db := fun id raw hget =>
  ⟨hnn id raw hget, by
    have hmem : raw ∈ (q.ref.getMap db).rows :=
      List.mem_map.mpr ⟨_, (TableMap.get_some_iff_mem _ _ _).mp hget, rfl⟩
    simpa using List.all_eq_true.mp hfits raw hmem⟩

variable {q} in
/-- The job a claim gave and the jobs the round's later claims gave: each under its row's lease
or one behind it, past the lease its row had before the claim, and no two one job under one
lease. -/
theorem leased_cons {db db₁ db₂ : S} {job : Option (Job W)} {rest : List (Job W)}
    (hmono₁ : q.LeaseMono db db₁) (hmono₂ : q.LeaseMono db₁ db₂)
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
theorem claimEach_leases (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (hbound : ∀ e, q.BoundKeeps (onEnd e)) (now_ms : Int64) (m : Moment) (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' B : Nat},
      q.IdWell db → q.KeyNoClash db → q.LeaseBound B db →
      B + ids.length < 2 ^ 63 →
      (claimEach q cfg onEnd now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseBound (B + ids.length) db' ∧
        q.LeaseMono db db' ∧
        (∀ j ∈ jobs, Leased q db' j ∧
          ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
        jobs.Pairwise LeaseApart
  | [], _, _, _, _, _, _, hwell, hnc, hlb, _, hrun => by
    simp only [claimEach, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, -⟩ := hrun
    exact ⟨hwell, hnc, hlb, Queue.LeaseMono.refl q _, (fun _ hj => by cases hj), List.Pairwise.nil⟩
  | id :: ids, i, db, db', jobs, i', B, hwell, hnc, hlb, hroom, hrun => by
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEach_cons_run q cfg hrun
    simp only [List.length_cons] at hroom
    obtain ⟨hwell₁, hnc₁, hlb₁, hmono₁, hjob⟩ :=
      q.claim_lease_step hclash_same cfg honEnd hbound id now_ms m fresh i hwell hnc hlb
        (by omega) hclaim
    obtain ⟨hwell₂, hnc₂, hlb₂, hmono₂, hrests, hpair⟩ :=
      claimEach_leases honEnd hbound now_ms m fresh ids hwell₁ hnc₁ hlb₁ (by omega) hrest
    refine ⟨hwell₂, hnc₂, ?_, Queue.LeaseMono.trans q hmono₁ hmono₂, leased_cons hmono₁ hmono₂ hjob hrests hpair⟩
    rw [List.length_cons, show B + (ids.length + 1) = B + 1 + ids.length by omega]
    exact hlb₂

/-- A round is the claims of a listing no longer than one scan holds, at the moment's time. -/
theorem claimDue_run (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat}
    (hrun : (claimDue q cfg onEnd limit).run
      m fresh i db = .ok (jobs, db', i')) :
    ∃ ids i₁, ids.length ≤ Sql.Scan.limit_max ∧
      (claimEach q cfg onEnd (Int64.ofNat m.now_ms) ids).run m fresh i₁ db =
        .ok (jobs, db', i') := by
  unfold claimDue at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hlist : (q.listDue (eff := .write) (E := E) (Int64.ofNat m.now_ms) (min limit cfg.batch_max)).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    obtain ⟨rfl, hlen⟩ := q.listDue_run _ _ hlist
    exact ⟨ids, i₁, hlen, hrun⟩

include hclash_same in
/-- **A round's claims are under leases no earlier claim gave** (`claimEach_leases`), in a
table whose leases are within `lease_max`. -/
theorem claimDue_leases (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (hbound : ∀ e, q.BoundKeeps (onEnd e)) (limit : Nat) {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db) (hnc : q.KeyNoClash db)
    (hlb : q.LeaseBound lease_max db)
    (hrun : (claimDue q cfg onEnd limit).run
      m fresh i db = .ok (jobs, db', i')) :
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseNonNeg db' ∧
      q.LeaseMono db db' ∧
      (∀ j ∈ jobs, Leased q db' j ∧
        ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
      jobs.Pairwise LeaseApart := by
  obtain ⟨ids, i₁, hlen, hrun⟩ :=
    claimDue_run q cfg limit hrun
  have hroom := lease_max_room
  obtain ⟨hwell', hnc', hlb', hmono, hjobs, hpair⟩ :=
    claimEach_leases q hclash_same cfg honEnd hbound _ m fresh ids hwell hnc hlb (by omega) hrun
  exact ⟨hwell', hnc', fun id raw hget => (hlb' id raw hget).1, hmono, hjobs, hpair⟩

include hclash_same in
/-- A finish keeps the leases from going back, when its hooks do. -/
theorem finish_leaseSafe {A : Type} (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (job : Job W) (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit := fun _ _ _ => pure ())
    (honAnswer : ∀ j a v, q.LeaseKeeps (onAnswer j a v) := by
      intro _ _ _; exact Queue.LeaseKeeps.pure _ ()) :
    LeaseSafe q (finish q cfg onEnd job verdict answer onAnswer) := by
  intro m ids i db b db' i' hwell hnc hlb hrun
  unfold finish at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hfin : (q.finishWith cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).run m ids i db with
  | error e => rw [hfin] at hrun; cases hrun
  | ok res =>
    obtain ⟨counted, db₁, i₁⟩ := res
    rw [hfin] at hrun
    have hroom := lease_max_room
    obtain ⟨hwell₁, hnc₁, hnn₁, hmono₁⟩ :=
      q.finishWith_lease_step hclash_same cfg onEnd honEnd job.id job.lease _ verdict m ids i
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
        exact ⟨hwell₂, hnc₂, hnn₂, Queue.LeaseMono.trans q hmono₁ hmono₂⟩

end Leases

/-! ## Only a finish records a job done -/

section Done

variable {W S E : Type} [DbState S] (q : Queue S W) (cfg : Jobs.Config)
  {onEnd : Ending W → TxnM S E Unit}

theorem nowMs_keepsDone : q.KeepsDone (DbM.nowMs : TxnM S E Int64) := by
  intro m ids i db a db' i' hrun j hj
  simp only [DbM.nowMs, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨j, hj, rfl⟩

theorem claimEach_keepsDone (hhook : ∀ e, q.KeepsDone (onEnd e)) (now_ms : Int64) :
    ∀ ids, q.KeepsDone (claimEach q cfg onEnd now_ms ids)
  | [] => Queue.KeepsDone.pure q []
  | id :: ids =>
    Queue.KeepsDone.bind q (q.claim_keepsDone cfg hhook id now_ms) fun _ =>
      Queue.KeepsDone.bind q (claimEach_keepsDone hhook now_ms ids) fun _ =>
        Queue.KeepsDone.pure q _

/-- **No round records a job done**, when its hook records none. -/
theorem claimDue_keepsDone (hhook : ∀ e, q.KeepsDone (onEnd e)) (limit : Nat) :
    q.KeepsDone (claimDue q cfg onEnd limit) :=
  Queue.KeepsDone.bind q (nowMs_keepsDone q) fun now_ms =>
    Queue.KeepsDone.bind q
      (fun m ids i db a db' i' hrun j hj => by
        obtain ⟨rfl, -⟩ := q.listDue_run _ _ hrun
        exact ⟨j, hj, rfl⟩)
      fun ids => claimEach_keepsDone q cfg hhook now_ms ids

/-- **A finish records a job done only on verdict `ok`, under the attempt's run.** A job done
after the finish of an attempt whose job the table holds under its run was done before it, or
is under the attempt's run and the verdict was `ok`. -/
theorem finish_done {A : Type} (honEnd : ∀ e, q.KeepsDone (onEnd e)) (job : Job W)
    (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM S E Unit := fun _ _ _ => pure ())
    (honAnswer : ∀ j a v, q.KeepsDone (onAnswer j a v) := by
      intro _ _ _; exact Queue.KeepsDone.pure _ ())
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {counted : Bool} {i' : Nat}
    (hhas : q.Has db job.run job.work)
    (hrun : (finish q cfg onEnd job verdict answer onAnswer).run m ids i db =
      .ok (counted, db', i'))
    {j' : Job W} (hj' : q.Done db' j') :
    (∃ j₀, q.Done db j₀ ∧ j₀.run = j'.run) ∨ (verdict = .ok ∧ job.run = j'.run) := by
  unfold finish at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hfin : (q.finishWith cfg onEnd job.id job.lease (Int64.ofNat m.now_ms) verdict).run m ids i db with
  | error e => rw [hfin] at hrun; cases hrun
  | ok res =>
    obtain ⟨c, db₁, i₁⟩ := res
    rw [hfin] at hrun
    have ⟨j₁, hj₁, heq₁⟩ : ∃ j₁, q.Done db₁ j₁ ∧ j₁.run = j'.run := by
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
    refine (q.finishWith_done cfg onEnd honEnd _ _ _ verdict hfin hj₁).imp
      (fun ⟨j₀, hj₀, h₀⟩ => ⟨j₀, hj₀, h₀.trans heq₁⟩) ?_
    rintro ⟨hv, raw, j, hget, hdec, hevery, hjrun⟩
    obtain ⟨raw₀, j₀, hget₀, hdec₀, hid₀, -, -, hruns₀⟩ := hhas
    rw [show job.run.job = job.id from rfl, hget, Option.some.injEq] at hget₀
    subst hget₀
    rw [hdec, Option.some.injEq] at hdec₀
    subst hdec₀
    exact ⟨hv, (hjrun.trans heq₁) ▸ Run.ext hid₀.symm (hruns₀ hevery).symm⟩

end Done

/-! ## `FOR UPDATE SKIP LOCKED` rounds (`claimDueSkip`) -/

section SkipLocked

variable {W S E : Type} [DbState S] (q : Queue S W) (cfg : Jobs.Config)
  (onEnd : Ending W → TxnM S E Unit)

/-- **A skip-locked round keeps what each of its claims keeps**, at the round's moment. -/
theorem wp_claimDueSkip (held : Int64 → Bool) (limit : Nat) {P : S → Prop} (m : Moment) (db : S)
    (h : P db)
    (hclaim : ∀ id db₁, P db₁ →
      (q.claim cfg onEnd id (Int64.ofNat m.now_ms)).wp (fun _ db' => P db') m db₁) :
    (claimDueSkip q cfg onEnd held limit).wp (fun _ db' => P db') m db := by
  unfold claimDueSkip
  rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs, DbM.bind_eq, DbM.wp_bind]
  unfold Queue.listDueSkip
  db_wp
  exact wp_claimEach q cfg onEnd _ m hclaim _ db h

/-- **A skip-locked round keeps any invariant preserved by `Queue.Reworked` and `onEnd`.** -/
theorem wp_claimDueSkip_reworked [q.payload.Lawful] (held : Int64 → Bool) (limit : Nat)
    {P : S → Prop} (m : Moment) (db : S) (h : P db)
    (hwell : ∀ db₁, P db₁ → q.IdWell db₁)
    (hrework : ∀ db₁ t', P db₁ → q.Reworked (q.ref.getMap db₁) t' → P (q.ref.setMap db₁ t'))
    (hend : ∀ e db₁, P db₁ → (onEnd e).wp (fun _ db' => P db') m db₁) :
    (claimDueSkip q cfg onEnd held limit).wp (fun _ db' => P db') m db :=
  wp_claimDueSkip q cfg onEnd held limit m db h fun id db₁ h₁ =>
    q.wp_claim_reworked cfg onEnd id _ m db₁ h₁ (hwell db₁ h₁) (hrework db₁ · h₁) hend

theorem claimDueSkip_keeps [q.payload.Lawful] {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.Keeps (onEnd e)) (held : Int64 → Bool) (limit : Nat) :
    q.Keeps (claimDueSkip q cfg onEnd held limit) :=
  Queue.Keeps.bind q (nowMs_keeps q) fun now_ms =>
    Queue.Keeps.bind q (q.listDueSkip_keeps held now_ms _)
      fun ids => claimEach_keeps q cfg honEnd now_ms ids

theorem claimDueSkip_has [q.payload.Lawful] {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.Keeps (onEnd e)) (held : Int64 → Bool) (limit : Nat)
    {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db)
    (hrun : (claimDueSkip q cfg onEnd held limit).run m fresh i db = .ok (jobs, db', i')) :
    ∀ j ∈ jobs, q.Has db' j.run j.work := by
  unfold claimDueSkip at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hlist : (q.listDueSkip (eff := .write) (E := E) held (Int64.ofNat m.now_ms)
      (min limit cfg.batch_max)).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    exact claimEach_has q cfg honEnd _ m fresh ids
      (q.listDueSkip_keeps held _ _ m fresh i db ids db₁ i₁ hwell hlist).1 hrun

/-- A skip-locked round is the claims of a listing no longer than one scan holds whose ids are
all unheld, at the moment's time. -/
theorem claimDueSkip_run (held : Int64 → Bool) (limit : Nat)
    {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat}
    (hrun : (claimDueSkip q cfg onEnd held limit).run m fresh i db = .ok (jobs, db', i')) :
    ∃ ids i₁, ids.length ≤ Sql.Scan.limit_max ∧ (∀ id ∈ ids, held id = false) ∧
      (claimEach q cfg onEnd (Int64.ofNat m.now_ms) ids).run m fresh i₁ db =
        .ok (jobs, db', i') := by
  unfold claimDueSkip at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [DbM.nowMs, DbM.run] at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases hlist : (q.listDueSkip (eff := .write) (E := E) held (Int64.ofNat m.now_ms)
      (min limit cfg.batch_max)).run m fresh i db with
  | error e => rw [hlist] at hrun; cases hrun
  | ok res =>
    obtain ⟨ids, db₁, i₁⟩ := res
    rw [hlist] at hrun
    obtain ⟨rfl, hlen, hunheld⟩ := q.listDueSkip_run held _ _ hlist
    exact ⟨ids, i₁, hlen, hunheld, hrun⟩

/-- **Every job a skip-locked round claims is under a lease no earlier claim gave**: skipping
locked rows preserves `IdWell`, `KeyNoClash`, `LeaseNonNeg`, `LeaseMono`, `Leased`, strict lease
advancement, and pairwise `LeaseApart` (`OneLease`). -/
theorem claimDueSkip_leases
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (hbound : ∀ e, q.BoundKeeps (onEnd e)) (held : Int64 → Bool) (limit : Nat)
    {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db) (hnc : q.KeyNoClash db)
    (hlb : q.LeaseBound lease_max db)
    (hrun : (claimDueSkip q cfg onEnd held limit).run m fresh i db = .ok (jobs, db', i')) :
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseNonNeg db' ∧
      q.LeaseMono db db' ∧
      (∀ j ∈ jobs, Leased q db' j ∧
        ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt) ∧
      jobs.Pairwise LeaseApart := by
  obtain ⟨ids, i₁, hlen, -, hrun⟩ := claimDueSkip_run q cfg onEnd held limit hrun
  have hroom := lease_max_room
  obtain ⟨hwell', hnc', hlb', hmono, hjobs, hpair⟩ :=
    claimEach_leases q hclash_same cfg honEnd hbound _ m fresh ids hwell hnc hlb (by omega) hrun
  exact ⟨hwell', hnc', fun id raw hget => (hlb' id raw hget).1, hmono, hjobs, hpair⟩

/-- **No skip-locked round records a job done**, when its hook records none. -/
theorem claimDueSkip_keepsDone {onEnd : Ending W → TxnM S E Unit}
    (hhook : ∀ e, q.KeepsDone (onEnd e)) (held : Int64 → Bool) (limit : Nat) :
    q.KeepsDone (claimDueSkip q cfg onEnd held limit) :=
  Queue.KeepsDone.bind q (nowMs_keepsDone q) fun now_ms =>
    Queue.KeepsDone.bind q
      (fun m ids i db a db' i' hrun j hj => by
        obtain ⟨rfl, -, -⟩ := q.listDueSkip_run held _ _ hrun
        exact ⟨j, hj, rfl⟩)
      fun ids => claimEach_keepsDone q cfg hhook now_ms ids

private theorem claim_some_id {onEnd : Ending W → TxnM S E Unit} {id now_ms : Int64}
    {m : Moment} {fresh : Nat → Int64} {i i' : Nat} {db db' : S} {j : Job W}
    (hwell : q.IdWell db)
    (hrun : (q.claim cfg onEnd id now_ms).run m fresh i db = .ok (some j, db', i')) :
    j.id = id := by
  rcases q.claim_run hrun with
    ⟨hnone, _, _⟩ | ⟨raw, j₀, hget, hdec, _, _, _, _, _, hres⟩ | ⟨_, _, _, _, _, _, _, _, hnone⟩
  · cases hnone
  · split at hres
    · obtain rfl := Option.some.inj hres
      have hraw : raw.id = id := hwell id raw hget
      have hj₀ : j₀.id = raw.id := q.decodeJobRow_id hdec
      exact (Queue.claimed_same cfg now_ms j₀).1.trans (hj₀.trans hraw)
    · cases hres
  · cases hnone

private theorem claimEach_mem_ids [q.payload.Lawful] {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.Keeps (onEnd e)) (now_ms : Int64) (m : Moment) (fresh : Nat → Int64) :
    ∀ (ids : List Int64) {i : Nat} {db db' : S} {jobs : List (Job W)} {i' : Nat},
      q.IdWell db →
      (claimEach q cfg onEnd now_ms ids).run m fresh i db = .ok (jobs, db', i') →
      ∀ j ∈ jobs, j.id ∈ ids
  | [], _, _, _, _, _, _, hrun => by
    simp only [claimEach, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -, -⟩ := hrun
    exact fun _ hj => nomatch hj
  | id :: ids, i, db, db', jobs, i', hwell, hrun => by
    obtain ⟨job, db₁, i₁, rest, hclaim, hrest, rfl⟩ := claimEach_cons_run q cfg hrun
    have hwell₁ := (q.claim_keeps cfg honEnd id now_ms m fresh i db job db₁ i₁ hwell hclaim).1
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain rfl : job = some j := by cases job <;> simp_all
      rw [claim_some_id q cfg hwell hclaim]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (claimEach_mem_ids honEnd now_ms m fresh ids hwell₁ hrest j hj)

/-- **Held rows are never claimed**: every job returned by `claimDueSkip` has `held j.id = false`. -/
theorem claimDueSkip_skips_held [q.payload.Lawful] {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.Keeps (onEnd e)) (held : Int64 → Bool) (limit : Nat)
    {m : Moment} {fresh : Nat → Int64} {i : Nat} {db db' : S}
    {jobs : List (Job W)} {i' : Nat} (hwell : q.IdWell db)
    (hrun : (claimDueSkip q cfg onEnd held limit).run m fresh i db = .ok (jobs, db', i')) :
    ∀ j ∈ jobs, held j.id = false := by
  obtain ⟨ids, i₁, -, hunheld, hrun⟩ := claimDueSkip_run q cfg onEnd held limit hrun
  intro j hj
  exact hunheld j.id (claimEach_mem_ids q cfg honEnd _ m fresh ids hwell hrun j hj)

end SkipLocked

end Lanes.Db.Lease
