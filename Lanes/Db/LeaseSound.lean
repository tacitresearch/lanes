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

theorem finish_keeps
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (job : Job W) (verdict : Verdict) :
    ∀ tries, Service.Keeps I (finish (A := A) q ref cfg onFinish job verdict tries)
  | 0 => trivial
  | tries + 1 => by
    refine ⟨hfinish _ _ _, fun o => ?_⟩
    cases o
    · trivial
    · trivial
    · exact finish_keeps hfinish job verdict tries
    · exact finish_keeps hfinish job verdict tries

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
    · exact finish_keeps q ref cfg onFinish hfinish job _ _
    · exact finish_keeps q ref cfg onFinish hfinish job _ _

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
`Claimed` of each job a task holds, `Pair` of each two held, `Txn` of each transaction that may
commit. The fields after them are what the claim, the finish, the application's transactions and
the outside must keep. -/
structure Proof where
  World : S → Held W M D → Nat → Prop
  Claimed : S → Held W M D → Job W → Prop
  Pair : Job W → Job W → Prop := fun _ _ => True
  Txn : ∀ {β : Type}, TxnME S E β → Prop
  fits : S → Bool := fun _ => true
  symm : ∀ {a b}, Pair a b → Pair b a
  init : World db outside.init 0
  fronts : ∀ f, Service.Front Txn (front f)
  claims : ∀ limit,
    Txn (claimDueM (E := E) q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid)
  finishes : ∀ id lease verdict, Txn (finishM q ref cfg.jobs onFinish id lease verdict)
  commit : ∀ {db d n β} {t : TxnME S E β} {moment firstId a db' used}, Txn t → World db d n →
    t.run moment (Service.ids firstId) 0 db = .ok (a, db', used) → fits db' = true →
    World db' d n ∧ ∀ j, Claimed db d j → Claimed db' d j
  claim : ∀ {db d n limit moment firstId jobs db' used}, World db d n →
    (claimDueM (E := E) q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).run
      moment (Service.ids firstId) 0 db = .ok (jobs, db', used) → fits db' = true →
    (∀ j ∈ jobs, Claimed db' d j ∧ ∀ j₀, Claimed db d j₀ → Pair j j₀) ∧ jobs.Pairwise Pair
  send : ∀ {db d n job deadline_ms}, World db d n → Claimed db d job →
    World db ((keyed outside).receive d ⟨n, deadline_ms, ⟨job.run, job.work⟩⟩) (n + 1) ∧
    ∀ j, Claimed db d j →
      Claimed db ((keyed outside).receive d ⟨n, deadline_ms, ⟨job.run, job.work⟩⟩) j
  answer : ∀ {db d n id a d'}, World db d n → outside.answer d id a = some d' →
    World db d' n ∧ ∀ j, Claimed db d j → Claimed db d' j
  event : ∀ {db d n e d'}, World db d n → outside.event d e = some d' →
    World db d' n ∧ ∀ j, Claimed db d j → Claimed db d' j

variable {q ref front workers cfg onFinish db outside answers todo events faults idleRounds tasks_max
  hdueGet hdueSet hdueValid hstGet hstSet hstValid}

namespace Proof

variable (P : Proof q ref front cfg onFinish db outside hdueGet hdueSet hdueValid hstGet hstSet hstValid)

/-- Of a task in flight: the jobs it holds are claimed, and its program is at a step of its
start's. -/
def Task (db : S) (d : Held W M D) (seat : Seat F W S E A R) : Prop :=
  (∀ j ∈ held seat, P.Claimed db d j) ∧
  match seat.start with
  | .inl _ => ∃ p, Service.Front (Q := Call W) (A := A) (R := R) P.Txn p ∧ seat.left = p.map .inl
  | .inr (_, .round limit) =>
    seat.left = (program q ref cfg onFinish (.round limit)
      hdueGet hdueSet hdueValid hstGet hstSet hstValid).map .inr
    ∨ ∃ jobs, seat.left = .done (.inr (.claimed jobs)) ∧ jobs.Pairwise P.Pair
  | .inr (_, .attempt job) =>
    seat.left = (attempt q ref cfg onFinish job).map .inr
    ∨ (∃ verdict tries, seat.left = (finish q ref cfg onFinish job verdict tries).map .inr)
    ∨ ∃ result, seat.left = .done (.inr result) ∧ follow result = []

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

/-- The proof as one by tasks (`Service.Tasks`). -/
def tasks : Service.Tasks (theApp) where
  World := P.World
  Task db d _ seat := P.Task db d seat
  Apart := P.Apart
  Txn := P.Txn
  fits := P.fits
  symm h j hj j' hj' := P.symm (h j' hj' j hj)
  init := P.init
  begin _ hx := by
    obtain ⟨htask, hheld⟩ := P.task_begin hx
    exact ⟨htask, fun z _ j hj => by rw [hheld] at hj; cases hj⟩
  done := by
    intro db d n x c result _ ⟨hheld, hshape⟩
    rcases x with f | ⟨worker, limit | job⟩
    · exact ⟨(fun _ hy => nomatch hy), .nil⟩
    · rcases hshape with hshape | ⟨jobs, hshape, hpair⟩
      · cases hshape
      · cases hshape
        refine ⟨fun y hy => ?_, ?_⟩
        · obtain ⟨start, hstart, rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hstart
          refine ⟨⟨fun j' hj' => ?_, .inl rfl⟩, fun z _ hz j' hj' => ?_⟩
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
        rcases hshape with hshape | ⟨verdict, tries, hshape⟩ | ⟨res, hshape, hfollow⟩
        · cases hshape
        · cases tries with
          | zero => cases hshape; rfl
          | succ tries => cases hshape
        · cases hshape
          show (Lease.follow res).map _ = []
          rw [hfollow]; rfl
      rw [hnone]
      exact ⟨(fun _ hy => nomatch hy), .nil⟩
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
    · rcases hshape with hshape | ⟨verdict, tries, hshape⟩ | ⟨res, hshape, -⟩
      · cases hshape
      · cases tries <;> cases hshape
      · cases hshape
  txn := by
    intro db d n x c β t k hworld ⟨hheld, hshape⟩
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | txn t' k' =>
        cases hshape
        exact ⟨hfront.1,
          fun o _ => ⟨⟨(fun _ hj => nomatch hj), k' o, hfront.2 o, rfl⟩, fun z _ _ hj => nomatch hj⟩,
          fun _ _ a _ _ _ _ =>
            ⟨⟨(fun _ hj => nomatch hj), k' (.ok a), hfront.2 _, rfl⟩, fun z _ _ _ hj => nomatch hj⟩⟩
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩
      · cases hshape
        refine ⟨P.claims limit, fun o ho => ?_, fun moment firstId jobs db' used hrun hfits => ?_⟩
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
      rcases hshape with hshape | ⟨verdict, tries, hshape⟩ | ⟨res, hshape, -⟩
      · cases hshape
      · cases tries with
        | zero => cases hshape
        | succ tries =>
          cases hshape
          have hnext : ∀ (db₁ : S) (o : Outcome E Bool), P.Claimed db₁ d job → ∀ c',
              P.Task db₁ d (⟨.inr (worker, .attempt job), c',
                (match o with
                  | .ok counted => (.done (.finished counted) : Program S E (Call W) A (Result W))
                  | .aborted _ => .done .abandoned
                  | .failed _ | .unknown _ => finish q ref cfg onFinish job verdict tries).map .inr⟩ :
                Seat F W S E A R) := by
            intro db₁ o hjob₁ c'
            refine ⟨fun j hj => ?_, ?_⟩
            · obtain rfl := List.mem_singleton.mp hj; exact hjob₁
            · cases o with
              | ok counted => exact .inr (.inr ⟨_, rfl, rfl⟩)
              | aborted _ => exact .inr (.inr ⟨_, rfl, rfl⟩)
              | failed _ | unknown _ => exact .inr (.inl ⟨verdict, tries, rfl⟩)
          refine ⟨P.finishes _ _ _, fun o _ => ⟨hnext db o hjob c, fun z hz => hz⟩,
            fun moment firstId a db' used hrun hfits => ⟨?_, fun z _ hz => hz⟩⟩
          exact hnext db' (.ok a) ((P.commit (P.finishes _ _ _) hworld hrun hfits).2 job hjob) c
      · cases hshape
  commit := by
    intro db d n β t moment firstId a db' used htxn hworld hrun hfits
    obtain ⟨hworld', hstable⟩ := P.commit htxn hworld hrun hfits
    exact ⟨hworld', fun z hz => ⟨fun j hj => hstable j (hz.1 j hj), hz.2⟩⟩
  send := by
    intro db d n x request deadline_ms k hworld ⟨hheld, hshape⟩
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | call _ _ _ => exact (hfront : False).elim
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · have hjob : P.Claimed db d job := hheld job (List.mem_singleton.mpr rfl)
      rcases hshape with hshape | ⟨verdict, tries, hshape⟩ | ⟨res, hshape, -⟩
      · cases hshape
        obtain ⟨hworld', hstable⟩ := P.send (deadline_ms := cfg.attempt_ms) hworld hjob
        refine ⟨hworld', ⟨fun j hj => ?_, .inl rfl⟩,
          fun z hz => ⟨fun j hj => hstable j (hz.1 j hj), hz.2⟩, fun z hz => hz⟩
        obtain rfl := List.mem_singleton.mp hj
        exact hstable _ hjob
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
      rcases hshape with hshape | ⟨verdict, tries, hshape⟩ | ⟨res, hshape, -⟩
      · cases hshape
        obtain ⟨hworld', hstable⟩ := P.answer hworld hanswer
        refine ⟨hworld', ⟨fun j hj => ?_, .inr (.inl ⟨_, _, rfl⟩)⟩,
          fun z hz => ⟨fun j hj => hstable j (hz.1 j hj), hz.2⟩, fun z hz => hz⟩
        obtain rfl := List.mem_singleton.mp hj
        exact hstable _ hjob
      · cases tries <;> cases hshape
      · cases hshape
  unanswered := by
    intro db d n x id request deadline_ms k _ ⟨hheld, hshape⟩
    rcases x with f | ⟨worker, limit | job⟩
    · obtain ⟨p, hfront, hshape⟩ := hshape
      cases p with
      | call _ _ _ => exact (hfront : False).elim
      | _ => cases hshape
    · rcases hshape with hshape | ⟨jobs, hshape, -⟩ <;> cases hshape
    · rcases hshape with hshape | ⟨verdict, tries, hshape⟩ | ⟨res, hshape, -⟩
      · cases hshape
        exact ⟨⟨hheld, .inr (.inl ⟨_, _, rfl⟩)⟩, fun z hz => hz⟩
      · cases tries <;> cases hshape
      · cases hshape
  event := by
    intro db d n e xs d' hworld hmem hevent
    obtain ⟨⟨e', fs⟩, -, heq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hworld', hstable⟩ := P.event hworld hevent
    refine ⟨hworld', fun z hz => ⟨fun j hj => hstable j (hz.1 j hj), hz.2⟩, fun x hx => ?_, ?_⟩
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
  finishes id lease verdict := .of_keeps (hfinish id lease verdict)
    (finishM_keeps q ref hkey cfg.jobs onFinish honFinish id lease verdict)
  commit htxn hworld hrun _ :=
    have hkeep := htxn _ _ _ _ _ _ _ hworld.1 hworld.2.1 hrun
    ⟨⟨hkeep.1, hkeep.2.1, hworld.2.2.1, fun r hr =>
      let ⟨run, hk, hh⟩ := hworld.2.2.2 r hr
      ⟨run, hk, hkeep.2.2 _ _ hh⟩⟩, fun _ hj => hkeep.2.2 _ _ hj⟩
  claim hworld hrun _ :=
    ⟨fun j hj =>
      ⟨claimDueM_has q ref hkey cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid _
        hworld.2.1 hrun j hj, fun _ _ => trivial⟩, List.pairwise_of_forall fun _ _ => trivial⟩
  send hworld hjob :=
    ⟨⟨hworld.1, hworld.2.1, hslotted.receive hworld.2.2 ⟨_, rfl, hjob⟩⟩, fun _ h => h⟩
  answer hworld hanswer :=
    ⟨⟨hworld.1, hworld.2.1, hslotted.answer hworld.2.2 hanswer⟩, fun _ h => h⟩
  event hworld hevent := ⟨⟨hworld.1, hworld.2.1, hslotted.event hworld.2.2 hevent⟩, fun _ h => h⟩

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

end Views

end Beside

end Lanes.Db.Lease
