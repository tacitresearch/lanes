/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.LeaseTxnSound

/-! A proof about lease workers beside an application's tasks (`Proof`), as the tasks of `Check.Service.model` keep it. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs
open Lanes.Check hiding Verdict

section Beside

variable {F W S E A R M D OE : Type} [DbState S]

abbrev Seat (F W S E A R : Type) [DbState S] :=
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

variable (q : Queue S W) (front : F → Workflow S E (Call W) A R)
  (workers : Nat) (cfg : Config A) (onEnd : Ending W → TxnM S E Unit) (db : S)
  (outside : Model.Rpc.Server (Held W M D) (Outside.Idempotent.Keyed Run W) A OE)
  (answers : Held W M D → Nat → List A) (todo : List F) (events : Held W M D → List (OE × List F))
  (faults : Service.Faults) (idleRounds : Bool) (tasks_max : Nat)
  (onAnswer : Job W → A → Verdict → TxnM S E Unit)

local notation "theApp" =>
  beside q front workers cfg onEnd db outside answers todo events faults idleRounds tasks_max onAnswer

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
  Txn : ∀ {β : Type}, TxnM S E β → Prop
  fits : S → Bool := fun _ => true
  symm : ∀ {a b}, Pair a b → Pair b a
  init : World db outside.init 0
  fronts : ∀ f, Service.NoCalls Txn (front f)
  claims : ∀ limit,
    Txn (claimDue q cfg.jobs onEnd limit)
  commit : ∀ {db d n β} {t : TxnM S E β} {moment firstId a db' used}, Txn t → World db d n →
    t.run moment (Service.ids firstId) 0 db = .ok (a, db', used) → fits db' = true →
    World db' d n ∧ (∀ j, Claimed db d j → Claimed db' d j) ∧ ∀ j v, May db d j v → May db' d j v
  finish : ∀ {db d n job verdict answer moment firstId counted db' used}, May db d job verdict →
    World db d n →
    (finish q cfg.jobs onEnd job verdict answer onAnswer).run moment (Service.ids firstId) 0 db =
      .ok (counted, db', used) → fits db' = true →
    World db' d n ∧ (∀ j, Claimed db d j → Claimed db' d j) ∧ ∀ j v, May db d j v → May db' d j v
  claim : ∀ {db d n limit moment firstId jobs db' used}, World db d n →
    (claimDue q cfg.jobs onEnd limit).run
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
  dbCrash : ∀ {db d n}, World db d n → World (DbState.clearUnlogged db) d n

variable {q front workers cfg onEnd db outside answers todo events faults idleRounds tasks_max onAnswer}

namespace Proof

variable (P : Proof q front cfg onEnd db outside onAnswer)

/-- A transaction that may commit, now or late: one `Txn` admits, or the finish of a verdict
that may be recorded. -/
inductive Late (db : S) (d : Held W M D) : ∀ {β : Type}, TxnM S E β → Prop
  | txn {β : Type} {t : TxnM S E β} : P.Txn t → Late db d t
  | finish {job : Job W} {verdict : Verdict} {answer : Option A} : P.May db d job verdict →
    Late db d (Lease.finish q cfg.jobs onEnd job verdict answer onAnswer)

variable {P} in
theorem Late.mono {db db' : S} {d d' : Held W M D} {β : Type} {t : TxnM S E β}
    (hmay : ∀ j v, P.May db d j v → P.May db' d' j v) (h : P.Late db d t) : P.Late db' d' t := by
  cases h with
  | txn h => exact .txn h
  | finish h => exact .finish (hmay _ _ h)

/-- Of a task in flight: the jobs it holds are claimed, and its workflow is at a step of its
start's; an attempt that waits on a call sent it, and one that records a verdict may. -/
def Task (db : S) (d : Held W M D) (seat : Seat F W S E A R) : Prop :=
  (∀ j ∈ held seat, P.Claimed db d j) ∧
  match seat.start with
  | .inl _ => ∃ p, Service.NoCalls (Q := Call W) (A := A) (R := R) P.Txn p ∧ seat.left = p.map .inl
  | .inr (_, .round limit) =>
    seat.left = (workflow q cfg onEnd (.round limit) onAnswer).map .inr
    ∨ ∃ jobs, seat.left = .done (.inr (.claimed jobs)) ∧ jobs.Pairwise P.Pair
  | .inr (_, .attempt job) =>
    (seat.left = (attempt q cfg onEnd job onAnswer).map .inr ∧ ∀ id, seat.call = some id → P.Sent d id job)
    ∨ (∃ verdict answer tries, seat.left = (record q cfg onEnd job verdict tries answer onAnswer).map .inr ∧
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
  · rcases hshape with ⟨hleft, hcall⟩ | ⟨verdict, answer, tries, hleft, hverdict⟩ | hdone
    · exact .inl ⟨hleft, fun id hid => hsent id job (hcall id hid)⟩
    · exact .inr (.inl ⟨verdict, answer, tries, hleft, hmay job verdict hverdict⟩)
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
      rcases hshape with ⟨hshape, -⟩ | ⟨verdict, answer, tries, hshape, -⟩ | ⟨res, hshape, hfollow⟩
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
    {t : TxnM S E β} {k : Outcome E β → Workflow S E (Call W) A (R ⊕ Result W)}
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
    rcases hshape with ⟨hshape, -⟩ | ⟨verdict, answer, tries, hshape, hmay⟩ | ⟨res, hshape, -⟩
    · cases hshape
    · cases tries with
      | zero => cases hshape
      | succ tries =>
        cases hshape
        have hnext : ∀ (db₁ : S) (o : Outcome E Bool), P.Claimed db₁ d job →
            P.May db₁ d job verdict → ∀ c',
            P.Task db₁ d (⟨.inr (worker, .attempt job), c',
              (match again o with
                | some result => (.done result : Workflow S E (Call W) A (Result W))
                | none => record q cfg onEnd job verdict tries answer onAnswer).map .inr⟩ :
              Seat F W S E A R) := by
          intro db₁ o hjob₁ hmay₁ c'
          refine ⟨fun j hj => ?_, ?_⟩
          · obtain rfl := List.mem_singleton.mp hj; exact hjob₁
          · cases hag : again (W := W) o with
            | some result =>
              refine .inr (.inr ⟨_, rfl, ?_⟩)
              cases o with
              | ok counted => cases hag; rfl
              | aborted _ => cases hag; rfl
              | failed why => cases why <;> cases hag <;> rfl
              | unknown _ => cases hag
            | none => exact .inr (.inl ⟨verdict, answer, tries, rfl, hmay₁⟩)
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
    exact ⟨htask, fun z _ j hj => by
      change j ∈ held { start := _, call := none, left := (theApp).task _ } at hj
      rw [hheld] at hj; cases hj⟩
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
    · rcases hshape with ⟨hshape, -⟩ | ⟨verdict, answer, tries, hshape, -⟩ | ⟨res, hshape, -⟩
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
    · rcases hshape with ⟨hshape, -⟩ | ⟨verdict, answer, tries, hshape, -⟩ | ⟨res, hshape, -⟩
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
      rcases hshape with ⟨hshape, -⟩ | ⟨verdict, answer, tries, hshape, -⟩ | ⟨res, hshape, -⟩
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
      rcases hshape with ⟨hshape, hsent⟩ | ⟨verdict, answer, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
        obtain ⟨hworld', hmay, hlater⟩ := P.answer hworld hjob (hsent id rfl) hanswer
        refine ⟨hworld', ⟨fun j hj => ?_, .inr (.inl ⟨_, _, _, rfl, hmay⟩)⟩,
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
      rcases hshape with ⟨hshape, -⟩ | ⟨verdict, answer, tries, hshape, -⟩ | ⟨res, hshape, -⟩
      · cases hshape
        exact ⟨⟨hheld, .inr (.inl ⟨_, _, _, rfl, P.unanswered hworld hjob⟩)⟩, fun z hz => hz⟩
      · cases tries <;> cases hshape
      · cases hshape
  event := by
    intro db d n e xs d' _ hworld hmem hevent
    obtain ⟨⟨e', fs⟩, -, heq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hworld', hlater⟩ := P.event hworld hevent
    refine ⟨hworld', fun z hz => hz.mono hlater.1 hlater.2.1 hlater.2.2, fun x hx => ?_, ?_,
      fun _ ht => ht.mono hlater.2.2⟩
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨(fun _ hj => nomatch hj), front f, P.fronts f, rfl⟩, fun z _ _ hj => nomatch hj⟩
    · rw [List.pairwise_map]
      exact List.pairwise_of_forall fun _ _ _ hj => nomatch hj
  dbCrash := P.dbCrash

end Proof

end Beside

end Lanes.Db.Lease
