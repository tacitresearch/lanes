/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.LeaseRecordsSound
public import Lanes.Db.LeaseTasksSound

/-! The lease worker's invariants, of every state of workers beside an application: one lease an attempt, and a job done was answered. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs
open Lanes.Check hiding Verdict

/-- A round a worker starts has room for a job, and for no more than `batch_max`. -/
theorem next_room {W : Type} {cfg : Jobs.Config} {inFlight : List (Start W)} {start : Start W}
    (h : next cfg inFlight = some start) : ∃ n, start = .round n ∧ 0 < n ∧ n ≤ cfg.batch_max := by
  simp only [next] at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨_, rfl, by omega, by omega⟩
  · cases h

section Beside

variable {F W S E A R M D OE : Type} [DbState S]

variable (q : Queue S W) (front : F → Workflow S E (Call W) A R)
  (workers : Nat) (cfg : Config A) (onEnd : Ending W → TxnM S E Unit) (db : S)
  (outside : Model.Rpc.Server (Held W M D) (Outside.Idempotent.Keyed Run W) A OE)
  (answers : Held W M D → Nat → List A) (todo : List F) (events : Held W M D → List (OE × List F))
  (faults : Service.Faults) (idleRounds : Bool) (tasks_max : Nat)
  (onAnswer : Job W → A → Verdict → TxnM S E Unit)

local notation "theApp" =>
  beside q front workers cfg onEnd db outside answers todo events faults idleRounds tasks_max onAnswer

variable {q front workers cfg onEnd db outside answers todo events faults idleRounds tasks_max onAnswer}

/-- The request is under a key, for a job of the table with that work, under one of its runs
so far. -/
def ClaimedFor (q : Queue S W) (db : S) (r : Option Run × W) : Prop :=
  ∃ run, r.1 = some run ∧ q.Has db run r.2

/-- A transaction keeps `I` and every job of the table, from a database in `I`. -/
def Safe (I : S → Prop) (q : Queue S W) {β : Type}
    (t : TxnM S E β) : Prop :=
  ∀ m ids i db a db' i', I db → q.IdWell db → t.run m ids i db = .ok (a, db', i') →
    I db' ∧ q.IdWell db' ∧ ∀ run w, q.Has db run w → q.Has db' run w

theorem Safe.of_keeps {I : S → Prop} {β : Type} {t : TxnM S E β} (hI : t.Preserves I)
    (hkeeps : q.Keeps t) : Safe I q t := fun m ids i db a db' i' hdb hwell hrun =>
  ⟨hI.run_ok hdb hrun, hkeeps m ids i db a db' i' hwell hrun⟩

/-- A `Safe` transaction that commits keeps `I`, the ids, and each call's job in the table. -/
theorem safe_commit {I : S → Prop} {β : Type} {t : TxnM S E β} {db db' : S} {d : Held W M D}
    {moment : Moment} {ids : Nat → Int64} {a : β} {used : Nat} (htxn : Safe I q t)
    (hworld : I db ∧ q.IdWell db ∧ Outside.Idempotent.Holds (ClaimedFor q db) d)
    (hrun : t.run moment ids 0 db = .ok (a, db', used)) :
    (I db' ∧ q.IdWell db' ∧ Outside.Idempotent.Holds (ClaimedFor q db') d) ∧
      (∀ j : Job W, q.Has db j.run j.work → q.Has db' j.run j.work) ∧
      ∀ (_ : Job W) (_ : Verdict), True → True :=
  have hkeep := htxn _ _ _ _ _ _ _ hworld.1 hworld.2.1 hrun
  ⟨⟨hkeep.1, hkeep.2.1, hworld.2.2.1, (fun r hr =>
    let ⟨run, hk, hh⟩ := hworld.2.2.2.1 r hr
    ⟨run, hk, hkeep.2.2 _ _ hh⟩), hworld.2.2.2.2⟩, fun _ hj => hkeep.2.2 _ _ hj, fun _ _ h => h⟩

theorem idWell_of_getMap {db db' : S} (hmap : q.ref.getMap db' = q.ref.getMap db)
    (h : q.IdWell db) : q.IdWell db' :=
  fun id raw hget => h id raw (by rw [hmap] at hget; exact hget)

theorem has_of_getMap {db db' : S} {run : Run} {w : W}
    (hmap : q.ref.getMap db' = q.ref.getMap db) (h : q.Has db run w) : q.Has db' run w :=
  let ⟨raw, j, hget, hrest⟩ := h
  ⟨raw, j, by rw [hmap]; exact hget, hrest⟩

theorem keyNoClash_of_getMap {db db' : S} (hmap : q.ref.getMap db' = q.ref.getMap db)
    (h : q.KeyNoClash db) : q.KeyNoClash db' :=
  fun id raw r' hget hid hkr => by
    rw [hmap] at hget ⊢
    exact h id raw r' hget hid hkr

theorem leaseBound_of_getMap {B : Nat} {db db' : S}
    (hmap : q.ref.getMap db' = q.ref.getMap db) (h : q.LeaseBound B db) : q.LeaseBound B db' :=
  fun id raw hget => h id raw (by rw [hmap] at hget; exact hget)

theorem done_of_getMap {db db' : S} {j : Job W}
    (hmap : q.ref.getMap db' = q.ref.getMap db) (h : q.Done db' j) : q.Done db j :=
  let ⟨id, raw, hget, hrest⟩ := h
  ⟨id, raw, by rw [← hmap]; exact hget, hrest⟩

/-- The proof that every call the outside received is for a claimed job. The application's
transactions keep `I` and every job of the table (`Safe`), the claim and the finish keep `I`,
and the finish's hooks keep every job. -/
def claimed [q.payload.Lawful] (I : S → Prop) (hI : I db)
    (hwell : q.IdWell db) (hslotted : Outside.Idempotent.Slotted outside)
    (hfront : ∀ f, Service.NoCalls (fun {_} t => Safe I q t) (front f))
    (hclaim : ∀ limit, (claimDue q cfg.jobs onEnd limit).Preserves I)
    (hfinish : ∀ job verdict answer, (finish q cfg.jobs onEnd job verdict answer onAnswer).Preserves I)
    (honEnd : ∀ e, q.Keeps (onEnd e))
    (honAnswer : ∀ j a v, q.Keeps (onAnswer j a v) := by intro _ _ _; exact Queue.Keeps.pure _ ())
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    Proof q front cfg onEnd db outside onAnswer where
  World db d _ := I db ∧ q.IdWell db ∧ Outside.Idempotent.Holds (ClaimedFor q db) d
  Claimed db _ j := q.Has db j.run j.work
  Txn t := Safe I q t
  symm _ := trivial
  init := ⟨hI, hwell, by simp [Outside.Idempotent.Holds, Outside.Idempotent.requests, hslotted.init]⟩
  fronts := hfront
  claims limit := .of_keeps (hclaim limit)
    (claimDue_keeps q cfg.jobs honEnd limit)
  commit htxn hworld hrun _ := safe_commit htxn hworld hrun
  finish _ hworld hrun _ :=
    safe_commit (.of_keeps (hfinish _ _ _) (finish_keeps q cfg.jobs honEnd _ _ _ onAnswer honAnswer))
      hworld hrun
  claim hworld hrun _ :=
    ⟨fun j hj =>
      ⟨claimDue_has q cfg.jobs honEnd _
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
  dbCrash hworld :=
    ⟨hcrash _ hworld.1, idWell_of_getMap (hlogged _) hworld.2.1, hworld.2.2.1, (fun r hr =>
      let ⟨run, hk, hh⟩ := hworld.2.2.2.1 r hr
      ⟨run, hk, has_of_getMap (hlogged _) hh⟩), hworld.2.2.2.2⟩

/-- **Every call the outside received is for a claimed job, and no two share a key.** In every
state of workers beside an application whose transactions keep `I` and the jobs of the table:
`I` holds, each effect the outside may have had is under a key, for a job of the table with that
work under one of its runs so far, and no two effects are under one key. -/
theorem calls_claimed [q.payload.Lawful] [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)] (I : S → Prop) (hI : I db)
    (hwell : q.IdWell db) (hslotted : Outside.Idempotent.Slotted outside)
    (hfront : ∀ f, Service.NoCalls (fun {_} t => Safe I q t) (front f))
    (hclaim : ∀ limit, (claimDue q cfg.jobs onEnd limit).Preserves I)
    (hfinish : ∀ job verdict answer, (finish q cfg.jobs onEnd job verdict answer onAnswer).Preserves I)
    (honEnd : ∀ e, q.Keeps (onEnd e))
    (honAnswer : ∀ j a v, q.Keeps (onAnswer j a v) := by intro _ _ _; exact Queue.Keeps.pure _ ())
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    (Service.model (theApp)).toSpec.Invariant fun s =>
      I s.db ∧ q.IdWell s.db ∧ Outside.Idempotent.Holds (ClaimedFor q s.db) s.outside :=
  fun s hs =>
    ((claimed I hI hwell hslotted hfront hclaim hfinish honEnd honAnswer hcrash hlogged).tasks.invariant_all
      (fun _ => rfl) s hs).world

/-- A transaction that commits from a table within `lease_max` to one that fits leaves it
within `lease_max`, with every job held still not ahead of its row. -/
theorem leaseSafe_commit {β : Type} {t : TxnM S E β} {db db' : S} {moment : Moment}
    {ids : Nat → Int64} {a : β} {used : Nat} (htxn : LeaseSafe q t)
    (hworld : q.IdWell db ∧ q.KeyNoClash db ∧ q.LeaseBound lease_max db)
    (hrun : t.run moment ids 0 db = .ok (a, db', used)) (hfits : fits q db' = true) :
    (q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseBound lease_max db') ∧
      (∀ j : Job W, Leased q db j → Leased q db' j) ∧
      ∀ (_ : Job W) (_ : Verdict), True → True :=
  have h := htxn _ _ _ _ _ _ _ hworld.1 hworld.2.1 hworld.2.2 hrun
  ⟨⟨h.1, h.2.1, leaseBound_of_fits h.2.2.1 hfits⟩, fun _ hj => hj.mono h.2.2.2, fun _ _ hm => hm⟩

/-- A job claimed past its row's earlier lease is apart from every job that was not ahead of
its row. -/
theorem apart_of_past {db : S} {j j₀ : Job W}
    (hpast : ∀ raw, (q.ref.getMap db).get j.id = some raw → raw.lease.toInt < j.lease.toInt)
    (hheld : Leased q db j₀) : LeaseApart j j₀ := fun hid hlease => by
  obtain ⟨raw, hget, hle⟩ := hheld
  have := hpast raw (hid ▸ hget)
  rw [hlease] at this
  omega

/-- The proof that no two jobs held are one job under one lease. The application's transactions
and the hooks keep the ids, the keys apart and every lease from going back (`q.LeaseKeeps`), and
`onEnd` keeps the leases within their bound (`q.BoundKeeps`); the runs are those whose leases
stay within `lease_max` (`fits`). -/
def leased (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db)
    (hlb : q.LeaseBound lease_max db)
    (hfront : ∀ f, Service.NoCalls (fun {_} t => q.LeaseKeeps t) (front f))
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e)) (hbound : ∀ e, q.BoundKeeps (onEnd e))
    (honAnswer : ∀ j a v, q.LeaseKeeps (onAnswer j a v) :=
      by intro _ _ _; exact Queue.LeaseKeeps.pure _ ())
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    Proof q front cfg onEnd db outside onAnswer where
  World db _ _ := q.IdWell db ∧ q.KeyNoClash db ∧ q.LeaseBound lease_max db
  Claimed db _ j := Leased q db j
  Pair := LeaseApart
  Txn t := LeaseSafe q t
  fits := fits q
  symm h hid hlease := h hid.symm hlease.symm
  init := ⟨hwell, hnc, hlb⟩
  fronts f := (hfront f).imp fun _ ht => .of_keeps ht
  claims limit := fun _ _ _ _ _ _ _ hwell hnc hlb hrun =>
    have h := claimDue_leases q hclash_same cfg.jobs honEnd hbound limit hwell hnc hlb hrun
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  commit htxn hworld hrun hfits := leaseSafe_commit htxn hworld hrun hfits
  finish _ hworld hrun hfits :=
    leaseSafe_commit (finish_leaseSafe q hclash_same cfg.jobs honEnd _ _ _ onAnswer honAnswer)
      hworld hrun hfits
  claim hworld hrun _ :=
    have h := claimDue_leases q hclash_same cfg.jobs honEnd hbound _ hworld.1 hworld.2.1 hworld.2.2 hrun
    ⟨fun j hj => ⟨(h.2.2.2.2.1 j hj).1, fun _ hheld => apart_of_past (h.2.2.2.2.1 j hj).2 hheld⟩,
      h.2.2.2.2.2⟩
  send hworld _ := ⟨hworld, trivial, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  answer hworld _ _ _ := ⟨hworld, trivial, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  unanswered _ _ := trivial
  event hworld _ := ⟨hworld, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  dbCrash hworld :=
    ⟨idWell_of_getMap (hlogged _) hworld.1, keyNoClash_of_getMap (hlogged _) hworld.2.1,
      leaseBound_of_getMap (hlogged _) hworld.2.2⟩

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
theorem answered_commit [q.payload.Lawful] {β : Type} {t : TxnM S E β} {db db' : S} {d : Held W M D}
    {n : Nat} {moment : Moment} {ids : Nat → Int64} {a : β} {used : Nat}
    (hkeeps : q.Keeps t)
    (hdone : ∀ j, q.Done db' j → Answered d j.run)
    (hworld : q.IdWell db ∧ Below d n ∧ ∀ j, q.Done db j → Answered d j.run)
    (hrun : t.run moment ids 0 db = .ok (a, db', used)) :
    (q.IdWell db' ∧ Below d n ∧ ∀ j, q.Done db' j → Answered d j.run) ∧
      (∀ j : Job W, q.Has db j.run j.work → q.Has db' j.run j.work) ∧
      ∀ (j : Job W) (v : Verdict),
        q.Has db j.run j.work ∧ (v = .ok → Answered d j.run) →
        q.Has db' j.run j.work ∧ (v = .ok → Answered d j.run) :=
  have hk := hkeeps _ _ _ _ _ _ _ hworld.1 hrun
  ⟨⟨hk.1, hworld.2.1, hdone⟩, fun _ h => hk.2 _ _ h, fun _ _ h => ⟨hk.2 _ _ h.1, h.2⟩⟩

/-- The proof that a job recorded done had the call of its run answered. The application's
transactions and the finish's hooks keep every job of the table and record none done, and the
outside records the answers the worker reads as `ok` (`Records`). -/
def answered [q.payload.Lawful] (hwell : q.IdWell db) (hnone : ∀ j, ¬ q.Done db j)
    (hrecords : Records outside fun a => decide (cfg.classify a = .ok))
    (hfront : ∀ f, Service.NoCalls (fun {_} t => q.Keeps t ∧ q.KeepsDone t) (front f))
    (honEnd : ∀ e, q.Keeps (onEnd e))
    (hhook : ∀ e, q.KeepsDone (onEnd e))
    (honAnswer : ∀ j a v, q.Keeps (onAnswer j a v) := by intro _ _ _; exact Queue.Keeps.pure _ ())
    (honAnswerDone : ∀ j a v, q.KeepsDone (onAnswer j a v) :=
      by intro _ _ _; exact Queue.KeepsDone.pure _ ())
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    Proof q front cfg onEnd db outside onAnswer where
  World db d n := q.IdWell db ∧ Below d n ∧ ∀ j, q.Done db j → Answered d j.run
  Claimed db _ j := q.Has db j.run j.work
  Sent d id j := Routed d id j.run
  May db d j v := q.Has db j.run j.work ∧ (v = .ok → Answered d j.run)
  Txn t := q.Keeps t ∧ q.KeepsDone t
  symm _ := trivial
  init := ⟨hwell, by simp [Below, hrecords.init], fun j hj => absurd hj (hnone j)⟩
  fronts := hfront
  claims limit :=
    ⟨claimDue_keeps q cfg.jobs honEnd limit,
      claimDue_keepsDone q cfg.jobs hhook limit⟩
  commit htxn hworld hrun _ :=
    answered_commit htxn.1 (fun j hj =>
      let ⟨j₀, hj₀, hsame⟩ := htxn.2 _ _ _ _ _ _ _ hrun j hj
      hsame ▸ hworld.2.2 j₀ hj₀) hworld hrun
  finish hmay hworld hrun _ :=
    answered_commit (finish_keeps q cfg.jobs honEnd _ _ _ onAnswer honAnswer) (fun j hj =>
      match finish_done q cfg.jobs hhook _ _ _ onAnswer honAnswerDone hmay.1 hrun hj with
      | .inl ⟨j₀, hj₀, hsame⟩ => hsame ▸ hworld.2.2 j₀ hj₀
      | .inr ⟨hv, hsame⟩ => hsame ▸ hmay.2 hv) hworld hrun
  claim hworld hrun _ :=
    ⟨fun j hj =>
      ⟨claimDue_has q cfg.jobs honEnd _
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
  dbCrash hworld :=
    ⟨idWell_of_getMap (hlogged _) hworld.1, hworld.2.1,
      fun j hj => hworld.2.2 j (done_of_getMap (hlogged _) hj)⟩

section Views

variable [DecidableEq W]

/-- **`ClaimedOnly` and `OncePerRun` hold of the workers.** In every state of workers beside an
application whose transactions keep `I` and the jobs of the table, every call the outside
received is for a job of the table under one of its runs so far, and the outside had at most
one effect for each run. -/
theorem claimedOnly_oncePerRun [q.payload.Lawful] [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)] (I : S → Prop) (hI : I db)
    (hwell : q.IdWell db) (hslotted : Outside.Idempotent.Slotted outside)
    (hfront : ∀ f, Service.NoCalls (fun {_} t => Safe I q t) (front f))
    (hclaim : ∀ limit, (claimDue q cfg.jobs onEnd limit).Preserves I)
    (hfinish : ∀ job verdict answer, (finish q cfg.jobs onEnd job verdict answer onAnswer).Preserves I)
    (honEnd : ∀ e, q.Keeps (onEnd e))
    (honAnswer : ∀ j a v, q.Keeps (onAnswer j a v) := by intro _ _ _; exact Queue.Keeps.pure _ ())
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    (Service.model (theApp)).toSpec.Invariant fun s =>
      ClaimedOnly (World.view q s) = true ∧ OncePerRun (World.view q s) = true := by
  intro s hs
  obtain ⟨-, -, hnodup, hgood, -⟩ :=
    calls_claimed (workers := workers) (answers := answers) (todo := todo) (events := events)
      (faults := faults) (idleRounds := idleRounds) (tasks_max := tasks_max) (onAnswer := onAnswer)
      I hI hwell hslotted hfront hclaim hfinish honEnd honAnswer hcrash hlogged s hs
  have hslot : ∀ slot ∈ s.outside.slots, ∃ run, slot.key = some run ∧ q.Has s.db run slot.request :=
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
      hsub.nodup (by simpa [Outside.Idempotent.requests, List.filterMap_map, Function.comp_def] using hnodup)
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
keys apart and every lease from going back, with hooks that keep the leases from going back and
within their bound, reached by runs whose leases stay within
`lease_max`: at most one attempt in flight holds the lease its job's pending row has, and no
two hold one lease of one job, whatever the row has. -/
theorem oneLease [BEq (F ⊕ Of W)] [LawfulBEq (F ⊕ Of W)]
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db)
    (hlb : q.LeaseBound lease_max db)
    (hfront : ∀ f, Service.NoCalls (fun {_} t => q.LeaseKeeps t) (front f))
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e)) (hbound : ∀ e, q.BoundKeeps (onEnd e))
    (honAnswer : ∀ j a v, q.LeaseKeeps (onAnswer j a v) :=
      by intro _ _ _; exact Queue.LeaseKeeps.pure _ ())
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    ((Service.model (theApp)).constrainedSpec fun s => fits q s.db).Invariant fun s =>
      OneLease (World.view q s) = true ∧ LeasesApart (World.view q s) = true := by
  intro s hs
  have hholds := ((leased (front := front) (cfg := cfg) (outside := outside) (onAnswer := onAnswer)
    hclash_same hwell hnc hlb hfront honEnd hbound honAnswer hlogged).tasks (workers := workers)
    (answers := answers) (todo := todo) (events := events) (faults := faults)
    (idleRounds := idleRounds) (tasks_max := tasks_max)).invariant s hs
  have hapart : (World.view q s).attempts.Pairwise LeaseApart := by
    refine List.Pairwise.filterMap _ (fun r r' hrr a ha b hb => ?_) hholds.apart
    have hstart : ∀ (r : Service.Running (F ⊕ Of W) S A) (j : Job W),
        (match r.start with
          | .inr (_, .attempt job) => some job
          | .inr (_, .round _) | .inl _ => none) = some j →
        j ∈ held ((theApp).seat r) := by
      intro r j hj
      unfold Service.Setup.seat held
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
    (hwell : q.IdWell db) (hnone : ∀ j, ¬ q.Done db j)
    (hrecords : Records outside fun a => decide (cfg.classify a = .ok))
    (hfront : ∀ f, Service.NoCalls (fun {_} t => q.Keeps t ∧ q.KeepsDone t) (front f))
    (honEnd : ∀ e, q.Keeps (onEnd e))
    (hhook : ∀ e, q.KeepsDone (onEnd e))
    (honAnswer : ∀ j a v, q.Keeps (onAnswer j a v) := by intro _ _ _; exact Queue.Keeps.pure _ ())
    (honAnswerDone : ∀ j a v, q.KeepsDone (onAnswer j a v) :=
      by intro _ _ _; exact Queue.KeepsDone.pure _ ())
    (hlogged : ∀ db, q.ref.getMap (DbState.clearUnlogged db) = q.ref.getMap db :=
      by intro _; rfl) :
    (Service.model (theApp)).toSpec.Invariant fun s => DoneAnswered (World.view q s) = true := by
  intro s hs
  have hworld := (((answered (front := front) (onAnswer := onAnswer) hwell hnone hrecords hfront
    honEnd hhook honAnswer honAnswerDone hlogged).tasks (workers := workers) (answers := answers)
    (todo := todo) (events := events) (faults := faults) (idleRounds := idleRounds)
    (tasks_max := tasks_max)).invariant_all (fun _ => rfl) s hs).world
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
