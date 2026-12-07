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

variable {F W S E A R M D OE : Type} [Tables S]

variable (q : Queue W) (ref : TableRef S Int64 JobRow) (front : F → Program S E (Call W) A R)
  (workers : Nat) (cfg : Config A) (onFinish : Job W → Verdict → TxnME S E Unit) (db : S)
  (outside : Model.Rpc.Server (Held W M D) (Idempotent.Keyed Run W) A OE)
  (answers : Held W M D → Nat → List A) (todo : List F) (events : Held W M D → List (OE × List F))
  (faults : Service.Faults) (idleRounds : Bool) (tasks_max : Nat)
  (layout : JobRow.Layout ref.codec.of)

local notation "theApp" =>
  beside q ref front workers cfg onFinish db outside answers todo events faults idleRounds tasks_max
    layout

variable {q ref front workers cfg onFinish db outside answers todo events faults idleRounds tasks_max
  layout}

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
      layout).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (honFinish : ∀ j v, q.KeepsM ref (onFinish j v)) :
    Proof q ref front cfg onFinish db outside layout where
  World db d _ := I db ∧ Queue.IdWell ref db ∧ Idempotent.Holds (ClaimedFor q ref db) d
  Claimed db _ j := q.HasM ref db j.run j.work
  Txn t := Safe I q ref t
  symm _ := trivial
  init := ⟨hI, hwell, by simp [Idempotent.Holds, Idempotent.requests, hslotted.init]⟩
  fronts := hfront
  claims limit := .of_keeps (hclaim limit)
    (claimDueM_keeps q ref hkey cfg.jobs layout limit)
  commit htxn hworld hrun _ := safe_commit htxn hworld hrun
  finish _ hworld hrun _ :=
    safe_commit (.of_keeps (hfinish _ _ _) (finishM_keeps q ref hkey cfg.jobs onFinish honFinish _ _ _))
      hworld hrun
  claim hworld hrun _ :=
    ⟨fun j hj =>
      ⟨claimDueM_has q ref hkey cfg.jobs layout _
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
      layout).Preserves I)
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
    Proof q ref front cfg onFinish db outside layout where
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
      layout limit hwell hnc hlb hrun
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  commit htxn hworld hrun hfits := leaseSafe_commit htxn hworld hrun hfits
  finish _ hworld hrun hfits :=
    leaseSafe_commit (finishM_leaseSafe q ref hkey hclash_same cfg.jobs onFinish honFinish _ _ _)
      hworld hrun hfits
  claim hworld hrun _ :=
    have h := claimDueM_leases q ref hkey hclash_same cfg.jobs
      layout _ hworld.1 hworld.2.1 hworld.2.2 hrun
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
    Proof q ref front cfg onFinish db outside layout where
  World db d n := Queue.IdWell ref db ∧ Below d n ∧ ∀ j, q.DoneM ref db j → Answered d j.run
  Claimed db _ j := q.HasM ref db j.run j.work
  Sent d id j := Routed d id j.run
  May db d j v := q.HasM ref db j.run j.work ∧ (v = .ok → Answered d j.run)
  Txn t := q.KeepsM ref t ∧ q.KeepsDoneM ref t
  symm _ := trivial
  init := ⟨hwell, by simp [Below, hrecords.init], fun j hj => absurd hj (hnone j)⟩
  fronts := hfront
  claims limit :=
    ⟨claimDueM_keeps q ref hkey cfg.jobs layout limit,
      claimDueM_keepsDone q ref cfg.jobs layout limit⟩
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
      ⟨claimDueM_has q ref hkey cfg.jobs layout _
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
      layout).Preserves I)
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
