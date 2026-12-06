/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Sound
public import Lanes.Db.ReadOnlySound
public import Lanes.Db.Jobs
public import Lanes.Db.MigrationSound
public import Lanes.Db.Wp
public import Lanes.Db.DbMSound

/-!
What the transactions of a jobs table (`Lanes/Db/Jobs.lean`) do to it, for every database:

- **A job's work never changes.** Every transaction of the worker (`Queue.handler`), and
  `enqueue` and `cancel`, keeps each job of the table, with its id and work (`Queue.Keeps`):
  a claim and a finish change how far a job has got, never what it is. With an application whose
  transactions keep it too (`Queue.keeps_beside`), the jobs a database holds only grow.
- **A claim answers a job of the table.** The job a claim answers is a job of the table after
  it, with its id and work (`Queue.claimed_has`): what the worker performs, it read from a
  transaction that committed.
- **Attempts are bounded.** The job a claim answers was pending and due, and is leased for one
  more attempt, never one past `attempts_max` (`Queue.claim_attempts`).
- **Every job due is listed, and a job due is taken.** A listing short of its limit lists every
  pending job due by its time (`Queue.listDue_all`), and at most its limit
  (`Queue.listDue_length`). A claim of a pending job due whose attempts are not spent leases it
  and answers it (`Queue.claim_takes`).
- **A job is leased to one claim.** A claim of a job that is not pending, or not yet due,
  changes nothing and answers no job (`Queue.claim_stale`): a listing may be stale. In a table
  with one job per key (`Queue.one_per_key`), a claim that answers a job writes its lease: the
  job is due `lease_ms` later and its lease is counted once more (`Queue.claim_leases`), so a
  claim of it before that time answers no job (`Queue.claim_held`).
- **Only the current attempt counts.** A finish with a lease that is not the job's changes
  nothing (`Queue.finish_stale`). A finish that counted leaves the job the next lease
  (`Queue.finish_counted`), so a second answer to the attempt changes nothing
  (`Queue.finish_once`). In a batch, an answer that does not count changes nothing and the rest
  of the batch is recorded as it is without it (`Queue.finishAll_skips`); a batch of such
  answers changes nothing (`Queue.finishAll_stale`).
-/

@[expose] public section

namespace Lanes.Db.Jobs

variable {W : Type} (q : Queue W)

namespace Queue

/-- The jobs of the table. -/
def jobs (db : Db) : List (Job W) := (db.rows q.name).filterMap q.ofRow

/-- No two jobs of the table have one id. -/
def Functional (db : Db) : Prop :=
  ∀ j ∈ q.jobs db, ∀ j' ∈ q.jobs db, j.id = j'.id → j = j'

/-- The table has the job of this run with this work: its run is at least `run.number`, and
equal to it if it runs once. -/
def Has (db : Db) (run : Run) (w : W) : Prop :=
  ∃ j ∈ q.jobs db, j.id = run.job ∧ j.work = w ∧
    run.number ≤ j.runs ∧ (¬ 0 < j.every_ms → j.runs = run.number)

/-- A transaction keeps every job of the table, with its id and work, its run never lower
(and unchanged if it runs once), and no id comes to have two jobs. -/
def Keeps {α : Type} (t : Txn α) : Prop :=
  ∀ db a db', q.Functional db → t.run db = .ok (a, db') →
    q.Functional db' ∧ ∀ run w, q.Has db run w → q.Has db' run w

variable {q}

theorem mem_jobs {db : Db} {j : Job W} : j ∈ q.jobs db ↔ ∃ x ∈ db.rows q.name, q.ofRow x = some j :=
  List.mem_filterMap

theorem ofRow_some {x : Row} {j : Job W} (h : q.ofRow x = some j) : ∃ rest, x = .int j.id :: rest := by
  unfold ofRow at h
  split at h
  · next id key work due status attempts lease every note created runs =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨_, rfl⟩
  · cases h

theorem ofRow_key {x : Row} {j : Job W} (h : q.ofRow x = some j) : x.getD 1 .null = .text j.key := by
  unfold ofRow at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  · cases h

theorem keyOf_of_ofRow {x : Row} {j : Job W} (h : q.ofRow x = some j) :
    q.table.keyOf x = [.int j.id] := by
  obtain ⟨rest, rfl⟩ := ofRow_some h
  simp [Table.keyOf, table]

theorem keyOf_toRow (j : Job W) : q.table.keyOf (q.toRow j) = [.int j.id] :=
  keyOf_of_ofRow (q.ofRow_toRow j)

theorem hasKey_iff {x : Row} {id : Int64} {j₀ : Job W} (h : q.ofRow x = some j₀) :
    q.table.hasKey [.int id] x = true ↔ j₀.id = id := by
  simp [Table.hasKey, keyOf_of_ofRow h]

theorem keeps_of_eq {db db' : Db} (h : q.jobs db' = q.jobs db) (hF : q.Functional db) :
    q.Functional db' ∧ ∀ run w, q.Has db run w → q.Has db' run w := by
  unfold Functional Has at *
  rw [h]
  exact ⟨hF, fun _ _ hh => hh⟩

theorem rows_empty (schema : Schema) (name : String) : (Db.empty schema).rows name = [] := by
  unfold Db.empty Db.rows
  induction schema with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

/-- An empty table has no id twice. -/
theorem functional_empty (schema : Schema) : q.Functional (Db.empty schema) := by
  intro j hj
  simp [jobs, rows_empty] at hj

/-! ## Keeping the table -/

theorem Keeps.pure {α : Type} (a : α) : q.Keeps (Txn.pure a) := by
  intro db a' db' hf h
  simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨hf, fun _ _ h => h⟩

theorem Keeps.abort {α : Type} (why : String) : q.Keeps (Txn.abort why : Txn α) := by
  intro db a db' _ h
  simp at h

theorem Keeps.bind {α β : Type} {t : Txn α} {f : α → Txn β} (ht : q.Keeps t) (hf : ∀ a, q.Keeps (f a)) :
    q.Keeps (t.bind f) := by
  intro db b db' hF h
  obtain ⟨a, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨hF₁, hk₁⟩ := ht db a db₁ hF h₁
  obtain ⟨hF₂, hk₂⟩ := hf a db₁ b db' hF₁ h₂
  exact ⟨hF₂, fun id w hh => hk₂ id w (hk₁ id w hh)⟩

theorem Keeps.of_reads {α : Type} {t : Txn α} (ht : t.Reads) : q.Keeps t := by
  intro db a db' hF h
  obtain rfl := ht.run h
  exact ⟨hF, fun _ _ h => h⟩

theorem Keeps.map {α β : Type} {t : Txn α} (f : α → β) (ht : q.Keeps t) : q.Keeps (f <$> t) :=
  Keeps.bind ht fun a => Keeps.pure (f a)

theorem rows_other {o : Op} {db : Db} {r : o.Ret} {db' : Db} (h : o.apply db = .ok (r, db'))
    (ho : o.table.name = q.name) : db'.rows q.name = if o.writes then (o.onRows (db.rows q.name)).2 else db.rows q.name := by
  rw [Op.rows_apply o h, ho]
  by_cases hw : o.writes <;> simp [hw]

theorem insert_keeps (j : Job W) : q.Keeps (q.rows.insert j) := by
  intro db b db' hF h
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.insert q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  rcases Op.insert_rows q.table (q.toRow j) (db.rows q.name) with hsame | ⟨hperm, hfresh⟩
  · have : q.jobs db' = q.jobs db := by
      unfold jobs; rw [hrows]; exact congrArg _ hsame
    exact keeps_of_eq this hF
  · have hmem : ∀ j', j' ∈ q.jobs db' ↔ j' = j ∨ j' ∈ q.jobs db := by
      intro j'
      rw [mem_jobs, mem_jobs]
      constructor
      · rintro ⟨x, hx, hj⟩
        rw [hrows] at hx
        rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with rfl | hx
        · exact .inl (Option.some.inj ((q.ofRow_toRow j).symm.trans hj)).symm
        · exact .inr ⟨x, hx, hj⟩
      · rintro (rfl | ⟨x, hx, hj⟩)
        · exact ⟨q.toRow j', by rw [hrows]; exact hperm.mem_iff.mpr List.mem_cons_self, q.ofRow_toRow j'⟩
        · exact ⟨x, by rw [hrows]; exact hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx), hj⟩
    have hnew : ∀ j₀ ∈ q.jobs db, j₀.id ≠ j.id := by
      intro j₀ hj₀ heq
      obtain ⟨x, hx, hj⟩ := mem_jobs.mp hj₀
      apply hfresh x hx
      rw [keyOf_of_ofRow hj, keyOf_toRow, heq]
    refine ⟨fun a ha b hb hab => ?_,
      fun _ _ ⟨j₀, hj₀, hid, hw, hle, hr⟩ => ⟨j₀, (hmem j₀).mpr (.inr hj₀), hid, hw, hle, hr⟩⟩
    rcases (hmem a).mp ha with rfl | ha' <;> rcases (hmem b).mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (hnew b hb')
    · exact absurd hab (hnew a ha')
    · exact hF a ha' b hb' hab

/-- An update of a job the table has to the same job keeps it. -/
theorem update_keeps (j : Job W) {db : Db} {b : Bool} {db' : Db} (hF : q.Functional db)
    (hhas : ∃ j₁ ∈ q.jobs db, j₁.Same j) (h : (q.rows.update j).run db = .ok (b, db')) :
    q.Functional db' ∧ ∀ run w, q.Has db run w → q.Has db' run w := by
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  have hkey := keyOf_toRow (q := q) j
  rcases Op.update_rows q.table (q.toRow j) (db.rows q.name) with hsame | hmap
  · have : q.jobs db' = q.jobs db := by
      unfold jobs; rw [hrows]; exact congrArg _ hsame
    exact keeps_of_eq this hF
  · rw [hkey] at hmap
    obtain ⟨j₁, hj₁, hid₁, -, hw₁, hevery₁, -, hruns_le₁, hruns₁⟩ := hhas
    have hmem : ∀ j', j' ∈ q.jobs db' ↔ (j' = j ∧ ∃ j₀ ∈ q.jobs db, j₀.id = j.id) ∨
        (j' ∈ q.jobs db ∧ j'.id ≠ j.id) := by
      intro j'
      rw [mem_jobs, hrows, hmap]
      constructor
      · rintro ⟨y, hy, hj⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        by_cases hk : q.table.hasKey [.int j.id] x = true
        · simp only [hk, ↓reduceIte] at hj
          obtain rfl := Option.some.inj ((q.ofRow_toRow j).symm.trans hj)
          cases hx' : q.ofRow x with
          | none =>
            obtain ⟨rest, rfl⟩ : ∃ rest, x = .int j.id :: rest := by
              simp [Table.hasKey, Table.keyOf, table] at hk
              match x, hk with
              | v :: rest, hk => exact ⟨rest, by simp_all⟩
            exact .inl ⟨rfl, j₁, hj₁, hid₁.symm⟩
          | some j₀ => exact .inl ⟨rfl, j₀, mem_jobs.mpr ⟨x, hx, hx'⟩, (hasKey_iff hx').mp hk⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hj
          exact .inr ⟨mem_jobs.mpr ⟨x, hx, hj⟩, fun heq => hk ((hasKey_iff hj).mpr heq)⟩
      · rintro (⟨rfl, j₀, hj₀, hid⟩ | ⟨hj, hne⟩)
        · obtain ⟨x, hx, hx'⟩ := mem_jobs.mp hj₀
          exact ⟨q.toRow j', List.mem_map.mpr ⟨x, hx, by simp [(hasKey_iff hx').mpr hid]⟩, q.ofRow_toRow j'⟩
        · obtain ⟨x, hx, hx'⟩ := mem_jobs.mp hj
          refine ⟨x, List.mem_map.mpr ⟨x, hx, ?_⟩, hx'⟩
          have : ¬ q.table.hasKey [.int j.id] x = true := fun hk => hne ((hasKey_iff hx').mp hk)
          simp [this]
    refine ⟨fun a ha c hc hac => ?_, fun run w ⟨j₀, hj₀, hid, hw, hle, hr⟩ => ?_⟩
    · rcases (hmem a).mp ha with ⟨rfl, -⟩ | ⟨ha, hna⟩ <;> rcases (hmem c).mp hc with ⟨rfl, -⟩ | ⟨hc, hnc⟩
      · rfl
      · exact absurd hac.symm hnc
      · exact absurd hac hna
      · exact hF a ha c hc hac
    · by_cases hj : j₀.id = j.id
      · obtain rfl := hF j₀ hj₀ j₁ hj₁ (hj.trans hid₁)
        exact ⟨j, (hmem j).mpr (.inl ⟨rfl, j₀, hj₀, hj⟩), hj ▸ hid, hw₁.trans hw,
          Int64.le_trans hle hruns_le₁, fun h => (hruns₁ (hevery₁ ▸ h)).trans (hr (hevery₁ ▸ h))⟩
      · exact ⟨j₀, (hmem j₀).mpr (.inr ⟨hj₀, hj⟩), hid, hw, hle, hr⟩

/-! ## What a read gives -/

theorem mapM_decode_mem {rows : List Row} {db : Db} {js : List (Job W)} {db' : Db}
    (h : (rows.mapM q.rows.decode).run db = .ok (js, db')) : ∀ j ∈ js, ∃ x ∈ rows, q.ofRow x = some j := by
  induction rows generalizing db js db' with
  | nil => simp [List.mapM_nil] at h; obtain ⟨rfl, -⟩ := h; simp
  | cons x rest ih =>
    simp only [List.mapM_cons, Txn.bind_eq] at h
    obtain ⟨j₀, db₁, h₀, h⟩ := Txn.run_bind_ok_inv h
    obtain ⟨js', db₂, h₁, h⟩ := Txn.run_bind_ok_inv h
    simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨x, List.mem_cons_self, q.rows.run_decode h₀⟩
    · obtain ⟨y, hy, hy'⟩ := ih h₁ j hj
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem Scan.run_sub (s : Scan) (rows : List Row) : ∀ x ∈ s.run rows, x ∈ rows ∧ s.matches x = true := by
  intro x hx
  unfold Scan.run at hx
  have := (List.mergeSort_perm _ s.before).mem_iff.mp (List.mem_of_mem_take hx)
  exact List.mem_filter.mp this

theorem scan_mem {s : Scan} {db : Db} {js : List (Job W)} {db' : Db}
    (h : (q.rows.scan s).run db = .ok (js, db')) :
    db' = db ∧ ∀ j ∈ js, j ∈ q.jobs db ∧ ∃ x, q.ofRow x = some j ∧ ({ s with table := q.table } : Scan).matches x := by
  refine ⟨(TableOf.scan_reads _ _).run h, ?_⟩
  obtain ⟨rows, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨hr, rfl⟩ : rows = ({ s with table := q.table } : Scan).run (db.rows q.name) ∧ db₁ = db := by
    have := Txn.run_single h₁
    obtain ⟨-, hr⟩ := Op.apply_ok _ this
    exact ⟨hr, Op.apply_read _ rfl this⟩
  intro j hj
  obtain ⟨x, hx, hj'⟩ := mapM_decode_mem h₂ j hj
  rw [hr] at hx
  obtain ⟨hx, hm⟩ := Scan.run_sub _ _ x hx
  exact ⟨mem_jobs.mpr ⟨x, hx, hj'⟩, x, hj', hm⟩

theorem lookup_mem {i : Index} {vals : Row} {limit : Nat} {db : Db} {js : List (Job W)} {db' : Db}
    (h : (q.rows.lookup i vals limit).run db = .ok (js, db')) : db' = db ∧ ∀ j ∈ js, j ∈ q.jobs db := by
  refine ⟨(TableOf.lookup_reads _ _ _ _).run h, ?_⟩
  obtain ⟨rows, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  have ha := Txn.run_single h₁
  obtain ⟨-, hr⟩ := Op.apply_ok _ ha
  obtain rfl := Op.apply_read _ rfl ha
  intro j hj
  obtain ⟨x, hx, hj'⟩ := mapM_decode_mem h₂ j hj
  rw [hr] at hx
  exact mem_jobs.mpr ⟨x, (Scan.run_sub _ _ x hx).1, hj'⟩

theorem get_mem {id : Int64} {db : Db} {r : Option (Job W)} {db' : Db}
    (h : (q.rows.get [.int id]).run db = .ok (r, db')) :
    db' = db ∧ ∀ j, r = some j → j ∈ q.jobs db ∧ j.id = id := by
  refine ⟨(TableOf.get_reads _ _).run h, ?_⟩
  intro j hj
  subst hj
  obtain ⟨row, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  have ha := Txn.run_single h₁
  obtain ⟨-, hr⟩ := Op.apply_ok _ ha
  obtain rfl := Op.apply_read _ rfl ha
  cases row with
  | none => simp at h₂
  | some x =>
    obtain ⟨j', db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
    simp at h₄
    obtain ⟨rfl, -⟩ := h₄
    have hx := q.rows.run_decode h₃
    simp only [Op.onRows] at hr
    have hfind := List.find?_some hr.symm
    have hmem := List.mem_of_find?_eq_some hr.symm
    exact ⟨mem_jobs.mpr ⟨x, hmem, hx⟩, (hasKey_iff hx).mp hfind⟩

/-! ## The worker's transactions keep the table -/

theorem claimed_id (cfg : Config) (now : Int64) (j : Job W) : (cfg.claimed now j).id = j.id := by
  unfold Config.claimed; split <;> rfl

theorem claimed_work (cfg : Config) (now : Int64) (j : Job W) : (cfg.claimed now j).work = j.work := by
  unfold Config.claimed; split <;> rfl

theorem finished_id (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    (cfg.finished now j v).id = j.id := by
  unfold Config.finished; split <;> (try split) <;> (try split) <;> rfl

theorem finished_work (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    (cfg.finished now j v).work = j.work := by
  unfold Config.finished; split <;> (try split) <;> (try split) <;> rfl

theorem has_of_mem {db : Db} {j : Job W} (h : j ∈ q.jobs db) : q.Has db j.run j.work :=
  ⟨j, h, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

private theorem int64_le_add_one {x : Int64} (h : x < Int64.maxValue) : x ≤ x + 1 := by
  have hlt := Int64.lt_iff_toInt_lt.mp h
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
  have hmin := x.le_toInt
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.le_iff_toInt_le, Int64.toInt_add, h1, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem claimed_same (cfg : Config) (now : Int64) (j : Job W) : j.Same (cfg.claimed now j) := by
  unfold Config.claimed; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

theorem finished_same (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    j.Same (cfg.finished now j v) := by
  unfold Config.finished
  split
  · split
    · split
      · next hlt => exact ⟨rfl, rfl, rfl, rfl, rfl, int64_le_add_one hlt, fun h => absurd ‹_› h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

/-- **A claim keeps the run.** The job a claim leases is at the run it was at. -/
theorem claimed_run (cfg : Config) (now : Int64) (j : Job W) : (cfg.claimed now j).run = j.run := by
  unfold Config.claimed; split <;> rfl

/-- **A success of a schedule ends the run, and nothing else does.** The job an answer leaves is
at its next run when the answer is `ok`, the job runs again, and `runs` has not reached
`Int64.maxValue`; and at the same run otherwise: after a failure, the next attempt is of the run
that failed. -/
theorem finished_run (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    (cfg.finished now j v).run =
      if v = .ok ∧ 0 < j.every_ms ∧ j.runs < Int64.maxValue then j.run.next else j.run := by
  unfold Config.finished
  cases v with
  | ok =>
    simp only [true_and]
    split
    · next hev =>
      split
      · next hlt => simp [hev, hlt, Job.run, Run.next]
      · next hlt => simp [hev, hlt, Job.run]
    · next hev => simp [hev, Job.run]
  | retry _ => simp only [reduceCtorEq, false_and, ↓reduceIte]; split <;> rfl
  | fatal _ => simp [Job.run]

theorem run_map {α β : Type} (f : α → β) (t : Txn α) {db : Db} {b : β} {db' : Db}
    (h : (f <$> t).run db = .ok (b, db')) : ∃ a, t.run db = .ok (a, db') ∧ b = f a := by
  obtain ⟨a, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv (t := t) (f := fun a => Txn.pure (f a)) h
  simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₂
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨a, h₁, rfl⟩

theorem keeps_pure_run {α : Type} {a b : α} {db db' : Db} (hF : q.Functional db)
    (h : (Txn.pure a).run db = .ok (b, db')) : q.Functional db' ∧ ∀ run w, q.Has db run w → q.Has db' run w :=
  Keeps.pure a db b db' hF h

/-- The listing as a transaction: the projected scan of the jobs due, then their ids. -/
theorem listDue_txn (now : Int64) (limit : Nat) :
    (q.listDue now limit).txn =
      (fun rows : List Row => rows.filterMap Queue.rowId) <$>
        Txn.scanCols (q.due now (min limit Scan.limit_max)) [0] := by
  simp only [listDue, Query.bind_eq, Query.txn_bind, Query.txn_scanCols]
  rfl

/-- A claim keeps the table, and the job it answers is a job the table has after, claimed from
one that was pending and due. -/
theorem claim_keeps (cfg : Config) (id now : Int64) {db : Db} {out : Option (Job W)} {db' : Db}
    (hF : q.Functional db) (h : (q.claim cfg id now).run db = .ok (out, db')) :
    q.Functional db' ∧ (∀ run w, q.Has db run w → q.Has db' run w) ∧
      ∀ j', out = some j' → q.Has db' j'.run j'.work ∧
        ∃ j ∈ q.jobs db, j.id = id ∧ j.status = .pending ∧ j.due_ms ≤ now ∧
          j' = cfg.claimed now j ∧ j'.status = .pending := by
  simp only [claim, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  have hnone : (Txn.pure (none : Option (Job W))).run db₁ = .ok (out, db') →
      q.Functional db' ∧ (∀ run w, q.Has db₁ run w → q.Has db' run w) ∧ ∀ j', out = some j' →
        q.Has db' j'.run j'.work ∧ ∃ j ∈ q.jobs db₁, j.id = id ∧ j.status = .pending ∧ j.due_ms ≤ now ∧
          j' = cfg.claimed now j ∧ j'.status = .pending := fun h₂ => by
    obtain ⟨hF', hk⟩ := keeps_pure_run hF h₂
    simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₂
    exact ⟨hF', hk, fun j' hj' => by rw [← h₂.1] at hj'; cases hj'⟩
  cases r with
  | none => exact hnone h₂
  | some j =>
    obtain ⟨hj, hid⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · next hc =>
      obtain ⟨b, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
      simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
      obtain ⟨rfl, rfl⟩ := h₄
      have hhas : q.Has db₁ (cfg.claimed now j).run (cfg.claimed now j).work := by
        rw [claimed_run, claimed_work]; exact has_of_mem hj
      obtain ⟨hF', hk⟩ := update_keeps _ hF ⟨j, hj, claimed_same cfg now j⟩ h₃
      refine ⟨hF', hk, fun j' hj' => ?_⟩
      split at hj'
      · next hp =>
        obtain rfl := Option.some.inj hj'
        exact ⟨hk _ _ hhas, j, hj, hid, hc.1, hc.2, rfl, hp⟩
      · cases hj'
    · exact hnone h₂

theorem finish_keeps (cfg : Config) (id lease now : Int64) (v : Verdict) :
    q.Keeps (q.finish cfg id lease now v) := by
  intro db b db' hF h
  simp only [finish, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => exact keeps_pure_run hF h₂
  | some j =>
    obtain ⟨hj, -⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · exact update_keeps _ hF ⟨j, hj, finished_same cfg now j v⟩ h₂
    · exact keeps_pure_run hF h₂

theorem finishAll_keeps (cfg : Config) (now : Int64) : ∀ os, q.Keeps (q.finishAll cfg now os)
  | [] => Keeps.pure _
  | o :: os => Keeps.bind (finish_keeps cfg o.id o.lease now o.verdict) fun _ =>
      Keeps.bind (finishAll_keeps cfg now os) fun _ => Keeps.pure _

theorem cancel_keeps (key : String) : q.Keeps (q.cancel key) := by
  intro db b db' hF h
  simp only [cancel, Txn.bind_eq] at h
  obtain ⟨js, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hjs⟩ := lookup_mem h₁
  cases js with
  | nil => exact keeps_pure_run hF h₂
  | cons j _ =>
    simp only at h₂
    split at h₂
    · exact update_keeps { j with status := .cancelled, lease := j.lease + 1 } hF
        ⟨j, hjs j List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩ h₂
    · exact keeps_pure_run hF h₂

theorem enqueue_keeps (id : Int64) (key : String) (work : W) (due every : Int64)
    (created : Int64 := 0) :
    q.Keeps (q.enqueue id key work due every created) := by
  unfold enqueue
  dsimp only
  split
  · refine Keeps.bind (insert_keeps _) fun b => ?_
    cases b
    · refine Keeps.bind (Keeps.of_reads (TableOf.lookup_reads _ _ _ _)) fun js => ?_
      cases js with
      | cons j _ => exact Keeps.pure _
      | nil => exact Keeps.abort _
    · exact Keeps.pure _
  · exact Keeps.abort _

/-- Every transaction of the worker keeps the table. -/
theorem handler_keeps (cfg : Config) (r : Req) : q.Keeps (q.handler cfg r) := by
  cases r with
  | due now limit => exact Keeps.of_reads (Query.txn_reads _)
  | claim id now =>
    refine Keeps.map _ fun db a db' hF h => ?_
    obtain ⟨hF', hk, -⟩ := claim_keeps cfg id now hF h
    exact ⟨hF', hk⟩
  | finish now os => exact Keeps.map _ (finishAll_keeps cfg now _)

/-- An application whose transactions keep the table, and the worker's, keep it. -/
theorem keeps_beside {Q A : Type} {app : Handler Q A} (happ : ∀ c x, q.Keeps (app.txnAt c x))
    (cfg : Config) (c : Handler.Ctx app.ids) : ∀ x, q.Keeps ((beside app (q.handler cfg)).txnAt c x)
  | .inl x => Keeps.map _ (happ c x)
  | .inr r => Keeps.map _ (handler_keeps cfg r)

/-- **A claim answers a job of the table.** A transaction beside the worker's that answers a
job claimed is a claim, and that job is a job of the table after it, with its run and work. -/
theorem claimed_has {Q A : Type} (app : Handler Q A) (cfg : Config) (c : Handler.Ctx app.ids)
    (x : Q ⊕ Req) {db : Db} {j : Job W} {db' : Db} (hF : q.Functional db)
    (h : ((beside app (q.handler cfg)).txnAt c x).run db = .ok (.inr (.claimed (some j)), db')) :
    q.Has db' j.run j.work := by
  cases x with
  | inl x =>
    obtain ⟨a, -, ha⟩ := run_map _ _ h
    cases ha
  | inr r =>
    obtain ⟨a, h, ha⟩ := run_map _ _ h
    cases ha
    cases r with
    | due now limit =>
      obtain ⟨ids, -, hout⟩ := (Query.run_txn_ok _).mp h
      simp only [Queue.handler, Query.txn_map] at h
      obtain ⟨out, -, hout⟩ := run_map _ _ h
      cases hout
    | claim id now =>
      simp only [Queue.handler] at h
      obtain ⟨out, h, hout⟩ := run_map _ _ h
      cases hout
      exact ((claim_keeps cfg id now hF h).2.2 j rfl).1
    | finish now os =>
      simp only [Queue.handler] at h
      obtain ⟨out, -, hout⟩ := run_map _ _ h
      cases hout


/-! ## Bounds, and every job due taken -/

theorem scan_length {s : Scan} {db : Db} {js : List (Job W)} {db' : Db}
    (h : (q.rows.scan s).run db = .ok (js, db')) : js.length ≤ s.limit := by
  obtain ⟨rows, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨-, hr⟩ := Op.apply_ok _ (Txn.run_single h₁)
  have hr' : rows = Scan.run { s with table := q.table } (db.rows q.name) := hr
  rw [Txn.run_mapM_length _ _ h₂, hr']
  exact List.length_take_le _ _

theorem rowId_ofRow {x : Row} {j : Job W} (h : q.ofRow x = some j) : Queue.rowId x = some j.id := by
  unfold ofRow at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  · cases h

/-- **A listing is bounded.** It answers at most its limit, and at most `Scan.limit_max`. -/
theorem listDue_length (now : Int64) (limit : Nat) {db : Db} {ids : List Int64} {db' : Db}
    (h : (q.listDue now limit).txn.run db = .ok (ids, db')) :
    ids.length ≤ limit ∧ ids.length ≤ Scan.limit_max := by
  rw [listDue_txn] at h
  obtain ⟨rows, hrows, rfl⟩ := run_map _ _ h
  obtain ⟨-, hr⟩ := Op.apply_ok _ (Txn.run_single hrows)
  have hlen : rows.length ≤ min limit Scan.limit_max := by
    rw [hr]; simp only [Op.onRows, List.length_map]; exact List.length_take_le _ _
  have hfm : (rows.filterMap Queue.rowId).length ≤ rows.length := List.length_filterMap_le _ _
  omega

theorem claimed_pending {cfg : Config} {now : Int64} {j : Job W}
    (h : (cfg.claimed now j).status = .pending) :
    cfg.spent j = false ∧ (cfg.claimed now j).attempts = j.attempts + 1 ∧
      (cfg.claimed now j).due_ms = now + Int64.ofNat cfg.lease_ms := by
  unfold Config.claimed at h ⊢
  split at h
  · simp at h
  · next hs => simp [hs]

/-- **Attempts are bounded.** The job a claim answers was pending and due, and is leased for
one more attempt of a job whose attempts were not spent: the attempts of a run never pass
`attemptsMax` (`max 1 attempts_max`). -/
theorem claim_attempts (cfg : Config) (id now : Int64) {db : Db} {j' : Job W} {db' : Db}
    (hF : q.Functional db) (h : (q.claim cfg id now).run db = .ok (some j', db')) :
    ∃ j ∈ q.jobs db, j.id = id ∧ j.status = .pending ∧ j.due_ms ≤ now ∧
      j.attempts.toInt.toNat < cfg.attemptsMax ∧ j'.attempts = j.attempts + 1 ∧ j'.id = j.id ∧
      j'.lease = j.lease + 1 := by
  obtain ⟨j, hj, hid, hp, hdue, heq, hst⟩ := ((claim_keeps cfg id now hF h).2.2 j' rfl).2
  subst heq
  obtain ⟨hs, ha, -⟩ := claimed_pending hst
  refine ⟨j, hj, hid, hp, hdue, ?_, ha, claimed_id cfg now j, ?_⟩
  · simp only [Config.spent, decide_eq_false_iff_not] at hs
    omega
  · unfold Config.claimed; split <;> rfl

theorem Scan.run_all (s : Scan) (rows : List Row) (h : (rows.filter s.matches).length ≤ s.limit) :
    ∀ x ∈ rows, s.matches x = true → x ∈ s.run rows := by
  intro x hx hm
  unfold Scan.run
  rw [List.take_of_length_le (by simpa using h)]
  exact List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨hx, hm⟩)

theorem mapM_decode_all {rows : List Row} {db : Db} {js : List (Job W)} {db' : Db}
    (h : (rows.mapM q.rows.decode).run db = .ok (js, db')) : ∀ x ∈ rows, ∀ j, q.ofRow x = some j → j ∈ js := by
  induction rows generalizing db js db' with
  | nil => intro x hx; cases hx
  | cons x rest ih =>
    simp only [List.mapM_cons, Txn.bind_eq] at h
    obtain ⟨j₀, db₁, h₀, h⟩ := Txn.run_bind_ok_inv h
    obtain ⟨js', db₂, h₁, h⟩ := Txn.run_bind_ok_inv h
    simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro y hy j hj
    rcases List.mem_cons.mp hy with rfl | hy
    · have h₀' : q.ofRow y = some j₀ := q.rows.run_decode h₀
      rw [h₀'] at hj
      obtain rfl := Option.some.inj hj
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h₁ y hy j hj)

/-- A pending job due by `now_ms` is one the claim's scan looks for. -/
theorem due_matches {now : Int64} {limit : Nat} {x : Row} {j : Job W} (hx : q.ofRow x = some j)
    (hp : j.status = .pending) (hdue : j.due_ms.toInt ≤ now.toInt) :
    ({ q.due now limit with table := q.table } : Scan).matches x = true := by
  unfold ofRow at hx
  split at hx
  · next id key work dueV status attempts lease every note created runs =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨w, -, st, hst, rfl⟩ := hx
    simp only at hp hdue
    subst hp
    have : status = 0 := by
      unfold Status.ofCode at hst
      split at hst
      · assumption
      · split at hst <;> (try split at hst) <;> (try split at hst) <;> simp at hst
    subst this
    simp [Scan.matches, Scan.conds, Scan.columns, due, byDue, Cond.holds, Value.compare, Status.code,
      Int.compare_eq_gt]
    omega
  · cases hx

/-- **Every job due is listed.** A listing whose scan finds no more pending jobs due by its
time than its limit lists every one. -/
theorem listDue_all (now : Int64) (limit : Nat) {db : Db} {ids : List Int64} {db' : Db}
    (h : (q.listDue now limit).txn.run db = .ok (ids, db'))
    (hroom : ((db.rows q.name).filter
      ({ q.due now (min limit Scan.limit_max) with table := q.table } : Scan).matches).length
        ≤ min limit Scan.limit_max) :
    ∀ j ∈ q.jobs db, j.status = .pending → j.due_ms.toInt ≤ now.toInt → j.id ∈ ids := by
  intro j hj hp hdue
  rw [listDue_txn] at h
  obtain ⟨rows, hrows, rfl⟩ := run_map _ _ h
  have ha := Txn.run_single hrows
  obtain ⟨-, hr⟩ := Op.apply_ok _ ha
  obtain ⟨x, hx, hx'⟩ := mem_jobs.mp hj
  have hm := due_matches (limit := min limit Scan.limit_max) hx' hp hdue
  have hin : [x.getD 0 .null] ∈ rows := by
    rw [hr]
    exact List.mem_map_of_mem (f := fun r : Row => [r.getD 0 .null]) (Scan.run_all _ _ hroom x hx hm)
  have hid0 : Queue.rowId [x.getD 0 .null] = some j.id := by
    have hrid := rowId_ofRow hx'
    cases x with
    | nil => cases hrid
    | cons v vs => cases v <;> simp [Queue.rowId] at hrid ⊢; exact hrid
  exact List.mem_filterMap.mpr ⟨[x.getD 0 .null], hin, hid0⟩

/-- A row of the key `get` asks for is found, and what it finds is a job of that id. -/
theorem get_some {id : Int64} {db : Db} {r : Option (Job W)} {db' : Db}
    (h : (q.rows.get [.int id]).run db = .ok (r, db')) (hex : ∃ j ∈ q.jobs db, j.id = id) :
    ∃ j, r = some j := by
  obtain ⟨row, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨-, hr⟩ := Op.apply_ok _ (Txn.run_single h₁)
  cases row with
  | some x =>
    obtain ⟨j', db₂, -, h₄⟩ := Txn.run_bind_ok_inv h₂
    simp at h₄
    exact ⟨j', h₄.1.symm⟩
  | none =>
    obtain ⟨j, hj, hid⟩ := hex
    obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj
    simp only [Op.onRows] at hr
    exact absurd ((hasKey_iff hxj).mpr hid) (List.find?_eq_none.mp hr.symm x hx)

/-- **A job due is taken.** A claim of an id whose jobs in the table are pending, due by its
time and with attempts left leases one and answers it, for an attempt. -/
theorem claim_takes (cfg : Config) (id now : Int64) {db : Db} {out : Option (Job W)} {db' : Db}
    (h : (q.claim cfg id now).run db = .ok (out, db')) (hex : ∃ j ∈ q.jobs db, j.id = id)
    (hdue : ∀ j ∈ q.jobs db, j.id = id → j.status = .pending ∧ j.due_ms ≤ now ∧ cfg.spent j = false) :
    ∃ j ∈ q.jobs db, j.id = id ∧ out = some (cfg.claimed now j) := by
  simp only [claim, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨j, rfl⟩ := get_some h₁ hex
  obtain ⟨rfl, hr⟩ := get_mem h₁
  obtain ⟨hj, hid⟩ := hr j rfl
  obtain ⟨hp, hd, hs⟩ := hdue j hj hid
  simp only [hp, hd, and_self, ↓reduceIte] at h₂
  obtain ⟨b, db₂, -, h₄⟩ := Txn.run_bind_ok_inv h₂
  simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
  have hst : (cfg.claimed now j).status = .pending := by unfold Config.claimed; simp [hs, hp]
  simp only [hst, ↓reduceIte] at h₄
  exact ⟨j, hj, hid, h₄.1.symm⟩

/-- **A job is leased to one claim.** A claim of a job that is not pending, or not yet due,
changes nothing and answers no job. -/
theorem claim_stale (cfg : Config) {id now : Int64} {db : Db} {out : Option (Job W)} {db' : Db}
    (hstale : ∀ j ∈ q.jobs db, j.id = id → j.status ≠ .pending ∨ now < j.due_ms)
    (h : (q.claim cfg id now).run db = .ok (out, db')) : db' = db ∧ out = none := by
  simp only [claim, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => simp at h₂; exact ⟨h₂.2.symm, h₂.1.symm⟩
  | some j =>
    obtain ⟨hj, hid⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · next hc =>
      rcases hstale j hj hid with hn | hn
      · exact absurd hc.1 hn
      · exact absurd hc.2 (Int64.not_le.mpr hn)
    · simp at h₂; exact ⟨h₂.2.symm, h₂.1.symm⟩

/-- **Only the current attempt counts.** A finish whose lease is not the job's changes nothing
and answers that it was not counted. -/
theorem finish_stale (cfg : Config) {id lease now : Int64} {v : Verdict} {db : Db} {b : Bool}
    {db' : Db} (hstale : ∀ j ∈ q.jobs db, j.id = id → j.lease ≠ lease)
    (h : (q.finish cfg id lease now v).run db = .ok (b, db')) : db' = db ∧ b = false := by
  simp only [finish, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => simp at h₂; exact ⟨h₂.2.symm, h₂.1⟩
  | some j =>
    obtain ⟨hj, hid⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · next hc => exact absurd hc.2 (hstale j hj hid)
    · simp at h₂; exact ⟨h₂.2.symm, h₂.1⟩


theorem finishAll_cons {cfg : Config} {now : Int64} {o : Outcome} {os : List Outcome} {db : Db}
    {out : List Bool} {db' : Db} (h : (q.finishAll cfg now (o :: os)).run db = .ok (out, db')) :
    ∃ b db₁ rest, (q.finish cfg o.id o.lease now o.verdict).run db = .ok (b, db₁) ∧
      (q.finishAll cfg now os).run db₁ = .ok (rest, db') ∧ out = b :: rest := by
  simp only [finishAll, Txn.bind_eq] at h
  obtain ⟨b, db₁, h₁, h⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rest, db₂, h₂, h⟩ := Txn.run_bind_ok_inv h
  simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨b, db₁, rest, h₁, h₂, rfl⟩

/-- **A stale answer does not stop a batch.** An answer whose lease is not its job's changes
nothing and is not counted, and the rest of the batch is recorded as it is without it. -/
theorem finishAll_skips (cfg : Config) {now : Int64} {o : Outcome} {os : List Outcome} {db : Db}
    {out : List Bool} {db' : Db} (hstale : ∀ j ∈ q.jobs db, j.id = o.id → j.lease ≠ o.lease)
    (h : (q.finishAll cfg now (o :: os)).run db = .ok (out, db')) :
    ∃ rest, out = false :: rest ∧ (q.finishAll cfg now os).run db = .ok (rest, db') := by
  obtain ⟨b, db₁, rest, h₁, h₂, rfl⟩ := finishAll_cons h
  obtain ⟨rfl, rfl⟩ := finish_stale cfg hstale h₁
  exact ⟨rest, rfl, h₂⟩

/-- A batch of answers whose leases are not their jobs' changes nothing, and none counts. -/
theorem finishAll_stale (cfg : Config) {now : Int64} : ∀ {os : List Outcome} {db : Db}
    {out : List Bool} {db' : Db}, (∀ o ∈ os, ∀ j ∈ q.jobs db, j.id = o.id → j.lease ≠ o.lease) →
      (q.finishAll cfg now os).run db = .ok (out, db') → db' = db ∧ out = os.map fun _ => false
  | [], db, out, db', _, h => by
    simp only [finishAll, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  | o :: os, db, out, db', hstale, h => by
    obtain ⟨rest, rfl, h₂⟩ := finishAll_skips cfg (hstale o List.mem_cons_self) h
    obtain ⟨rfl, rfl⟩ := finishAll_stale cfg (fun o' ho' => hstale o' (List.mem_cons_of_mem _ ho')) h₂
    exact ⟨rfl, rfl⟩

/-! ## One job per key -/

/-- No two jobs of distinct ids hold one key. -/
def KeyUnique (db : Db) : Prop := q.table.Unique byKey (db.rows q.name)

/-- An operation on a table named as the jobs table is on the jobs table. -/
def OnTable (o : Op) : Prop := o.table.name = q.name → o.table = q.table

theorem keyUnique_jobs {db : Db} (h : q.KeyUnique db) :
    ∀ j ∈ q.jobs db, ∀ j' ∈ q.jobs db, j.key = j'.key → j.id = j'.id := by
  intro j hj j' hj' hk
  obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj
  obtain ⟨y, hy, hyj⟩ := mem_jobs.mp hj'
  have hp : byKey.project x = byKey.project y := by
    simp only [Index.project, byKey, List.map_cons, List.map_nil, ofRow_key hxj, ofRow_key hyj, hk]
  have := h x hx y hy hp
  rw [keyOf_of_ofRow hxj, keyOf_of_ofRow hyj] at this
  simpa using this

section Ops

variable (q) {P : Op → Prop} (hP : ∀ o : Op, o.table = q.table → P o)

theorem decode_all (r : Row) : (q.rows.decode r).All P := by
  unfold TableOf.decode; split
  · exact .pure _
  · exact .abort _

include hP

theorem get_all (key : Row) : (q.rows.get key).All P :=
  Txn.All.bind (Txn.All.single (hP _ rfl)) fun r => by
    cases r with
    | some x => exact Txn.All.bind (decode_all q x) fun _ => .pure _
    | none => exact .pure _

theorem scan_all (s : Scan) : (q.rows.scan s).All P :=
  Txn.All.bind (Txn.All.single (hP _ rfl)) fun rows => Txn.All.mapM _ (decode_all q) rows

theorem lookup_all (i : Index) (vals : Row) (limit : Nat) : (q.rows.lookup i vals limit).All P :=
  Txn.All.bind (Txn.All.single (hP _ rfl)) fun rows => Txn.All.mapM _ (decode_all q) rows

theorem insert_all (j : Job W) : (q.rows.insert j).All P := Txn.All.single (hP _ rfl)

theorem update_all (j : Job W) : (q.rows.update j).All P := Txn.All.single (hP _ rfl)

theorem enqueue_all (id : Int64) (key : String) (work : W) (due every : Int64)
    (created : Int64 := 0) :
    (q.enqueue id key work due every created).All P := by
  unfold enqueue
  dsimp only
  split
  · refine Txn.All.bind (insert_all q hP _) fun b => ?_
    cases b
    · refine Txn.All.bind (lookup_all q hP _ _ _) fun js => ?_
      cases js with
      | cons j _ => exact .pure _
      | nil => exact .abort _
    · exact .pure _
  · exact .abort _

theorem cancel_all (key : String) : (q.cancel key).All P := by
  refine Txn.All.bind (lookup_all q hP _ _ _) fun js => ?_
  cases js with
  | nil => exact .pure _
  | cons j _ =>
    simp only
    split
    · exact update_all q hP _
    · exact .pure _

theorem claim_all (cfg : Config) (id now : Int64) : (q.claim cfg id now).All P := by
  refine Txn.All.bind (get_all q hP _) fun r => ?_
  cases r with
  | none => exact .pure _
  | some j =>
    simp only
    split
    · exact Txn.All.bind (update_all q hP _) fun _ => .pure _
    · exact .pure _

theorem finish_all (cfg : Config) (id lease now : Int64) (v : Verdict) :
    (q.finish cfg id lease now v).All P := by
  refine Txn.All.bind (get_all q hP _) fun r => ?_
  cases r with
  | none => exact .pure _
  | some j =>
    simp only
    split
    · exact update_all q hP _
    · exact .pure _

theorem finishAll_all (cfg : Config) (now : Int64) : ∀ os, (q.finishAll cfg now os).All P
  | [] => .pure _
  | o :: os => Txn.All.bind (finish_all q hP cfg o.id o.lease now o.verdict) fun _ =>
      Txn.All.bind (finishAll_all cfg now os) fun _ => .pure _

theorem handler_all (cfg : Config) (r : Req) : (q.handler cfg r).All P := by
  cases r with
  | due now limit =>
    simp only [Queue.handler, Query.txn_map, listDue_txn]
    exact Txn.All.map _ (Txn.All.map _ (.op _ _ (hP _ rfl) fun _ => .pure _))
  | claim id now => exact Txn.All.map _ (claim_all q hP cfg id now)
  | finish now os => exact Txn.All.map _ (finishAll_all q hP cfg now _)

end Ops

/-- **One job per key.** Beside an application whose operations on a table of the jobs table's
name are on that table, every database the store may hold, after every run and once any call
still outstanding or lost takes effect, has no two jobs of distinct ids under one key: at most
one job, and so at most one current attempt (`finish_stale`), per key. -/
theorem one_per_key [DecidableEq W] {Q A : Type} [DecidableEq Q] [DecidableEq A] {app : Handler Q A}
    (happ : ∀ c x, (app.txnAt c x).All q.OnTable) (cfg : Config) {In Out : Type} (dbcfg : Db.Config)
    (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W)) {start : Db} (hstart : q.KeyUnique start)
    {ctxs : Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {tr : List (Out ⊕ In)} {s : Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hrun : (Db.outside dbcfg (beside app (q.handler cfg)) start port ctxs).after tr = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand (beside app (q.handler cfg)) ctxs w.fuel,
      ∀ j ∈ q.jobs w'.db, ∀ j' ∈ q.jobs w'.db, j.key = j'.key → j.id = j'.id := by
  have hP : Preserves (beside app (q.handler cfg)) q.KeyUnique := by
    intro c x db a db' hU hrun
    have hall : ((beside app (q.handler cfg)).txnAt c x).All q.OnTable := by
      cases x with
      | inl x => exact Txn.All.map _ (happ c x)
      | inr r => exact Txn.All.map _ (handler_all q (P := q.OnTable) (fun _ h _ => h) cfg r)
    exact Txn.All.unique q.table (i := byKey) (by simp [table]) rfl hall db a db' hU hrun
  intro w hw w' hw'
  exact keyUnique_jobs (Db.invariant dbcfg port hstart hP hrun w hw w' hw')

theorem keyUnique_empty (schema : Schema) : q.KeyUnique (Db.empty schema) := by
  intro x hx
  simp [rows_empty] at hx

/-! ## The lease a claim writes, and the one a counted finish ends -/

theorem claimed_key (cfg : Config) (now : Int64) (j : Job W) : (cfg.claimed now j).key = j.key := by
  unfold Config.claimed; split <;> rfl

theorem finished_lease (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    (cfg.finished now j v).lease = j.lease + 1 := by
  unfold Config.finished; split <;> (try split) <;> (try split) <;> rfl

theorem lease_succ_ne (lease : Int64) : lease + 1 ≠ lease := by simp

/-- After an update that wrote, the jobs of its id are the job written. -/
theorem update_wrote {j : Job W} {db db' : Db} (h : (q.rows.update j).run db = .ok (true, db')) :
    ∀ j₁ ∈ q.jobs db', j₁.id = j.id → j₁ = j := by
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  obtain ⟨-, hr⟩ := Op.apply_ok _ ha
  change true = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).1 at hr
  simp only [Op.onRows] at hr hrows
  split at hr
  · cases hr
  · next hc =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrows
    intro j₁ hj₁ hid
    obtain ⟨y, hy, hyj⟩ := mem_jobs.mp hj₁
    rw [hrows] at hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    split at hyj
    · exact (Option.some.inj ((q.ofRow_toRow j).symm.trans hyj)).symm
    · next hk => exact absurd ((hasKey_iff hyj).mpr hid) (by rw [keyOf_toRow] at hk; exact hk)

/-- In a table with one job per key, an update of a job it holds, under that job's key, writes. -/
theorem update_writes {j j₀ : Job W} {db : Db} (hU : q.KeyUnique db) (hj₀ : j₀ ∈ q.jobs db)
    (hid : j.id = j₀.id) (hkey : j.key = j₀.key) {b : Bool} {db' : Db}
    (h : (q.rows.update j).run db = .ok (b, db')) : b = true := by
  obtain ⟨-, hr⟩ := Op.apply_ok _ (Txn.run_single h)
  change b = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).1 at hr
  obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj₀
  simp only [Op.onRows] at hr
  split at hr
  · next hc =>
    exfalso
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hc | hc
    · have := List.any_eq_false.mp hc x hx
      rw [keyOf_toRow, (hasKey_iff hxj).mpr hid.symm] at this
      exact this rfl
    · simp only [Table.clashes, table, List.any_cons, List.any_nil, byKey, byDue, Bool.true_and,
        Bool.false_and, Bool.or_false, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq] at hc
      obtain ⟨r, hr', hne, hp⟩ := hc
      apply hne
      have hpx : byKey.project x = byKey.project (q.toRow j) := by
        simp only [Index.project, byKey, List.map_cons, List.map_nil, ofRow_key hxj,
          ofRow_key (q.ofRow_toRow j), hkey]
      have := hU r hr' x hx (hp.trans hpx.symm)
      exact this.trans ((keyOf_of_ofRow hxj).trans (hid ▸ (keyOf_toRow j).symm))
  · exact hr

/-- **A claim writes the lease.** In a table with one job per key, after a claim at `now` that
answers a job, that job is due `lease_ms` after `now` (in `Int64`, as the row holds it), its
lease is counted once more, and every job of its id in the table after is that job. -/
theorem claim_leases (cfg : Config) {id now : Int64} {db : Db} {j' : Job W} {db' : Db}
    (hU : q.KeyUnique db) (h : (q.claim cfg id now).run db = .ok (some j', db')) :
    j'.due_ms = now + Int64.ofNat cfg.lease_ms ∧ (∃ j ∈ q.jobs db, j.id = id ∧ j'.lease = j.lease + 1) ∧
      ∀ j₁ ∈ q.jobs db', j₁.id = id → j₁ = j' := by
  simp only [claim, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => simp at h₂
  | some j =>
    obtain ⟨hj, hid⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · obtain ⟨b, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
      simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
      obtain ⟨h₄, rfl⟩ := h₄
      split at h₄
      · next hp =>
        obtain rfl := Option.some.inj h₄
        obtain rfl := update_writes hU hj (claimed_id cfg now j) (claimed_key cfg now j) h₃
        refine ⟨(claimed_pending hp).2.2, ⟨j, hj, hid, ?_⟩, fun j₁ hj₁ hid₁ =>
          update_wrote h₃ j₁ hj₁ (by rw [claimed_id, hid₁, hid])⟩
        unfold Config.claimed; split <;> rfl
      · cases h₄
    · simp at h₂

/-- **A leased job is not given to another.** In a table with one job per key, after a claim at
`now` that answers a job, a claim of that job at a time before `now + lease_ms`, the time the
row holds, changes nothing and answers no job. -/
theorem claim_held (cfg cfg' : Config) {id now later : Int64} {db : Db} {j' : Job W} {db' : Db}
    {out : Option (Job W)} {db'' : Db} (hU : q.KeyUnique db)
    (h : (q.claim cfg id now).run db = .ok (some j', db'))
    (hlater : later < now + Int64.ofNat cfg.lease_ms)
    (h' : (q.claim cfg' id later).run db' = .ok (out, db'')) : db'' = db' ∧ out = none := by
  obtain ⟨hdue, -, hall⟩ := claim_leases cfg hU h
  refine claim_stale cfg' (fun j₁ hj₁ hid => .inr ?_) h'
  rw [hall j₁ hj₁ hid, hdue]
  exact hlater

/-- **A counted finish ends the lease.** After a finish that counted, every job of its id has
the next lease. -/
theorem finish_counted (cfg : Config) {id lease now : Int64} {v : Verdict} {db db' : Db}
    (h : (q.finish cfg id lease now v).run db = .ok (true, db')) :
    ∀ j ∈ q.jobs db', j.id = id → j.lease = lease + 1 := by
  simp only [finish, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => simp at h₂
  | some j =>
    obtain ⟨-, hid⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · next hc =>
      intro j₁ hj₁ hid₁
      rw [update_wrote h₂ j₁ hj₁ (by rw [finished_id, hid₁, hid]), finished_lease, hc.2]
    · simp at h₂

/-- **A counted success of a schedule moves the job to its next run.** After a finish that
counted, the job is at the next run of the one it was at when the answer is `ok`, the job runs
again, and `runs` has not reached `Int64.maxValue`; and at the same run otherwise. -/
theorem finish_run (cfg : Config) {id lease now : Int64} {v : Verdict} {db db' : Db}
    (h : (q.finish cfg id lease now v).run db = .ok (true, db')) :
    ∀ j' ∈ q.jobs db', j'.id = id → ∃ j ∈ q.jobs db, j.id = id ∧
      j'.run = if v = .ok ∧ 0 < j.every_ms ∧ j.runs < Int64.maxValue then j.run.next else j.run := by
  simp only [finish, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => simp at h₂
  | some j =>
    obtain ⟨hj, hid⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · intro j₁ hj₁ hid₁
      rw [update_wrote h₂ j₁ hj₁ (by rw [finished_id, hid₁, hid])]
      exact ⟨j, hj, hid, finished_run cfg now j v⟩
    · simp at h₂

/-- **An answer counts once.** After a finish that counted, a finish of the same attempt
changes nothing and is not counted. -/
theorem finish_once (cfg cfg' : Config) {id lease now now' : Int64} {v v' : Verdict} {db db' : Db}
    {b : Bool} {db'' : Db} (h : (q.finish cfg id lease now v).run db = .ok (true, db'))
    (h' : (q.finish cfg' id lease now' v').run db' = .ok (b, db'')) : db'' = db' ∧ b = false :=
  finish_stale cfg' (fun j hj hid => by rw [finish_counted cfg h j hj hid]; exact lease_succ_ne lease) h'


/-! ## Transactions that only add jobs

An application's transaction usually touches the jobs table in one way: it adds jobs, through
`enqueue`. `Adds enq` says so of an operation: it is on another table, reads the jobs table, or
inserts a job `enq` admits. A transaction all of whose operations add (`Txn.All (q.Adds enq)`)
keeps the table (`keeps_of_adds`), is on the table when it touches its name (`onTable_of_adds`),
and keeps every property of each job that `enq` gives (`fixed_of_adds`). -/

variable (q)

/-- The operation is on another table, reads the jobs table, or inserts a job `enq` admits. -/
def Adds (enq : Job W → Prop) (o : Op) : Prop :=
  o.table.name ≠ q.name ∨ (o.table = q.table ∧ o.writes = false) ∨ ∃ j, enq j ∧ o = .insert q.table (q.toRow j)

/-- Every job of the table has the property `P`. -/
def Fixed (P : Job W → Prop) (db : Db) : Prop := ∀ j ∈ q.jobs db, P j

variable {q}

theorem adds_rows {enq : Job W → Prop} {o : Op} (ho : q.Adds enq o) {db : Db} {r : o.Ret} {db' : Db}
    (h : o.apply db = .ok (r, db')) :
    db'.rows q.name = db.rows q.name ∨ ∃ j, enq j ∧ o = .insert q.table (q.toRow j) := by
  rcases ho with hn | ⟨-, hw⟩ | hins
  · left
    rw [Op.rows_apply o h]
    split
    · next hc => exact absurd hc.2.symm hn
    · rfl
  · left
    rw [Op.rows_apply o h]
    simp [hw]
  · exact .inr hins

theorem insert_run {j : Job W} {db : Db} {r : (Op.insert q.table (q.toRow j)).Ret} {db' : Db}
    (h : (Op.insert q.table (q.toRow j)).apply db = .ok (r, db')) : (q.rows.insert j).run db = .ok (r, db') :=
  (Txn.run_op_ok _ h).trans rfl

theorem keeps_of_adds {enq : Job W → Prop} {α : Type} {t : Txn α} (ht : t.All (q.Adds enq)) : q.Keeps t := by
  intro db₀ a db' hF h
  refine ht.keeps (I := fun db => q.Functional db ∧ ∀ run w, q.Has db₀ run w → q.Has db run w)
    (fun o ho db r db' ⟨hF, hk⟩ ha => ?_) db₀ a db' ⟨hF, fun _ _ h => h⟩ h
  rcases adds_rows ho ha with hsame | ⟨j, -, rfl⟩
  · have : q.jobs db' = q.jobs db := by unfold jobs; rw [hsame]
    obtain ⟨hF', hk'⟩ := keeps_of_eq this hF
    exact ⟨hF', fun id w hh => hk' id w (hk id w hh)⟩
  · obtain ⟨hF', hk'⟩ := insert_keeps j db r db' hF (insert_run ha)
    exact ⟨hF', fun id w hh => hk' id w (hk id w hh)⟩

theorem onTable_of_adds {enq : Job W → Prop} {α : Type} {t : Txn α} (ht : t.All (q.Adds enq)) :
    t.All q.OnTable :=
  ht.mono fun o ho hn => by
    rcases ho with hn' | ⟨ht, -⟩ | ⟨j, -, rfl⟩
    · exact absurd hn hn'
    · exact ht
    · rfl

theorem fixed_insert {P : Job W → Prop} {j : Job W} (hj : P j) {db : Db} {b : Bool} {db' : Db}
    (hP : q.Fixed P db) (h : (q.rows.insert j).run db = .ok (b, db')) : q.Fixed P db' := by
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.insert q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  intro j' hj'
  obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj'
  rw [hrows] at hx
  rcases Op.insert_rows q.table (q.toRow j) (db.rows q.name) with hsame | ⟨hperm, -⟩
  · rw [hsame] at hx; exact hP j' (mem_jobs.mpr ⟨x, hx, hxj⟩)
  · rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with rfl | hx
    · obtain rfl := Option.some.inj ((q.ofRow_toRow j).symm.trans hxj); exact hj
    · exact hP j' (mem_jobs.mpr ⟨x, hx, hxj⟩)

theorem fixed_of_adds {enq P : Job W → Prop} (henq : ∀ j, enq j → P j) {α : Type} {t : Txn α}
    (ht : t.All (q.Adds enq)) : ∀ db a db', q.Fixed P db → t.run db = .ok (a, db') → q.Fixed P db' :=
  ht.keeps fun o ho db r db' hP ha => by
    rcases adds_rows ho ha with hsame | ⟨j, hj, rfl⟩
    · intro j' hj'; unfold jobs at hj'; rw [hsame] at hj'; exact hP j' hj'
    · exact fixed_insert (henq j hj) hP (insert_run ha)

/-- A property that no claim, finish or cancel changes. -/
def Stable (P : Job W → Prop) : Prop := ∀ j j' : Job W, j.Same j' → P j → P j'

theorem fixed_update {P : Job W → Prop} (j : Job W) {db : Db} {b : Bool} {db' : Db}
    (hP : q.Fixed P db) (hj : P j) (h : (q.rows.update j).run db = .ok (b, db')) : q.Fixed P db' := by
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  intro j' hj'
  obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj'
  rw [hrows] at hx
  rcases Op.update_rows q.table (q.toRow j) (db.rows q.name) with hsame | hmap
  · rw [hsame] at hx; exact hP j' (mem_jobs.mpr ⟨x, hx, hxj⟩)
  · rw [hmap] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split at hxj
    · obtain rfl := Option.some.inj ((q.ofRow_toRow j).symm.trans hxj); exact hj
    · exact hP j' (mem_jobs.mpr ⟨y, hy, hxj⟩)

theorem stable_claimed {P : Job W → Prop} (hs : Stable P) (cfg : Config) (now : Int64) {j : Job W}
    (hj : P j) : P (cfg.claimed now j) :=
  hs j _ (claimed_same cfg now j) hj

theorem finish_fixed {P : Job W → Prop} (hs : Stable P) (cfg : Config) {id lease now : Int64}
    {v : Verdict} {db : Db} {b : Bool} {db' : Db} (hP : q.Fixed P db)
    (h : (q.finish cfg id lease now v).run db = .ok (b, db')) : q.Fixed P db' := by
  simp only [finish, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none => simp at h₂; exact h₂.2 ▸ hP
  | some j =>
    obtain ⟨hj, -⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · refine fixed_update _ hP ?_ h₂
      exact hs j _ (finished_same cfg now j v) (hP j hj)
    · simp at h₂; exact h₂.2 ▸ hP

theorem finishAll_fixed {P : Job W → Prop} (hs : Stable P) (cfg : Config) {now : Int64} :
    ∀ {os : List Outcome} {db : Db} {out : List Bool} {db' : Db}, q.Fixed P db →
      (q.finishAll cfg now os).run db = .ok (out, db') → q.Fixed P db'
  | [], db, out, db', hP, h => by
    simp only [finishAll, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hP
  | o :: os, db, out, db', hP, h => by
    obtain ⟨b, db₁, rest, h₁, h₂, -⟩ := finishAll_cons h
    exact finishAll_fixed hs cfg (finish_fixed hs cfg hP h₁) h₂

/-- Every transaction of the worker keeps every stable property of each job. -/
theorem handler_fixed {P : Job W → Prop} (hs : Stable P) (cfg : Config) (r : Req) :
    ∀ db a db', q.Fixed P db → (q.handler cfg r).run db = .ok (a, db') → q.Fixed P db' := by
  intro db a db' hP h
  cases r with
  | due now limit => exact (Query.run_txn_ok _).mp h |>.2 ▸ hP
  | claim id now =>
    obtain ⟨out, h, -⟩ := run_map _ _ h
    simp only [claim, Txn.bind_eq] at h
    obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
    obtain ⟨rfl, hr⟩ := get_mem h₁
    cases r with
    | none => simp at h₂; exact h₂.2 ▸ hP
    | some j =>
      obtain ⟨hj, -⟩ := hr j rfl
      simp only at h₂
      split at h₂
      · obtain ⟨b, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
        simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
        exact h₄.2 ▸ fixed_update _ hP (stable_claimed hs cfg now (hP j hj)) h₃
      · simp at h₂; exact h₂.2 ▸ hP
  | finish now os =>
    obtain ⟨out, h, -⟩ := run_map _ _ h
    exact finishAll_fixed hs cfg hP h

/-- A transaction keeps a property every job of the table has. -/
def KeepsFixed (q : Queue W) (P : Job W → Prop) {α : Type} (t : Txn α) : Prop :=
  ∀ db a db', q.Fixed P db → t.run db = .ok (a, db') → q.Fixed P db'

theorem KeepsFixed.of_reads {P : Job W → Prop} {α : Type} {t : Txn α} (ht : t.Reads) :
    q.KeepsFixed P t :=
  fun _ _ _ hP h => (ht.run h) ▸ hP

theorem KeepsFixed.bind {P : Job W → Prop} {α β : Type} {t : Txn α} {f : α → Txn β}
    (ht : q.KeepsFixed P t) (hf : ∀ a, q.KeepsFixed P (f a)) : q.KeepsFixed P (t >>= f) := by
  intro db b db' hP h
  obtain ⟨a, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  exact hf a db₁ b db' (ht db a db₁ hP h₁) h₂

theorem KeepsFixed.map {P : Job W → Prop} {α β : Type} (f : α → β) {t : Txn α}
    (ht : q.KeepsFixed P t) : q.KeepsFixed P (f <$> t) := by
  intro db b db' hP h
  obtain ⟨a, h, -⟩ := run_map f t h
  exact ht db a db' hP h

theorem cancel_fixed {P : Job W → Prop} (hs : Stable P) (key : String) :
    q.KeepsFixed P (q.cancel key) := by
  intro db b db' hP h
  simp only [cancel, Txn.bind_eq] at h
  obtain ⟨js, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hjs⟩ := lookup_mem h₁
  cases js with
  | nil => simp at h₂; exact h₂.2 ▸ hP
  | cons j _ =>
    simp only at h₂
    split at h₂
    · exact fixed_update _ hP
        (hs j { j with status := .cancelled, lease := j.lease + 1 }
          ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
          (hP j (hjs j List.mem_cons_self))) h₂
    · simp at h₂; exact h₂.2 ▸ hP

/-- Enqueuing keeps a property the job enqueued has. -/
theorem enqueue_fixed {P : Job W → Prop} (id : Int64) (key : String) (work : W) (due every : Int64)
    (created : Int64 := 0)
    (hj : P { id, key, work, due_ms := due, status := .pending, attempts := 0, lease := 0,
              every_ms := every, created_at_ms := created }) :
    q.KeepsFixed P (q.enqueue id key work due every created) := by
  unfold enqueue
  dsimp only
  split
  · refine KeepsFixed.bind (fun _ _ _ hP h => fixed_insert hj hP h) fun b => ?_
    cases b
    · refine KeepsFixed.bind (KeepsFixed.of_reads (TableOf.lookup_reads _ _ _ _)) fun js => ?_
      cases js with
      | nil => exact fun _ _ _ _ h => by simp at h
      | cons j _ => exact fun _ _ _ hP h => by simp at h; exact h.2 ▸ hP
    · exact fun _ _ _ hP h => by simp at h; exact h.2 ▸ hP
  · exact fun _ _ _ _ h => by simp at h

/-- The job runs once. -/
def Once (j : Job W) : Prop := j.every_ms = 0

theorem once_stable : Stable (Once (W := W)) := fun _ _ ⟨_, _, _, he, _⟩ h => he.trans h

theorem decode_any {α : Type} (t : TableOf α) (P : Op → Prop) (r : Row) : (t.decode r).All P := by
  unfold TableOf.decode; split
  · exact .pure _
  · exact .abort _

/-- The operations of another table leave the jobs table alone. -/
theorem get_other {α : Type} (t : TableOf α) (hn : t.table.name ≠ q.name) (enq : Job W → Prop)
    (key : Row) : (t.get key).All (q.Adds enq) :=
  Txn.All.bind (Txn.All.single (.inl hn)) fun r => by
    cases r with
    | some x => exact Txn.All.bind (decode_any t _ x) fun _ => .pure _
    | none => exact .pure _

theorem insert_other {α : Type} (t : TableOf α) (hn : t.table.name ≠ q.name) (enq : Job W → Prop)
    (a : α) : (t.insert a).All (q.Adds enq) := Txn.All.single (.inl hn)

theorem update_other {α : Type} (t : TableOf α) (hn : t.table.name ≠ q.name) (enq : Job W → Prop)
    (a : α) : (t.update a).All (q.Adds enq) := Txn.All.single (.inl hn)

/-- `enqueue` adds the job it builds, whatever id it is given. -/
theorem enqueue_adds {enq : Job W → Prop} (id : Int64) (key : String) (work : W) (due every : Int64)
    (created : Int64 := 0)
    (henq : ∀ id, enq { id, key, work, due_ms := due, status := .pending, attempts := 0, lease := 0,
                        every_ms := every, created_at_ms := created }) :
    (q.enqueue id key work due every created).All (q.Adds enq) := by
  unfold enqueue
  dsimp only
  split
  · have hdecode : ∀ r, (q.rows.decode r).All (q.Adds enq) := fun r => by
      unfold TableOf.decode; split
      · exact .pure _
      · exact .abort _
    refine Txn.All.bind (Txn.All.single (.inr (.inr ⟨_, henq id, rfl⟩))) fun b => ?_
    cases b
    · refine Txn.All.bind (Txn.All.bind (Txn.All.single (.inr (.inl ⟨rfl, rfl⟩))) fun rows =>
        Txn.All.mapM _ hdecode rows) fun js => ?_
      cases js with
      | cons j _ => exact .pure _
      | nil => exact .abort _
    · exact .pure _
  · exact .abort _

/-! ## The column `runs`, added to a table made before it -/

theorem jobs_addRuns (name : String) (db : Db) :
    q.jobs ((q.addRuns name).apply db) = q.jobsBeforeRuns db := by
  unfold jobs jobsBeforeRuns
  rw [show q.name = q.tableBeforeRuns.name from rfl, addRuns, Migration.rows_addColumn,
    List.filterMap_map]
  rfl

/-- **Adding `runs` keeps what holds of the jobs**, `Fixed` and `Functional` among them. -/
theorem addRuns_keeps (I : List (Job W) → Prop) (name : String) :
    (q.addRuns name).Keeps (fun db => I (q.jobsBeforeRuns db)) (fun db => I (q.jobs db)) := by
  intro db hb
  rw [jobs_addRuns]
  exact hb

theorem wp_enqueue_fixed {P : Job W → Prop} (id : Int64) (key : String) (work : W)
    (due every : Int64) {created : Int64}
    (hj : P { id, key, work, due_ms := due, status := .pending, attempts := 0, lease := 0,
              every_ms := every, created_at_ms := created })
    {db : Db} (hP : q.Fixed P db) :
    (q.enqueue id key work due every created).wp (fun _ db' => q.Fixed P db') db :=
  (Txn.wp_iff _ _ db).mpr fun _ _ hrun => q.enqueue_fixed id key work due every created hj db _ _ hP hrun

theorem wp_enqueue_other_table (id : Int64) (key : String) (work : W) (due every : Int64)
    {name : String} (hn : q.name ≠ name) {created : Int64} (db : Db) :
    (q.enqueue id key work due every created).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (q.enqueue_all (P := fun o => o.writes = true → o.table.name ≠ name)
    (fun o ho _ => by rw [ho]; exact hn) id key work due every created) db

theorem wp_cancel_other_table (key : String) {name : String} (hn : q.name ≠ name) (db : Db) :
    (q.cancel key).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (q.cancel_all (P := fun o => o.writes = true → o.table.name ≠ name)
    (fun o ho _ => by rw [ho]; exact hn) key) db

theorem wp_handler_other_table (cfg : Config) (r : Req) {name : String} (hn : q.name ≠ name)
    (db : Db) :
    (q.handler cfg r).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (q.handler_all (P := fun o => o.writes = true → o.table.name ≠ name)
    (fun o ho _ => by rw [ho]; exact hn) cfg r) db

/-! ## Multi-worker lease uniqueness

Every committed claim on a job strictly increments its `lease` counter, and every transaction of
the worker (`Queue.handler`) or an application that only adds jobs with `lease = 0` keeps every
job's lease non-decreasing. Below `2 ^ 63` lease increments in a run, no two committed claim
replies in any `Db.outside` run ever carry the same `(job.id, lease)`. -/

/-- Upper bound on how many lease increments a request can perform. -/
def reqBumps {Q : Type} : Q ⊕ Req → Nat
  | .inl _ => 0
  | .inr (.due _ _) => 0
  | .inr (.claim _ _) => 1
  | .inr (.finish _ os) => os.length

/-- Upper bound on lease increments contributed by one trace item of a run. -/
def eventBumps {In Out Q A : Type} (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W)) : Out ⊕ In → Nat
  | .inl out => match port.call out with
    | some c => reqBumps c.request
    | none => 0
  | .inr _ => 0

/-- Total lease increments budgeted by all store calls sent in `tr`. -/
def totalBumps {In Out Q A : Type} (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W))
    (tr : List (Out ⊕ In)) : Nat :=
  (tr.map (eventBumps port)).sum

/-- The `(job.id, lease)` pairs delivered by committed claim replies in `tr`. -/
def claimedReplies {In Out Q A : Type} (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W))
    (tr : List (Out ⊕ In)) : List (Int64 × Int64) :=
  tr.filterMap fun
    | .inr x => match port.replied x with
      | some ⟨_, .committed (.inr (.claimed (some j)))⟩ => some (j.id, j.lease)
      | _ => none
    | .inl _ => none

/-- The `(job.id, lease)` pairs of committed claims waiting to be answered in `World.done`. -/
def doneClaims {A : Type} (done : List (Nat × (A ⊕ Ans W))) : List (Int64 × Int64) :=
  done.filterMap fun
    | (_, .inr (.claimed (some j))) => some (j.id, j.lease)
    | _ => none

/-- The lease-increment budget of all calls still pending or lost in a world. -/
def worldBudget {Q A : Type} (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Nat :=
  (w.pending.map (reqBumps ·.request)).sum + (w.lost.map (reqBumps ·.request)).sum

private theorem int64_toInt_add_one {x : Int64} (hlo : 0 ≤ x.toInt) (hhi : x.toInt + 1 < 2 ^ 63) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_add, h1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Every job in `db` has a non-negative lease bounded by `B`. -/
def LeaseBound (q : Queue W) (B : Nat) (db : Db) : Prop :=
  ∀ j ∈ q.jobs db, 0 ≤ j.lease.toInt ∧ j.lease.toInt ≤ B

/-- Every job present in `db` remains in `db'` with a non-decreasing lease. -/
def LeaseMono (q : Queue W) (db db' : Db) : Prop :=
  ∀ j ∈ q.jobs db, ∃ j' ∈ q.jobs db', j'.id = j.id ∧ j.lease.toInt ≤ j'.lease.toInt

private theorem leaseMono_refl (db : Db) : q.LeaseMono db db :=
  fun j hj => ⟨j, hj, rfl, Int.le_refl _⟩

private theorem leaseMono_trans {db₁ db₂ db₃ : Db} (h₁ : q.LeaseMono db₁ db₂)
    (h₂ : q.LeaseMono db₂ db₃) : q.LeaseMono db₁ db₃ := by
  intro j hj
  obtain ⟨j₁, hj₁, hid₁, hle₁⟩ := h₁ j hj
  obtain ⟨j₂, hj₂, hid₂, hle₂⟩ := h₂ j₁ hj₁
  exact ⟨j₂, hj₂, hid₂.trans hid₁, Int.le_trans hle₁ hle₂⟩

private theorem lease_insert {j : Job W} {B : Nat} (hj : j.lease = 0) {db : Db} {b : Bool} {db' : Db}
    (hB : q.LeaseBound B db) (h : (q.rows.insert j).run db = .ok (b, db')) :
    q.LeaseBound B db' ∧ q.LeaseMono db db' := by
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.insert q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  rcases Op.insert_rows q.table (q.toRow j) (db.rows q.name) with hsame | ⟨hperm, -⟩
  · have heq : q.jobs db' = q.jobs db := by unfold jobs; rw [hrows, hsame]
    exact ⟨fun j' hj' => hB j' (heq ▸ hj'), fun j₀ hj₀ => ⟨j₀, heq ▸ hj₀, rfl, Int.le_refl _⟩⟩
  · constructor
    · intro j' hj'
      obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj'
      rw [hrows] at hx
      rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with rfl | hx
      · obtain rfl := Option.some.inj ((q.ofRow_toRow j).symm.trans hxj)
        rw [hj]; exact ⟨by decide, by simp⟩
      · exact hB j' (mem_jobs.mpr ⟨x, hx, hxj⟩)
    · intro j₀ hj₀
      obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj₀
      exact ⟨j₀, mem_jobs.mpr ⟨x, by rw [hrows]; exact hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx), hxj⟩,
        rfl, Int.le_refl _⟩

private theorem lease_adds {α : Type} {t : Txn α} {B : Nat}
    (ht : t.All (q.Adds fun j => j.lease = 0)) {db : Db} {a : α} {db' : Db}
    (hB : q.LeaseBound B db) (h : t.run db = .ok (a, db')) :
    q.LeaseBound B db' ∧ q.LeaseMono db db' := by
  refine ht.keeps (I := fun d => q.LeaseBound B d ∧ q.LeaseMono db d)
    (fun o ho d r d' ⟨hBd, hMd⟩ ha => ?_) db a db' ⟨hB, leaseMono_refl db⟩ h
  rcases adds_rows ho ha with hsame | ⟨j, hj, rfl⟩
  · have heq : q.jobs d' = q.jobs d := by unfold jobs; rw [hsame]
    exact ⟨fun j' hj' => hBd j' (heq ▸ hj'), fun j₀ hj₀ => by
      obtain ⟨j₁, hj₁, hid, hle⟩ := hMd j₀ hj₀; exact ⟨j₁, heq ▸ hj₁, hid, hle⟩⟩
  · obtain ⟨hBd', hstep⟩ := lease_insert hj hBd (insert_run ha)
    exact ⟨hBd', leaseMono_trans hMd hstep⟩

private theorem lease_update_inc {j j₀ : Job W} {B : Nat} (hj₀ : j₀ ∈ q.jobs db)
    (hid : j.id = j₀.id) (hlease : j.lease = j₀.lease + 1)
    (hF : q.Functional db) (hB : q.LeaseBound B db) (hfit : B + 1 < 2 ^ 63)
    {b : Bool} {db' : Db} (h : (q.rows.update j).run db = .ok (b, db')) :
    q.LeaseBound (B + 1) db' ∧ q.LeaseMono db db' := by
  have ha := Txn.run_single h
  have hrows := rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  change db'.rows q.name = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
  have hkey := keyOf_toRow (q := q) j
  have ⟨hlo₀, hhi₀⟩ := hB j₀ hj₀
  have hj_toInt : j.lease.toInt = j₀.lease.toInt + 1 := by
    rw [hlease]; exact int64_toInt_add_one hlo₀ (by omega)
  rcases Op.update_rows q.table (q.toRow j) (db.rows q.name) with hsame | hmap
  · have heq : q.jobs db' = q.jobs db := by unfold jobs; rw [hrows, hsame]
    refine ⟨fun j' hj' => ?_, fun j₁ hj₁ => ⟨j₁, heq ▸ hj₁, rfl, Int.le_refl _⟩⟩
    have ⟨hl, hh⟩ := hB j' (heq ▸ hj'); exact ⟨hl, by omega⟩
  · rw [hkey] at hmap
    constructor
    · intro j' hj'
      obtain ⟨y, hy, hyj⟩ := mem_jobs.mp hj'
      rw [hrows, hmap] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      split at hyj
      · obtain rfl := Option.some.inj ((q.ofRow_toRow j).symm.trans hyj)
        exact ⟨by omega, by omega⟩
      · have ⟨hl, hh⟩ := hB j' (mem_jobs.mpr ⟨x, hx, hyj⟩)
        exact ⟨hl, by omega⟩
    · intro j₁ hj₁
      obtain ⟨x, hx, hxj⟩ := mem_jobs.mp hj₁
      by_cases hk : q.table.hasKey [.int j.id] x = true
      · have hid₁ : j₁.id = j₀.id := ((hasKey_iff hxj).mp hk).trans hid
        obtain rfl := hF j₁ hj₁ j₀ hj₀ hid₁
        refine ⟨j, mem_jobs.mpr ⟨q.toRow j, ?_, q.ofRow_toRow j⟩, hid, by omega⟩
        rw [hrows, hmap]
        exact List.mem_map.mpr ⟨x, hx, by simp [hk]⟩
      · refine ⟨j₁, mem_jobs.mpr ⟨x, ?_, hxj⟩, rfl, Int.le_refl _⟩
        rw [hrows, hmap]
        exact List.mem_map.mpr ⟨x, hx, by simp [hk]⟩

private theorem lease_claim (cfg : Config) {id now : Int64} {B : Nat} {db : Db}
    {out : Option (Job W)} {db' : Db} (hF : q.Functional db) (hB : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63) (h : (q.claim cfg id now).run db = .ok (out, db')) :
    q.LeaseBound (B + 1) db' ∧ q.LeaseMono db db' := by
  simp only [claim, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none =>
    simp at h₂; obtain ⟨-, rfl⟩ := h₂
    exact ⟨fun j hj => ⟨(hB j hj).1, by have := (hB j hj).2; omega⟩, leaseMono_refl _⟩
  | some j =>
    obtain ⟨hj, -⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · obtain ⟨b, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
      simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
      obtain ⟨-, rfl⟩ := h₄
      have hlease : (cfg.claimed now j).lease = j.lease + 1 := by unfold Config.claimed; split <;> rfl
      exact lease_update_inc hj (claimed_id cfg now j) hlease hF hB hfit h₃
    · simp at h₂; obtain ⟨-, rfl⟩ := h₂
      exact ⟨fun j hj => ⟨(hB j hj).1, by have := (hB j hj).2; omega⟩, leaseMono_refl _⟩

private theorem lease_finish (cfg : Config) {id lease now : Int64} {v : Verdict} {B : Nat}
    {db : Db} {b : Bool} {db' : Db} (hF : q.Functional db) (hB : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63) (h : (q.finish cfg id lease now v).run db = .ok (b, db')) :
    q.LeaseBound (B + 1) db' ∧ q.LeaseMono db db' := by
  simp only [finish, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨rfl, hr⟩ := get_mem h₁
  cases r with
  | none =>
    simp at h₂; obtain ⟨-, rfl⟩ := h₂
    exact ⟨fun j hj => ⟨(hB j hj).1, by have := (hB j hj).2; omega⟩, leaseMono_refl _⟩
  | some j =>
    obtain ⟨hj, -⟩ := hr j rfl
    simp only at h₂
    split at h₂
    · exact lease_update_inc hj (finished_id cfg now j v) (finished_lease cfg now j v) hF hB hfit h₂
    · simp at h₂; obtain ⟨-, rfl⟩ := h₂
      exact ⟨fun j hj => ⟨(hB j hj).1, by have := (hB j hj).2; omega⟩, leaseMono_refl _⟩

private theorem lease_finishAll (cfg : Config) {now : Int64} :
    ∀ (os : List Outcome) {B : Nat} {db : Db} {out : List Bool} {db' : Db},
      q.Functional db → q.LeaseBound B db → B + os.length < 2 ^ 63 →
      (q.finishAll cfg now os).run db = .ok (out, db') →
      q.LeaseBound (B + os.length) db' ∧ q.LeaseMono db db'
  | [], B, db, out, db', _, hB, _, h => by
    simp only [finishAll, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨by simpa using hB, leaseMono_refl db⟩
  | o :: os, B, db, out, db', hF, hB, hfit, h => by
    obtain ⟨b, db₁, rest, h₁, h₂, -⟩ := finishAll_cons h
    have hF₁ := (finish_keeps cfg o.id o.lease now o.verdict db b db₁ hF h₁).1
    obtain ⟨hB₁, hM₁⟩ := lease_finish cfg hF hB (by simp at hfit; omega) h₁
    obtain ⟨hB₂, hM₂⟩ := lease_finishAll cfg os hF₁ hB₁ (by simp at hfit; omega) h₂
    exact ⟨fun j hj => by have := hB₂ j hj; simp; omega, leaseMono_trans hM₁ hM₂⟩

private theorem list_sum_erase {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) :
    ∀ {l : List α} {a : α}, a ∈ l → ((l.erase a).map f).sum + f a = (l.map f).sum
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    simp only [List.erase_cons]
    by_cases hxa : (x == a) = true
    · have heq : x = a := by simpa using hxa
      subst heq
      simp only [hxa, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hne : x ≠ a := by simpa using hxa
      simp only [hxa, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hne
      · have ih := list_sum_erase f hmem
        omega

private theorem erase_split {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ l.erase a = l₁ ++ l₂
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    simp only [List.erase_cons]
    by_cases hxa : (x == a) = true
    · have heq : x = a := by simpa using hxa
      subst heq
      exact ⟨[], xs, rfl, by simp⟩
    · have hne : x ≠ a := by simpa using hxa
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hne
      · obtain ⟨l₁, l₂, hl, he⟩ := erase_split hmem
        exact ⟨x :: l₁, l₂, by simp [hl], by simp [hxa, he]⟩

private theorem doneClaims_sub_erase {A : Type} [BEq (Nat × (A ⊕ Ans W))]
    [LawfulBEq (Nat × (A ⊕ Ans W))] {done : List (Nat × (A ⊕ Ans W))} {p : Nat × (A ⊕ Ans W)}
    (hp : p ∈ done) :
    (∀ x ∈ doneClaims (done.erase p), x ∈ doneClaims done) ∧
      ((doneClaims done).Nodup → (doneClaims (done.erase p)).Nodup) := by
  obtain ⟨l₁, l₂, hdone, herase⟩ := erase_split hp
  subst hdone
  rw [herase]
  simp only [doneClaims, List.filterMap_append, List.filterMap_cons]
  rcases p with ⟨_, _ | ans⟩
  · exact ⟨fun _ hx => hx, id⟩
  · cases ans with
    | due _ | finished _ => exact ⟨fun _ hx => hx, id⟩
    | claimed opt =>
      cases opt with
      | none => exact ⟨fun _ hx => hx, id⟩
      | some j =>
        constructor
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        · intro hnd
          rw [List.nodup_append] at hnd ⊢
          obtain ⟨h1, h2, hdisj⟩ := hnd
          rw [List.nodup_cons] at h2
          exact ⟨h1, h2.2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem _ hb)⟩

/-- World invariant for `claims_nodup`: functional and key-unique table, lease upper bound leaving
room for all calls still pending or lost, no duplicate `(job.id, lease)` across delivered and
in-flight committed claims, and every such `(job.id, lease)` is bounded by the job's current
lease in `w.db`. -/
private def ClaimsWorld {In Out Q A : Type} (q : Queue W)
    (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W)) (M₀ : Nat) (tr : List (Out ⊕ In))
    (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  q.Functional w.db ∧ q.KeyUnique w.db ∧
  (worldBudget w ≤ M₀ + totalBumps port tr ∧
    ∀ j ∈ q.jobs w.db, 0 ≤ j.lease.toInt ∧ j.lease.toInt + worldBudget w ≤ M₀ + totalBumps port tr) ∧
  (claimedReplies port tr ++ doneClaims w.done).Nodup ∧
  ∀ p ∈ claimedReplies port tr ++ doneClaims w.done,
    ∃ j ∈ q.jobs w.db, j.id = p.1 ∧ p.2.toInt ≤ j.lease.toInt

private theorem claimsWorld_effects {In Out Q A : Type} [DecidableEq Q] [DecidableEq A]
    [DecidableEq W] {app : Handler Q A}
    (happ : ∀ c x, (app.txnAt c x).All (q.Adds fun j => j.lease = 0))
    (cfg : Config) (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W))
    {ctxs : Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {M₀ : Nat} {tr : List (Out ⊕ In)}
    (hfit : M₀ + totalBumps port tr < 2 ^ 63)
    {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)} (hw : ClaimsWorld q port M₀ tr w)
    (heff : w' ∈ w.effects (beside app (q.handler cfg)) ctxs) :
    ClaimsWorld q port M₀ tr w' := by
  obtain ⟨hF, hU, ⟨hwb_le, hB⟩, hnd, hle⟩ := hw
  have hkeeps : ∀ c x, q.Keeps (app.txnAt c x) := fun c x => keeps_of_adds (happ c x)
  have honTable : ∀ c x, (app.txnAt c x).All q.OnTable := fun c x => onTable_of_adds (happ c x)
  have hPkey : Preserves (beside app (q.handler cfg)) q.KeyUnique := by
    intro c x db a db' hU' hrun
    have hall : ((beside app (q.handler cfg)).txnAt c x).All q.OnTable := by
      cases x with
      | inl x => exact Txn.All.map _ (honTable c x)
      | inr r => exact Txn.All.map _ (handler_all q (P := q.OnTable) (fun _ h _ => h) cfg r)
    exact Txn.All.unique q.table (i := byKey) (by simp [table]) rfl hall db a db' hU' hrun
  have hstep : ∀ (c : Call (Q ⊕ Req)) (x : Handler.Ctx app.ids) (a : A ⊕ Ans W) (db' : Db)
      (hbudget : reqBumps c.request ≤ worldBudget w),
      ((beside app (q.handler cfg)).txnAt x c.request).run w.db = .ok (a, db') →
      q.Functional db' ∧ q.KeyUnique db' ∧
      (worldBudget w - reqBumps c.request ≤ M₀ + totalBumps port tr ∧
        ∀ j ∈ q.jobs db', 0 ≤ j.lease.toInt ∧
          j.lease.toInt + ↑(worldBudget w - reqBumps c.request) ≤ M₀ + totalBumps port tr) ∧
      q.LeaseMono w.db db' ∧
      (∀ j', a = .inr (.claimed (some j')) →
        (∃ j ∈ q.jobs w.db, j.id = j'.id ∧ j'.lease.toInt = j.lease.toInt + 1) ∧
        (∃ j₁ ∈ q.jobs db', j₁.id = j'.id ∧ j'.lease.toInt ≤ j₁.lease.toInt)) := by
    intro c x a db' hbudget hrun
    have hF' := (keeps_beside hkeeps cfg x c.request w.db a db' hF hrun).1
    have hU' := hPkey x c.request w.db a db' hU hrun
    have hBw : q.LeaseBound (M₀ + totalBumps port tr - worldBudget w) w.db := fun j hj => by
      have ⟨h1, h2⟩ := hB j hj
      exact ⟨h1, by omega⟩
    have hfit_req : (M₀ + totalBumps port tr - worldBudget w) + reqBumps c.request < 2 ^ 63 := by
      omega
    cases hreq : c.request with
    | inl qx =>
      rw [hreq] at hbudget hrun
      obtain ⟨a₀, ha₀, rfl⟩ := run_map Sum.inl _ hrun
      obtain ⟨hB', hM⟩ := lease_adds (happ x qx) hBw ha₀
      refine ⟨hF', hU', ⟨by omega, fun j hj => ?_⟩, hM, fun _ h => by cases h⟩
      have ⟨h1, h2⟩ := hB' j hj
      simp only [reqBumps, Nat.sub_zero]
      exact ⟨h1, by omega⟩
    | inr r =>
      rw [hreq] at hbudget hrun hfit_req
      obtain ⟨a₀, ha₀, rfl⟩ := run_map Sum.inr _ hrun
      cases r with
      | due now limit =>
        have hdb_eq : db' = w.db := ((Query.run_txn_ok _).mp ha₀).2
        subst hdb_eq
        refine ⟨hF', hU', ⟨by omega, fun j hj => ?_⟩, leaseMono_refl w.db, fun j' h => ?_⟩
        · have ⟨h1, h2⟩ := hB j hj; simp only [reqBumps, Nat.sub_zero]; exact ⟨h1, h2⟩
        · simp only [Queue.handler, Query.txn_map] at ha₀
          obtain ⟨_, _, hmap⟩ := run_map _ _ ha₀
          rw [hmap] at h; cases h
      | claim id now =>
        obtain ⟨out, hout, rfl⟩ := run_map Ans.claimed _ ha₀
        obtain ⟨hB', hM⟩ := lease_claim cfg hF hBw (by simpa [reqBumps] using hfit_req) hout
        refine ⟨hF', hU', ⟨by omega, fun j hj => ?_⟩, hM, fun j' h => ?_⟩
        · have ⟨h1, h2⟩ := hB' j hj
          simp only [reqBumps] at hbudget ⊢
          exact ⟨h1, by omega⟩
        · simp only [Sum.inr.injEq, Ans.claimed.injEq] at h
          subst h
          obtain ⟨-, ⟨j, hj, hid, hlease⟩, hall⟩ := claim_leases cfg hU hout
          obtain ⟨j₁, hj₁, hid₁, -⟩ := hM j hj
          have hj₁_eq : j₁ = j' := hall j₁ hj₁ (hid₁.trans hid)
          have hj'_id : j'.id = id := hj₁_eq ▸ hid₁.trans hid
          have hj'_mem : j' ∈ q.jobs db' := hj₁_eq ▸ hj₁
          have ⟨hlo, hhi⟩ := hB j hj
          have htoInt : j'.lease.toInt = j.lease.toInt + 1 := by
            rw [hlease]
            exact int64_toInt_add_one hlo (by simp [reqBumps] at hbudget; omega)
          exact ⟨⟨j, hj, hid.trans hj'_id.symm, htoInt⟩, ⟨j', hj'_mem, rfl, Int.le_refl _⟩⟩
      | finish now os =>
        obtain ⟨out, hout, rfl⟩ := run_map Ans.finished _ ha₀
        obtain ⟨hB', hM⟩ := lease_finishAll cfg os hF hBw (by simpa [reqBumps] using hfit_req) hout
        refine ⟨hF', hU', ⟨by omega, fun j hj => ?_⟩, hM, fun _ h => by cases h⟩
        have ⟨h1, h2⟩ := hB' j hj
        simp only [reqBumps] at hbudget ⊢
        exact ⟨h1, by omega⟩
  simp only [Db.World.effects, List.mem_append, List.mem_flatMap] at heff
  rcases heff with ⟨c, hc, hrest⟩ | ⟨c, hc, hrest⟩
  · obtain ⟨x, _, hmap⟩ := List.mem_filterMap.mp hrest
    obtain ⟨⟨a, db'⟩, hopt, rfl⟩ := Option.map_eq_some_iff.mp hmap
    have hok : ((beside app (q.handler cfg)).txnAt x c.request).run w.db = .ok (a, db') := by
      cases hr : ((beside app (q.handler cfg)).txnAt x c.request).run w.db with
      | error _ => simp [hr, Except.toOption] at hopt
      | ok p => simp only [hr, Except.toOption, Option.some.injEq] at hopt; rw [hopt]
    have hsum := list_sum_erase (fun c : Call (Q ⊕ Req) => reqBumps c.request) hc
    have hwb : worldBudget { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] } =
        worldBudget w - reqBumps c.request := by
      simp only [worldBudget]; omega
    have hbudget : reqBumps c.request ≤ worldBudget w := by simp only [worldBudget]; omega
    obtain ⟨hF', hU', hB', hM, hclaim⟩ := hstep c x a db' hbudget hok
    have hdone : doneClaims (w.done ++ [(c.id, a)]) =
        doneClaims w.done ++ doneClaims [(c.id, a)] := by
      simp [doneClaims]
    refine ⟨hF', hU', by simpa only [hwb] using hB', ?_, ?_⟩
    · rw [hdone, ← List.append_assoc]
      cases ha : a with
      | inl _ => simpa [doneClaims] using hnd
      | inr ans =>
        cases ans with
        | due _ | finished _ => simpa [doneClaims] using hnd
        | claimed opt =>
          cases opt with
          | none => simpa [doneClaims] using hnd
          | some j' =>
            simp only [doneClaims, List.filterMap_cons, List.filterMap_nil]
            rw [List.nodup_append]
            refine ⟨hnd, by simp, fun p hp q' hq' heq => ?_⟩
            simp only [List.mem_singleton] at hq'
            subst hq'; subst heq
            obtain ⟨⟨j, hj, hid, hinc⟩, -⟩ := hclaim j' (by rw [ha])
            obtain ⟨j₀, hj₀, hid₀, hle₀⟩ := hle (j'.id, j'.lease) hp
            have := hF j₀ hj₀ j hj (hid₀.trans hid.symm)
            subst this
            dsimp only at hle₀
            omega
    · intro p hp
      rw [hdone, ← List.append_assoc] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨j, hj, hid, hle₀⟩ := hle p hp
        obtain ⟨j₁, hj₁, hid₁, hle₁⟩ := hM j hj
        exact ⟨j₁, hj₁, hid₁.trans hid, Int.le_trans hle₀ hle₁⟩
      · cases ha : a with
        | inl _ => simp [ha, doneClaims] at hp
        | inr ans =>
          cases ans with
          | due _ | finished _ => simp [ha, doneClaims] at hp
          | claimed opt =>
            cases opt with
            | none => simp [ha, doneClaims] at hp
            | some j' =>
              simp only [ha, doneClaims, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hp
              subst hp
              exact (hclaim j' (by rw [ha])).2
  · obtain ⟨x, _, hmap⟩ := List.mem_filterMap.mp hrest
    obtain ⟨⟨a, db'⟩, hopt, rfl⟩ := Option.map_eq_some_iff.mp hmap
    have hok : ((beside app (q.handler cfg)).txnAt x c.request).run w.db = .ok (a, db') := by
      cases hr : ((beside app (q.handler cfg)).txnAt x c.request).run w.db with
      | error _ => simp [hr, Except.toOption] at hopt
      | ok p => simp only [hr, Except.toOption, Option.some.injEq] at hopt; rw [hopt]
    have hsum := list_sum_erase (fun c : Call (Q ⊕ Req) => reqBumps c.request) hc
    have hwb : worldBudget { w with db := db', lost := w.lost.erase c } =
        worldBudget w - reqBumps c.request := by
      simp only [worldBudget]; omega
    have hbudget : reqBumps c.request ≤ worldBudget w := by simp only [worldBudget]; omega
    obtain ⟨hF', hU', hB', hM, -⟩ := hstep c x a db' hbudget hok
    refine ⟨hF', hU', by simpa only [hwb] using hB', hnd, fun p hp => ?_⟩
    obtain ⟨j, hj, hid, hle₀⟩ := hle p hp
    obtain ⟨j₁, hj₁, hid₁, hle₁⟩ := hM j hj
    exact ⟨j₁, hj₁, hid₁.trans hid, Int.le_trans hle₀ hle₁⟩

private theorem claimsWorld_expand {In Out Q A : Type} [DecidableEq Q] [DecidableEq A]
    [DecidableEq W] {app : Handler Q A}
    (happ : ∀ c x, (app.txnAt c x).All (q.Adds fun j => j.lease = 0))
    (cfg : Config) (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W))
    {ctxs : Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {M₀ : Nat} {tr : List (Out ⊕ In)}
    (hfit : M₀ + totalBumps port tr < 2 ^ 63) :
    ∀ (fuel : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
      ClaimsWorld q port M₀ tr w →
      ∀ w' ∈ w.expand (beside app (q.handler cfg)) ctxs fuel, ClaimsWorld q port M₀ tr w'
  | 0, w, hw, w', hw' => by
    simp only [Db.World.expand, List.mem_singleton] at hw'
    exact hw' ▸ hw
  | fuel + 1, w, hw, w', hw' => by
    simp only [Db.World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact hw
    · exact claimsWorld_expand happ cfg port hfit fuel v
        (claimsWorld_effects happ cfg port hfit hw hv) w' hw'

private theorem claimsWorld_answer {In Out Q A : Type} [DecidableEq Q] [DecidableEq A]
    [DecidableEq W] (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W)) {M₀ : Nat} {tr : List (Out ⊕ In)}
    {x : In} {r : Db.Reply (A ⊕ Ans W)} (hrep : port.replied x = some r)
    {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)} (hw : ClaimsWorld q port M₀ tr w)
    (hans : w' ∈ w.answer r) : ClaimsWorld q port M₀ (tr ++ [.inr x]) w' := by
  letI : BEq (A ⊕ Ans W) := instBEqOfDecidableEq
  obtain ⟨hF, hU, hB, hnd, hle⟩ := hw
  rcases r with ⟨rid, rres⟩
  have hbumps : totalBumps port (tr ++ [.inr x]) = totalBumps port tr := by
    simp [totalBumps, eventBumps]
  have hreplies_other : (∀ j, rres ≠ .committed (.inr (.claimed (some j)))) →
      claimedReplies port (tr ++ [.inr x]) = claimedReplies port tr := by
    intro hne
    simp only [claimedReplies, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hrep]
    cases rres with
    | failed _ | unknown => simp
    | committed a =>
      cases a with
      | inl _ => simp
      | inr ans =>
        cases ans with
        | due _ | finished _ => simp
        | claimed opt =>
          cases opt with
          | none => simp
          | some j => exact absurd rfl (hne j)
  cases rres with
  | committed a =>
    simp only [Db.World.answer] at hans
    split at hans
    · next hcont =>
      simp only [List.mem_singleton] at hans
      subst hans
      dsimp only [ClaimsWorld]
      have hmem : (rid, a) ∈ w.done := by simpa using hcont
      cases a with
      | inl _ =>
        have hcr := hreplies_other (fun _ h => by cases h)
        obtain ⟨hsub, hnd_done⟩ := doneClaims_sub_erase hmem
        refine ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, ?_, ?_⟩
        · rw [hcr, List.nodup_append] at *
          exact ⟨hnd.1, hnd_done hnd.2.1, fun p hp q' hq' => hnd.2.2 p hp q' (hsub q' hq')⟩
        · intro p hp
          rw [hcr] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hle p (List.mem_append_left _ hp)
          · exact hle p (List.mem_append_right _ (hsub p hp))
      | inr ans =>
        cases ans with
        | due _ | finished _ =>
          have hcr := hreplies_other (fun _ h => by cases h)
          obtain ⟨hsub, hnd_done⟩ := doneClaims_sub_erase hmem
          refine ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, ?_, ?_⟩
          · rw [hcr, List.nodup_append] at *
            exact ⟨hnd.1, hnd_done hnd.2.1, fun p hp q' hq' => hnd.2.2 p hp q' (hsub q' hq')⟩
          · intro p hp
            rw [hcr] at hp
            rcases List.mem_append.mp hp with hp | hp
            · exact hle p (List.mem_append_left _ hp)
            · exact hle p (List.mem_append_right _ (hsub p hp))
        | claimed opt =>
          cases opt with
          | none =>
            have hcr := hreplies_other (fun _ h => by cases h)
            obtain ⟨hsub, hnd_done⟩ := doneClaims_sub_erase hmem
            refine ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, ?_, ?_⟩
            · rw [hcr, List.nodup_append] at *
              exact ⟨hnd.1, hnd_done hnd.2.1, fun p hp q' hq' => hnd.2.2 p hp q' (hsub q' hq')⟩
            · intro p hp
              rw [hcr] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact hle p (List.mem_append_left _ hp)
              · exact hle p (List.mem_append_right _ (hsub p hp))
          | some j =>
            have hcr : claimedReplies port (tr ++ [.inr x]) =
                claimedReplies port tr ++ [(j.id, j.lease)] := by
              simp [claimedReplies, hrep]
            obtain ⟨l₁, l₂, hdone, herase⟩ := erase_split hmem
            have hperm : (claimedReplies port (tr ++ [.inr x]) ++
                doneClaims (w.done.erase (rid, .inr (.claimed (some j))))).Perm
                (claimedReplies port tr ++ doneClaims w.done) := by
              rw [hcr, herase, hdone]
              simp only [doneClaims, List.filterMap_append, List.filterMap_cons, List.append_assoc,
                List.cons_append, List.nil_append]
              exact List.Perm.append_left _ List.perm_middle.symm
            refine ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, hperm.nodup_iff.mpr hnd,
              fun p hp => hle p (hperm.mem_iff.mp hp)⟩
    · cases hans
  | failed _ =>
    simp only [Db.World.answer] at hans
    have hcr := hreplies_other (fun _ h => by cases h)
    split at hans
    · simp only [List.mem_singleton] at hans; subst hans
      dsimp only [ClaimsWorld]
      exact ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, by rwa [hcr], by rwa [hcr]⟩
    · cases hfind : w.pending.find? (·.id == rid) with
      | none => simp [hfind] at hans
      | some c =>
        simp only [hfind, List.mem_singleton] at hans; subst hans
        dsimp only [ClaimsWorld]
        have hc : c ∈ w.pending := List.mem_of_find?_eq_some hfind
        have hsum := list_sum_erase (fun c : Call (Q ⊕ Req) => reqBumps c.request) hc
        refine ⟨hF, hU, ⟨?_, fun j hj => ?_⟩, by rwa [hcr], by rwa [hcr]⟩
        · have h1 := hB.1; simp only [worldBudget, hbumps] at h1 ⊢; omega
        · have ⟨h1, h2⟩ := hB.2 j hj
          simp only [worldBudget, hbumps] at h2 ⊢
          exact ⟨h1, by omega⟩
  | unknown =>
    simp only [Db.World.answer] at hans
    have hcr := hreplies_other (fun _ h => by cases h)
    cases hfp : w.pending.find? (·.id == rid) with
    | some c =>
      simp only [hfp, List.mem_singleton] at hans; subst hans
      dsimp only [ClaimsWorld]
      have hc : c ∈ w.pending := List.mem_of_find?_eq_some hfp
      have hsum := list_sum_erase (fun c : Call (Q ⊕ Req) => reqBumps c.request) hc
      refine ⟨hF, hU, ⟨?_, fun j hj => ?_⟩, by rwa [hcr], by rwa [hcr]⟩
      · have h1 := hB.1
        simp only [worldBudget, hbumps, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1 ⊢
        omega
      · have ⟨h1, h2⟩ := hB.2 j hj
        simp only [worldBudget, hbumps, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h2 ⊢
        exact ⟨h1, by omega⟩
    | none =>
      cases hfd : w.done.find? (·.1 == rid) with
      | some d =>
        simp only [hfp, hfd, List.mem_singleton] at hans; subst hans
        dsimp only [ClaimsWorld]
        have hd : d ∈ w.done := List.mem_of_find?_eq_some hfd
        obtain ⟨hsub, hnd_done⟩ := doneClaims_sub_erase hd
        refine ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, ?_, ?_⟩
        · rw [hcr, List.nodup_append] at *
          exact ⟨hnd.1, hnd_done hnd.2.1, fun p hp q' hq' => hnd.2.2 p hp q' (hsub q' hq')⟩
        · intro p hp
          rw [hcr] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hle p (List.mem_append_left _ hp)
          · exact hle p (List.mem_append_right _ (hsub p hp))
      | none =>
        simp only [hfp, hfd] at hans
        split at hans
        · simp only [List.mem_singleton] at hans; subst hans
          dsimp only [ClaimsWorld]
          exact ⟨hF, hU, by simpa only [worldBudget, hbumps] using hB, by rwa [hcr], by rwa [hcr]⟩
        · cases hans

/-- **Every committed claim in a run yields a distinct `(job.id, lease)`.** Across any number of
workers sharing one jobs table through `Db.outside`, beside an application that only adds jobs
with `lease = 0`, below `2 ^ 63` total lease increments, no two committed claim replies carry the
same `(job.id, lease)`. -/
theorem claims_nodup [DecidableEq W] {Q A : Type} [DecidableEq Q] [DecidableEq A]
    {app : Handler Q A} (happ : ∀ c x, (app.txnAt c x).All (q.Adds fun j => j.lease = 0))
    (cfg : Config) {In Out : Type} (dbcfg : Db.Config)
    (port : Db.Port In Out (Q ⊕ Req) (A ⊕ Ans W)) {start : Db} (hF : q.Functional start)
    (hU : q.KeyUnique start) {M₀ : Nat}
    (hlease : ∀ j ∈ q.jobs start, 0 ≤ j.lease.toInt ∧ j.lease.toInt ≤ M₀)
    {ctxs : Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {tr : List (Out ⊕ In)}
    (hfit : M₀ + totalBumps port tr < 2 ^ 63)
    {s : Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hrun : (Db.outside dbcfg (beside app (q.handler cfg)) start port ctxs).after tr = some s) :
    (claimedReplies port tr).Nodup := by
  have hall := (Db.outside dbcfg (beside app (q.handler cfg)) start port ctxs).after_induction
    (P := fun evs st => M₀ + totalBumps port evs < 2 ^ 63 →
      ∀ w ∈ st.worlds, ∀ w' ∈ w.expand (beside app (q.handler cfg)) ctxs w.fuel,
        ClaimsWorld q port M₀ evs w')
    (fun hfit₀ w hw w' hw' => by
      simp only [Db.outside, List.mem_singleton] at hw
      subst hw
      refine claimsWorld_expand happ cfg port hfit₀ _ { db := start } ?_ w' hw'
      refine ⟨hF, hU, ⟨by simp [worldBudget], fun j hj => ?_⟩,
        by simp [claimedReplies, doneClaims], by simp [claimedReplies, doneClaims]⟩
      have ⟨h1, h2⟩ := hlease j hj
      simp only [worldBudget, totalBumps, List.map_nil, List.sum_nil, Nat.add_zero]
      exact ⟨h1, by omega⟩)
    (fun evs st item st' ih hsee hfit' => by
      have hfit_prev : M₀ + totalBumps port evs < 2 ^ 63 := by
        simp only [totalBumps, List.map_append, List.sum_append] at hfit' ⊢
        omega
      have ih := ih hfit_prev
      cases item with
      | inr x =>
        simp only [Model.Outside.see, Db.outside, Option.bind_eq_some_iff] at hsee
        obtain ⟨r, hrep, hallow⟩ := hsee
        simp only [Db.State.allow] at hallow
        split at hallow
        · cases hallow
        · simp only [Option.some.injEq] at hallow
          subst hallow
          intro w hw w' hw'
          have hw := List.mem_eraseDups.mp hw
          simp only [List.mem_flatMap] at hw
          obtain ⟨v, hv, u, hu, hans⟩ := hw
          exact claimsWorld_expand happ cfg port hfit' _ w
            (claimsWorld_answer port hrep (ih v hv u hu) hans) w' hw'
      | inl out =>
        simp only [Model.Outside.see, Db.outside, Option.some.injEq] at hsee
        subst hsee
        have hcr : claimedReplies port (evs ++ [.inl out]) = claimedReplies port evs := by
          simp [claimedReplies]
        cases hcall : port.call out with
        | none =>
          have htb : totalBumps port (evs ++ [.inl out]) = totalBumps port evs := by
            simp [totalBumps, eventBumps, hcall]
          intro w hw w' hw'
          obtain ⟨hFw, hUw, hBw, hndw, hlew⟩ := ih w hw w' hw'
          exact ⟨hFw, hUw, by simpa only [htb] using hBw, by rwa [hcr], by rwa [hcr]⟩
        | some c =>
          simp only [Db.State.observe]
          have htb : totalBumps port (evs ++ [.inl out]) =
              totalBumps port evs + reqBumps c.request := by
            simp [totalBumps, eventBumps, hcall]
          intro w hw w' hw'
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hFv, hUv, hBv, hndv, hlev⟩ := ih v hv v (expand_self v _)
          refine claimsWorld_expand happ cfg port hfit' _ (v.send dbcfg c) ?_ w' hw'
          unfold Db.World.send
          split
          · refine ⟨hFv, hUv, ⟨?_, fun j hj => ?_⟩, by rwa [hcr], by rwa [hcr]⟩
            · have h1 := hBv.1
              simp only [worldBudget, htb, List.map_append, List.sum_append, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1 ⊢
              omega
            · have ⟨h1, h2⟩ := hBv.2 j hj
              simp only [worldBudget, htb, List.map_append, List.sum_append, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h2 ⊢
              exact ⟨h1, by omega⟩
          · refine ⟨hFv, hUv, ⟨?_, fun j hj => ?_⟩, by rwa [hcr], by rwa [hcr]⟩
            · have h1 := hBv.1; simp only [worldBudget, htb] at h1 ⊢; omega
            · have ⟨h1, h2⟩ := hBv.2 j hj
              simp only [worldBudget, htb] at h2 ⊢
              exact ⟨h1, by omega⟩)
    hrun hfit
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (Db.worlds_ne_nil dbcfg port hrun)
  have hcw := hall w hw w (expand_self w _)
  exact (List.nodup_append.mp hcw.2.2.2.1).1

/-! ## Hardening proofs: saturating time arithmetic, headroom, poison-pill dead-lettering, batch isolation, and pruning -/

theorem clampMs_nonneg (n : Nat) : 0 ≤ (Config.clampMs n).toInt := by
  unfold Config.clampMs
  have hmax : Int64.maxValue.toInt.toNat = 2 ^ 63 - 1 := rfl
  rw [hmax]
  have hle : min n (2 ^ 63 - 1) ≤ 2 ^ 63 - 1 := Nat.min_le_right _ _
  change 0 ≤ (BitVec.ofNat 64 (min n (2 ^ 63 - 1))).toInt
  simp only [BitVec.toInt, BitVec.toNat_ofNat]
  split <;> omega

theorem addMsSat_ge (now delta : Int64) (h : 0 ≤ delta.toInt) :
    now.toInt ≤ (Config.addMsSat now delta).toInt := by
  unfold Config.addMsSat
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
  have hnow_lt := now.toInt_lt
  have hnow_ge := now.le_toInt
  split
  · omega
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int.not_lt] at hcond
    have hsum_le : now.toInt + delta.toInt ≤ 2 ^ 63 - 1 := by
      by_cases hpos : 0 < delta.toInt
      · have := hcond hpos; omega
      · omega
    rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

theorem addMsSat_gt (now delta : Int64) (h : 0 < delta.toInt)
    (hlt : now.toInt < Int64.maxValue.toInt) :
    now.toInt < (Config.addMsSat now delta).toInt := by
  unfold Config.addMsSat
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
  have hnow_ge := now.le_toInt
  split
  · exact hlt
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int.not_lt] at hcond
    have hle := hcond h
    rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

theorem attemptBudgetMs_le (attempt_ms claim_ms : Nat) :
    Config.attemptBudgetMs attempt_ms claim_ms ≤ attempt_ms :=
  Nat.sub_le attempt_ms claim_ms

/-- A fresh job with `0` attempts is never considered spent, even if `attempts_max := 0`. -/
theorem spent_zero_attempts_false (cfg : Config) (j : Job W) (h : j.attempts = 0) :
    cfg.spent j = false := by
  simp only [Config.spent, Config.attemptsMax, h, decide_eq_false_iff_not, not_or]
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0]
  omega

/-- Overflow-safe `claimedSafe` never wraps `due_ms` behind `now`. -/
theorem claimedSafe_no_wrap (cfg : Config) (now : Int64) (j : Job W)
    (h : (cfg.claimedSafe now j).status = .pending) :
    now.toInt ≤ (cfg.claimedSafe now j).due_ms.toInt := by
  unfold Config.claimedSafe at h ⊢
  split at h
  · simp at h
  · next hs =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact addMsSat_ge now (Config.clampMs cfg.lease_ms) (clampMs_nonneg cfg.lease_ms)

/-- Overflow-safe `finishedSafe` never wraps a rescheduled job's `due_ms` behind `now`. -/
theorem finishedSafe_no_wrap (cfg : Config) (now : Int64) (j : Job W) (v : Verdict)
    (h : (cfg.finishedSafe now j v).status = .pending) :
    now.toInt ≤ (cfg.finishedSafe now j v).due_ms.toInt := by
  cases v with
  | ok =>
    unfold Config.finishedSafe at h ⊢
    dsimp only at h ⊢
    split at h
    · next hev =>
      split at h
      · next hlt =>
        rw [ite_eq_left hev, ite_eq_left hlt]
        have hpos : (0 : Int64).toInt < j.every_ms.toInt := Int64.lt_iff_toInt_lt.mp hev
        have h0 : (0 : Int64).toInt = 0 := rfl
        exact addMsSat_ge now j.every_ms (by omega)
      · simp at h
    · simp at h
  | fatal _ =>
    simp [Config.finishedSafe] at h
  | retry _ =>
    unfold Config.finishedSafe at h ⊢
    dsimp only at h ⊢
    split at h
    · simp at h
    · next hs =>
      rw [ite_eq_right hs]
      exact addMsSat_ge now (cfg.backoffClamped j.attempts) (clampMs_nonneg _)

theorem claimedSafe_same (cfg : Config) (now : Int64) (j : Job W) :
    j.Same (cfg.claimedSafe now j) := by
  unfold Config.claimedSafe
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

theorem finishedSafe_same (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    j.Same (cfg.finishedSafe now j v) := by
  unfold Config.finishedSafe
  split
  · split
    · split
      · next hlt => exact ⟨rfl, rfl, rfl, rfl, rfl, int64_le_add_one hlt, fun h => absurd ‹_› h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

/-- **Enqueued jobs keep failure-note headroom.** Any committed `enqueue` ensures the job row
leaves at least `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
theorem enqueue_headroom (id : Int64) (key : String) (work : W) (due every : Int64)
    (created : Int64 := 0) {db db' : Db} {res : Enqueued}
    (h : (q.enqueue id key work due every created).run db = .ok (res, db')) :
    q.table.rowBytes (q.toRow
      { id := id, key := key, work := work, due_ms := due, status := .pending, attempts := 0,
        lease := 0, every_ms := every, created_at_ms := created }) + noteHeadroom_bytes ≤
      Table.rowBytes_max := by
  unfold enqueue at h
  dsimp only at h
  split at h
  · next hle =>
    unfold fitsHeadroom at hle
    simp only [decide_eq_true_eq] at hle
    unfold maxEnqueuedRowBytes at hle
    unfold noteHeadroom_bytes Table.rowBytes_max at hle ⊢
    omega
  · simp at h

theorem deadLetterRow_ofRow_none (cfg : Config) (now : Int64) (why : String) {raw dl : Row}
    (hnone : q.ofRow raw = none) (hdl : q.deadLetterRow cfg now why raw = some dl) :
    q.ofRow dl = none := by
  unfold deadLetterRow at hdl
  split at hdl
  · next id key work dueV status attempts lease every _ created runs =>
    dsimp only at hdl
    split at hdl
    · next hcond =>
      have hdec : q.payload.decode work = none := by
        cases hd : q.payload.decode work with
        | none => rfl
        | some w =>
          simp only [ofRow, hd, hcond.1, Status.ofCode_code] at hnone
          cases hnone
      split at hdl
      · obtain rfl := Option.some.inj hdl
        simp [ofRow, hdec]
      · split at hdl
        · obtain rfl := Option.some.inj hdl
          simp [ofRow, hdec]
        · cases hdl
    · cases hdl
  · cases hdl

theorem deadLetterRow_status_failed (cfg : Config) (now : Int64) (why : String) {raw dl : Row}
    (hdl : q.deadLetterRow cfg now why raw = some dl) :
    dl[4]? = some (.int Status.failed.code) := by
  unfold deadLetterRow at hdl
  split at hdl
  · dsimp only at hdl
    split at hdl
    · split at hdl
      · obtain rfl := Option.some.inj hdl; rfl
      · split at hdl
        · obtain rfl := Option.some.inj hdl; rfl
        · cases hdl
    · cases hdl
  · cases hdl

private theorem raw_update_none_jobs {dl : Row} {db db' : Db} {b : Bool}
    (hnone : q.ofRow dl = none)
    (hraw : ∀ x ∈ db.rows q.name, q.table.hasKey (q.table.keyOf dl) x = true → q.ofRow x = none)
    (h : (Txn.update q.table dl).run db = .ok (b, db')) :
    q.jobs db' = q.jobs db := by
  have ha := Txn.run_single h
  have hrows := Op.rows_apply _ ha q.name
  unfold jobs
  rw [hrows]
  split
  · simp only [Op.onRows]
    split
    · rfl
    · change (List.map (fun x => if q.table.hasKey (q.table.keyOf dl) x = true then dl else x)
        (db.rows q.name)).filterMap q.ofRow = (db.rows q.name).filterMap q.ofRow
      generalize db.rows q.name = rs at hraw ⊢
      induction rs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.filterMap_cons]
        have ih' := ih fun y hy hk => hraw y (List.mem_cons_of_mem _ hy) hk
        cases hk : q.table.hasKey (q.table.keyOf dl) x with
        | true =>
          have hx : q.ofRow x = none := hraw x List.mem_cons_self hk
          simp only [↓reduceIte, hnone, hx, ih']
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases q.ofRow x <;> simp only [ih']
  · rfl

private theorem deadLetterRow_key (cfg : Config) (now : Int64) (why : String) {raw dl : Row}
    (hdl : q.deadLetterRow cfg now why raw = some dl) :
    q.table.keyOf dl = q.table.keyOf raw := by
  unfold deadLetterRow at hdl
  split at hdl
  · dsimp only at hdl
    split at hdl
    · split at hdl
      · obtain rfl := Option.some.inj hdl; rfl
      · split at hdl
        · obtain rfl := Option.some.inj hdl; rfl
        · cases hdl
    · cases hdl
  · cases hdl

/-- **Hardened claim preserves queue functional & run invariants.** Under primary-key uniqueness,
dead-lettering a poison-pill row never alters any decoded job, and claiming a valid job updates it
with `claimedSafe`. -/
theorem claimSafe_keeps (cfg : Config) (id now : Int64) {db db' : Db} {out : Option (Job W)}
    (hF : q.Functional db)
    (huniq : ∀ r₁ ∈ db.rows q.name, ∀ r₂ ∈ db.rows q.name, q.table.keyOf r₁ = q.table.keyOf r₂ → r₁ = r₂)
    (h : (q.claimSafe cfg id now).run db = .ok (out, db')) :
    q.Functional db' ∧ ∀ run w, q.Has db run w → q.Has db' run w := by
  simp only [claimSafe, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  have ha := Txn.run_single h₁
  obtain rfl := (Op.apply_read _ rfl ha).symm
  obtain ⟨-, hres⟩ := Op.apply_ok _ ha
  cases r with
  | none => exact keeps_pure_run hF h₂
  | some raw =>
    have hfind : (db.rows q.name).find? (q.table.hasKey [.int id]) = some raw := hres.symm
    have hmem : raw ∈ db.rows q.name := List.mem_of_find?_eq_some hfind
    simp only at h₂
    cases hdec : q.ofRow raw with
    | some j =>
      rw [hdec] at h₂
      simp only at h₂
      have hj : j ∈ q.jobs db := List.mem_filterMap.mpr ⟨raw, hmem, hdec⟩
      split at h₂
      · split at h₂
        · obtain ⟨b, db₂, hu, hp⟩ := Txn.run_bind_ok_inv h₂
          obtain ⟨hF₂, hk₂⟩ := update_keeps _ hF ⟨j, hj, claimedSafe_same cfg now j⟩ hu
          obtain ⟨hF', hk'⟩ := keeps_pure_run hF₂ hp
          exact ⟨hF', fun run w hw => hk' run w (hk₂ run w hw)⟩
        · split at h₂
          · obtain ⟨b, db₂, hu, hp⟩ := Txn.run_bind_ok_inv h₂
            have hsame : j.Same { cfg.claimedSafe now j with note := "" } := by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := claimedSafe_same cfg now j
              exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
            obtain ⟨hF₂, hk₂⟩ := update_keeps _ hF ⟨j, hj, hsame⟩ hu
            obtain ⟨hF', hk'⟩ := keeps_pure_run hF₂ hp
            exact ⟨hF', fun run w hw => hk' run w (hk₂ run w hw)⟩
          · exact keeps_pure_run hF h₂
      · exact keeps_pure_run hF h₂
    | none =>
      rw [hdec] at h₂
      simp only at h₂
      cases hdl : q.deadLetterRow cfg now "unreadable job payload" raw with
      | none =>
        rw [hdl] at h₂
        exact keeps_pure_run hF h₂
      | some dl =>
        rw [hdl] at h₂
        simp only at h₂
        obtain ⟨b, db₂, hu, hp⟩ := Txn.run_bind_ok_inv h₂
        have hdl_none := q.deadLetterRow_ofRow_none cfg now "unreadable job payload" hdec hdl
        have hdl_key := q.deadLetterRow_key cfg now "unreadable job payload" hdl
        have hraw : ∀ x ∈ db.rows q.name, q.table.hasKey (q.table.keyOf dl) x = true → q.ofRow x = none := by
          intro x hx hxk
          have hk : q.table.keyOf x = q.table.keyOf raw := by
            rw [← hdl_key]
            simpa [Table.hasKey] using hxk
          rw [huniq x hx raw hmem hk]
          exact hdec
        have hjobs_eq := q.raw_update_none_jobs hdl_none hraw hu
        simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        refine ⟨?_, ?_⟩
        · intro a ha b hb hr
          rw [hjobs_eq] at ha hb
          exact hF a ha b hb hr
        · intro run w ⟨j, hj, hrun, hwork⟩
          exact ⟨j, hjobs_eq.symm ▸ hj, hrun, hwork⟩

/-- **Poison-pill dead-lettering does not abort.** When a pending/due row cannot decode and
`deadLetterRow` succeeds, `claimSafe` commits `none` and writes the `.failed` dead-letter row
instead of aborting and starving the queue. -/
theorem claimSafe_deadLetters_poison (cfg : Config) (id now : Int64) {db db' : Db} {raw dl : Row}
    (hget : (Op.get q.table [.int id]).apply db = .ok (some raw, db))
    (hcorrupt : q.ofRow raw = none)
    (hdl : q.deadLetterRow cfg now "unreadable job payload" raw = some dl)
    (hupd : (Op.update q.table dl).apply db = .ok (true, db')) :
    (q.claimSafe cfg id now).run db = .ok (none, db') ∧ dl[4]? = some (.int Status.failed.code) := by
  refine ⟨?_, q.deadLetterRow_status_failed cfg now "unreadable job payload" hdl⟩
  have h1 : (Txn.get q.table [.int id]).run db = .ok (some raw, db) := by
    unfold Txn.get Txn.run
    rw [hget]
    rfl
  have h2 : (Txn.update q.table dl).run db = .ok (true, db') := by
    unfold Txn.update Txn.run
    rw [hupd]
    rfl
  simp only [claimSafe, Txn.bind_eq]
  rw [Txn.run_bind, h1]
  dsimp only
  rw [hcorrupt]
  dsimp only
  rw [hdl]
  dsimp only
  rw [Txn.run_bind, h2]
  rfl

/-- **Isolated finish preserves queue functional & run invariants.** -/
theorem finishSafe_keeps (cfg : Config) (id lease now : Int64) (v : Verdict) :
    q.Keeps (q.finishSafe cfg id lease now v) := by
  intro db b db' hF h
  simp only [finishSafe, Txn.bind_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  have ha := Txn.run_single h₁
  obtain rfl := (Op.apply_read _ rfl ha).symm
  obtain ⟨-, hres⟩ := Op.apply_ok _ ha
  cases r with
  | none => exact keeps_pure_run hF h₂
  | some raw =>
    have hmem : raw ∈ db.rows q.name := List.mem_of_find?_eq_some hres.symm
    simp only at h₂
    cases hdec : q.ofRow raw with
    | none =>
      rw [hdec] at h₂
      exact keeps_pure_run hF h₂
    | some j =>
      rw [hdec] at h₂
      simp only at h₂
      have hj : j ∈ q.jobs db := List.mem_filterMap.mpr ⟨raw, hmem, hdec⟩
      split at h₂
      · split at h₂
        · exact update_keeps _ hF ⟨j, hj, finishedSafe_same cfg now j v⟩ h₂
        · split at h₂
          · have hsame : j.Same { cfg.finishedSafe now j v with note := "" } := by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := finishedSafe_same cfg now j v
              exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
            exact update_keeps _ hF ⟨j, hj, hsame⟩ h₂
          · exact keeps_pure_run hF h₂
      · exact keeps_pure_run hF h₂

theorem finishAllSafe_keeps (cfg : Config) (now : Int64) : ∀ os, q.Keeps (q.finishAllSafe cfg now os)
  | [] => Keeps.pure _
  | o :: os => Keeps.bind (finishSafe_keeps cfg o.id o.lease now o.verdict) fun _ =>
      Keeps.bind (finishAllSafe_keeps cfg now os) fun _ => Keeps.pure _

/-- **Corrupt rows never abort `finishSafe`.** -/
theorem finishSafe_skips_corrupt (cfg : Config) (id lease now : Int64) (v : Verdict)
    {db : Db} {raw : Row}
    (hget : (Op.get q.table [.int id]).apply db = .ok (some raw, db))
    (hcorrupt : q.ofRow raw = none) :
    (q.finishSafe cfg id lease now v).run db = .ok (false, db) := by
  have h1 : (Txn.get q.table [.int id]).run db = .ok (some raw, db) := by
    unfold Txn.get Txn.run
    rw [hget]
    rfl
  simp only [finishSafe, Txn.bind_eq]
  rw [Txn.run_bind, h1]
  dsimp only
  rw [hcorrupt]
  rfl

/-- **`finishAllSafe` isolates a failing row from the rest of the batch.** -/
theorem finishAllSafe_isolates (cfg : Config) (now : Int64) (o : Outcome) (os : List Outcome)
    {db db' : Db} {bs : List Bool}
    (hskip : (q.finishSafe cfg o.id o.lease now o.verdict).run db = .ok (false, db))
    (hrest : (q.finishAllSafe cfg now os).run db = .ok (bs, db')) :
    (q.finishAllSafe cfg now (o :: os)).run db = .ok (false :: bs, db') := by
  simp only [finishAllSafe, Txn.bind_eq]
  rw [Txn.run_bind, hskip]
  dsimp only
  rw [Txn.run_bind, hrest]
  rfl

theorem deleteIds_all {P : Op → Prop} (hP : ∀ o, o.table.name = q.name → P o) :
    ∀ rs, (q.deleteIds rs).All P
  | [] => .pure _
  | r :: rs => by
    unfold deleteIds
    cases r with
    | nil =>
      exact Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteIds_all hP rs) fun _ => .pure _
    | cons v rest =>
      cases v with
      | int id =>
        refine Txn.All.bind (Txn.All.single (hP _ rfl)) fun b => ?_
        cases b <;>
          exact Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteIds_all hP rs) fun _ => .pure _
      | _ =>
        exact Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteIds_all hP rs) fun _ => .pure _

theorem pruneStatusBefore_all {P : Op → Prop} (hP : ∀ o, o.table.name = q.name → P o)
    (st : Status) (cutoff_ms : Int64) (limit : Nat) :
    (q.pruneStatusBefore st cutoff_ms limit).All P := by
  unfold pruneStatusBefore
  split
  · exact .pure _
  · exact Txn.All.bind (Txn.All.single (hP _ rfl)) fun rs => q.deleteIds_all hP rs

/-- `pruneTerminalBefore` touches only the jobs table. -/
theorem pruneTerminalBefore_all {P : Op → Prop} (hP : ∀ o, o.table.name = q.name → P o)
    (cutoff_ms : Int64) (limit : Nat) :
    (q.pruneTerminalBefore cutoff_ms limit).All P :=
  Txn.All.bind (q.pruneStatusBefore_all hP .done cutoff_ms limit) fun n1 =>
    Txn.All.bind (q.pruneStatusBefore_all hP .failed cutoff_ms (limit - n1)) fun n2 =>
      Txn.All.bind (q.pruneStatusBefore_all hP .cancelled cutoff_ms (limit - n1 - n2)) fun _ =>
        .pure _

private theorem deleteIds_preserves {r : Row} {rs : List Row} {db db' : Db} {n : Nat}
    (hr : r ∈ db.rows q.name)
    (hskip : ∀ x ∈ rs, ∀ id, Queue.rowId x = some id → q.table.hasKey [.int id] r = false)
    (h : (q.deleteIds rs).run db = .ok (n, db')) :
    r ∈ db'.rows q.name := by
  induction rs generalizing db n db' with
  | nil =>
    simp only [deleteIds, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hr
  | cons x rest ih =>
    unfold deleteIds at h
    have hstep : ∀ (db₁ : Db) (m : Nat), r ∈ db₁.rows q.name →
        ((q.deleteIds rest).bind fun a => Txn.pure (m + a)).run db₁ = .ok (n, db') →
        r ∈ db'.rows q.name := fun db₁ m hr₁ hrest => by
      obtain ⟨a, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv hrest
      simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
      exact h₄.2 ▸ ih hr₁ (fun y hy => hskip y (List.mem_cons_of_mem _ hy)) h₃
    cases hrid : Queue.rowId x with
    | none =>
      simp only [hrid, Txn.bind_eq, Txn.pure_eq] at h
      obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv h
      simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
      exact hstep db₁ m (hm.2 ▸ hr) hrest
    | some id =>
      simp only [hrid, Txn.bind_eq] at h
      obtain ⟨b, db₀, hdel, hcont⟩ := Txn.run_bind_ok_inv h
      have ha := Txn.run_single hdel
      have hne := hskip x List.mem_cons_self id hrid
      have hr₀ : r ∈ db₀.rows q.name := by
        have hrows := Op.rows_apply _ ha q.name
        rw [hrows]
        split
        · simp only [Op.onRows, Table.without]
          exact List.mem_filter.mpr ⟨hr, by simp [hne]⟩
        · exact hr
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Txn.pure_eq] at hcont
      · obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv hcont
        simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
        exact hstep db₁ m (hm.2 ▸ hr₀) hrest
      · obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv hcont
        simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
        exact hstep db₁ m (hm.2 ▸ hr₀) hrest

private theorem deleteIds_subset {rs : List Row} {db db' : Db} {n : Nat}
    (h : (q.deleteIds rs).run db = .ok (n, db')) :
    ∀ x ∈ db'.rows q.name, x ∈ db.rows q.name := by
  induction rs generalizing db n db' with
  | nil =>
    simp only [deleteIds, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact fun x hx => h.2 ▸ hx
  | cons x rest ih =>
    unfold deleteIds at h
    have hstep : ∀ (db₁ : Db) (m : Nat),
        (∀ y ∈ db₁.rows q.name, y ∈ db.rows q.name) →
        ((q.deleteIds rest).bind fun a => Txn.pure (m + a)).run db₁ = .ok (n, db') →
        ∀ y ∈ db'.rows q.name, y ∈ db.rows q.name := fun db₁ m hsub hrest y hy => by
      obtain ⟨a, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv hrest
      simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
      exact hsub y (ih (h₄.2 ▸ h₃) y hy)
    cases hrid : Queue.rowId x with
    | none =>
      simp only [hrid, Txn.bind_eq, Txn.pure_eq] at h
      obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv h
      simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
      exact hstep db₁ m (fun y hy => hm.2 ▸ hy) hrest
    | some id =>
      simp only [hrid, Txn.bind_eq] at h
      obtain ⟨b, db₀, hdel, hcont⟩ := Txn.run_bind_ok_inv h
      have ha := Txn.run_single hdel
      have hsub₀ : ∀ y ∈ db₀.rows q.name, y ∈ db.rows q.name := by
        have hrows := Op.rows_apply _ ha q.name
        intro y hy
        rw [hrows] at hy
        split at hy
        · simp only [Op.onRows, Table.without, List.mem_filter] at hy; exact hy.1
        · exact hy
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Txn.pure_eq] at hcont
      · obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv hcont
        simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
        exact hstep db₁ m (fun y hy => hsub₀ y (hm.2 ▸ hy)) hrest
      · obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv hcont
        simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
        exact hstep db₁ m (fun y hy => hsub₀ y (hm.2 ▸ hy)) hrest

private theorem pruneStatusBefore_preserves_other (st : Status) (cutoff_ms : Int64) (limit : Nat)
    {db db' : Db} {n : Nat} {j : Job W}
    (hne : j.status ≠ st)
    (hr : q.toRow j ∈ db.rows q.name)
    (huniq : ∀ x ∈ db.rows q.name, q.table.hasKey [.int j.id] x = true → x = q.toRow j)
    (h : (q.pruneStatusBefore st cutoff_ms limit).run db = .ok (n, db')) :
    q.toRow j ∈ db'.rows q.name ∧ ∀ x ∈ db'.rows q.name, x ∈ db.rows q.name := by
  unfold pruneStatusBefore at h
  split at h
  · simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2 ▸ hr, fun x hx => h.2 ▸ hx⟩
  · simp only [Txn.bind_eq] at h
    obtain ⟨rs, db₁, hscan, hdel⟩ := Txn.run_bind_ok_inv h
    have ha := Txn.run_single hscan
    obtain rfl := Op.apply_read _ rfl ha
    obtain ⟨-, hres⟩ := Op.apply_ok _ ha
    refine ⟨q.deleteIds_preserves hr (fun x hx delId hrid => ?_) hdel, q.deleteIds_subset hdel⟩
    rw [hres] at hx
    simp only [Op.onRows, List.mem_map] at hx
    obtain ⟨row, hrow_in, hproj⟩ := hx
    have hrow_filt := List.mem_mergeSort.mp (List.mem_of_mem_take hrow_in)
    obtain ⟨hrow_db, hmatch⟩ := List.mem_filter.mp hrow_filt
    cases hhk : q.table.hasKey [.int delId] (q.toRow j) with
    | false => rfl
    | true =>
      exfalso
      have hkeq : delId = j.id := by
        simp [Table.hasKey, Table.keyOf, Queue.table, Queue.toRow] at hhk
        exact hhk.symm
      subst hkeq
      have hrow_key : q.table.hasKey [.int j.id] row = true := by
        rw [← hproj] at hrid
        cases row with
        | nil => simp [List.getD, Queue.rowId] at hrid
        | cons v0 rest =>
          cases v0 with
          | int i =>
            simp only [List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero,
              Option.getD_some, Queue.rowId, Option.some.injEq] at hrid
            subst hrid
            simp [Table.hasKey, Table.keyOf, Queue.table]
          | _ => simp [List.getD, Queue.rowId] at hrid
      have hrow_eq := huniq row hrow_db hrow_key
      subst hrow_eq
      simp only [Scan.matches, Scan.conds, Scan.columns, Jobs.byDue,
        List.all_eq_true, List.mem_append] at hmatch
      have heq := hmatch (4, .eq (.int st.code)) (by simp)
      simp only [Cond.holds, Queue.toRow, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Value.compare, compare, compareOfLessAndEq] at heq
      split at heq
      · simp at heq
      · split at heq
        · next hcode =>
          have hst : j.status = st := by
            cases hjs : j.status <;> cases st <;> simp [hjs, Status.code] at hcode ⊢
          exact hne hst
        · simp at heq

/-- **Pending jobs survive terminal pruning.** Every `.pending` job whose id is unique in the table
stays in the table after `pruneTerminalBefore cutoff_ms limit`. -/
theorem pruneTerminalBefore_preserves_pending (cutoff_ms : Int64) (limit : Nat)
    {db db' : Db} {n : Nat} {j : Job W}
    (hp : j.status = .pending)
    (hr : q.toRow j ∈ db.rows q.name)
    (huniq : ∀ x ∈ db.rows q.name, q.table.hasKey [.int j.id] x = true → x = q.toRow j)
    (h : (q.pruneTerminalBefore cutoff_ms limit).run db = .ok (n, db')) :
    q.toRow j ∈ db'.rows q.name := by
  simp only [pruneTerminalBefore, Txn.bind_eq] at h
  obtain ⟨n1, db1, h1, h⟩ := Txn.run_bind_ok_inv h
  obtain ⟨n2, db2, h2, h⟩ := Txn.run_bind_ok_inv h
  obtain ⟨n3, db3, h3, h⟩ := Txn.run_bind_ok_inv h
  simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨hr1, hsub1⟩ := q.pruneStatusBefore_preserves_other .done cutoff_ms limit
    (by simp [hp]) hr huniq h1
  obtain ⟨hr2, hsub2⟩ := q.pruneStatusBefore_preserves_other .failed cutoff_ms (limit - n1)
    (by simp [hp]) hr1 (fun x hx hk => huniq x (hsub1 x hx) hk) h2
  obtain ⟨hr3, -⟩ := q.pruneStatusBefore_preserves_other .cancelled cutoff_ms (limit - n1 - n2)
    (by simp [hp]) hr2 (fun x hx hk => huniq x (hsub1 x (hsub2 x hx)) hk) h3
  exact hr3

/-! ## `DbM` / `TableRef` Jobs safety theorems -/

private theorem dbm_run_bind {eff : Effect} {S E α β : Type} :
    (t : DbM eff S E α) → (f : α → DbM eff S E β) → (m : Moment) → (ids : Nat → Int64) →
    (i : Nat) → (db : S) →
    (t.bind f).run m ids i db =
      match t.run m ids i db with
      | .error e => .error e
      | .ok (a, db', i') => (f a).run m ids i' db'
  | .pure _, _, _, _, _, _ => rfl
  | .abort _, _, _, _, _, _ => rfl
  | .moment k, f, m, ids, i, db => dbm_run_bind (k m) f m ids i db
  | .freshIdK _ k, f, m, ids, i, db => dbm_run_bind (k (ids i)) f m ids (i + 1) db
  | .read op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db)) f m ids i db
  | .write _ op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db).1) f m ids i (op.eval db).2
  | .bothK _ l r k, f, m, ids, i, db => by
    simp only [DbM.bind, DbM.run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact dbm_run_bind (k (a, b)) f m ids i₂ db₂

private theorem run_discard_replace {S E α : Type} (ref : TableRef S Int64 JobRow) (r : JobRow)
    (k : Unit → TxnME S E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    ((discard (ref.replace r) : TxnME S E Unit) >>= k).run m ids i db =
      (k ()).run m ids i ((ref.replaceOp r).eval db).2 := by
  rw [DbM.bind_eq, dbm_run_bind]
  change (match ((ref.replace r).bind fun _ => DbM.pure ()).run m ids i db with
    | Except.error e => Except.error e
    | Except.ok (a, db', i') => (k a).run m ids i' db') = _
  rw [dbm_run_bind]
  rfl

/-- **Poison-pill dead-lettering (`DbM`).** Claiming a pending due row whose payload fails to
decode (`decodeJobRow raw = none`) dead-letters it (`.failed`, `lease + 1`) and returns `none`
without aborting the transaction or starving the queue. -/
theorem claimM_deadLetters_poison {S E : Type} (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S)
    {raw : JobRow}
    (hget : (ref.getMap db).get id = some raw)
    (hid : raw.id = id)
    (hbad : q.decodeJobRow raw = none)
    (hpend : raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms)
    (hadmit : q.table.admits (JobRow.toRow { raw with
      status := Status.failed.code, lease := raw.lease + 1,
      note := cfg.clean "unreadable job payload" }) = true)
    (hclash : ref.clashes (ref.getMap db) { raw with
      status := Status.failed.code, lease := raw.lease + 1,
      note := cfg.clean "unreadable job payload" } = false) :
    ∃ db', (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (none, db', i) ∧
      ∃ dl, (ref.getMap db').get id = some dl ∧
        dl.status = Status.failed.code ∧ dl.lease = raw.lease + 1 := by
  let dl : JobRow := { raw with status := Status.failed.code, lease := raw.lease + 1,
                                note := cfg.clean "unreadable job payload" }
  have hdlKey : ref.codec.key.keyOf dl = id := by rw [hkey]; exact hid
  refine ⟨ref.setMap db ((ref.getMap db).update id (fun _ => dl)).2, ?_, dl, ?_, rfl, rfl⟩
  · unfold claimM
    rw [DbM.bind_eq, dbm_run_bind]
    simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hbad, hpend, and_self, ↓reduceIte]
    have hstep : (if q.table.admits (JobRow.toRow dl) = true then
        (discard (ref.replace dl) : TxnME S E Unit) >>= fun _ => (pure none : TxnME S E (Option (Job W)))
      else
        let dlBare := { dl with note := "" }
        if q.table.admits (JobRow.toRow dlBare) = true then
          (discard (ref.replace dlBare) : TxnME S E Unit) >>= fun _ => (pure none : TxnME S E (Option (Job W)))
        else pure none).run m ids i db =
        .ok (none, ref.setMap db ((ref.getMap db).update id (fun _ => dl)).2, i) := by
      have had : q.table.admits (JobRow.toRow dl) = true := hadmit
      have hcl : ref.clashes (ref.getMap db) dl = false := hclash
      simp only [had, ↓reduceIte]
      rw [run_discard_replace]
      simp only [TableRef.replaceOp, hcl, Bool.false_eq_true, ↓reduceIte, hdlKey, DbM.pure_eq, DbM.run]
    exact hstep
  · simp [TableRef.get_set, TableMap.get_update_snd, hget]

/-- **Stale claims are no-ops (`DbM`).** Claiming a missing id, or a decodable job that is not
`.pending` or not yet due (`now_ms < j.due_ms`), commits returning `none` and leaves `db`
untouched. -/
theorem claimM_stale {S E : Type} (ref : TableRef S Int64 JobRow)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S)
    (h : (ref.getMap db).get id = none ∨
         ∃ raw j, (ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
           ¬ (j.status = .pending ∧ j.due_ms ≤ now_ms)) :
    (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (none, db, i) := by
  rcases h with hnone | ⟨raw, j, hget, hdec, hnot⟩
  · simp [claimM, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run, hnone]
  · simp [claimM, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run,
      hget, hdec, hnot]

/-- **Safe lease clamping and attempt bound (`DbM`).** Whenever `claimM` returns `some j'`, the
claimed job is still `.pending`, its `attempts` stay within `cfg.attemptsMax`, and its new
`due_ms` uses saturating addition `Config.addMsSat now_ms (Config.clampMs cfg.lease_ms)`. -/
theorem claimM_leases_no_wrap {S E : Type} (ref : TableRef S Int64 JobRow)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {j' : Job W} {i' : Nat}
    (h : (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (some j', db', i')) :
    j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsMax ∧
      j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
  have hextract : ∀ (j : Job W) (note_opt : Option String) (r : JobRow),
      let j1 := match note_opt with | none => cfg.claimedSafe now_ms j | some n => { cfg.claimedSafe now_ms j with note := n }
      ((discard (ref.replace r) : TxnME S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnME S E (Option (Job W)))).run m ids i db =
        .ok (some j', db', i') →
      j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsMax ∧
        j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
    intro j note_opt r j1 hstep
    rw [run_discard_replace] at hstep
    simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hopt, -, -⟩
    split at hopt
    · next hp =>
      have hj'eq : j' = j1 := (Option.some.inj hopt).symm
      subst hj'eq
      have hst : (cfg.claimedSafe now_ms j).status = .pending := by
        cases note_opt <;> exact hp
      have hnotSpent : ¬ cfg.spent j := by
        intro hsp
        simp [Config.claimedSafe, hsp] at hst
      refine ⟨hp, ?_, ?_⟩
      · have hle : (cfg.claimedSafe now_ms j).attempts.toInt ≤ cfg.attemptsMax := by
          have hspF : cfg.spent j = false := Bool.eq_false_iff.mpr hnotSpent
          simp only [Config.claimedSafe, hspF, Bool.false_eq_true, ↓reduceIte]
          have hsp := hnotSpent
          unfold Config.spent at hsp
          simp only [decide_eq_true_eq, not_or] at hsp
          have hnonneg : 0 ≤ j.attempts.toInt := by omega
          have hltNat : j.attempts.toInt.toNat < cfg.attemptsMax := by omega
          have hltInt : j.attempts.toInt < (cfg.attemptsMax : Int) := by omega
          have hbound : (j.attempts + 1).toInt < 2 ^ 63 := Int64.toInt_lt (j.attempts + 1)
          by_cases hwrap : j.attempts.toInt + 1 < 2 ^ 63
          · have h1 : (j.attempts + 1).toInt = j.attempts.toInt + 1 := by
              rw [Int64.toInt_add]
              have h1i : (1 : Int64).toInt = 1 := rfl
              rw [h1i]
              exact Int.bmod_eq_of_le (by omega) (by omega)
            omega
          · omega
        cases note_opt <;> exact hle
      · have hdue : (cfg.claimedSafe now_ms j).due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
          simp [Config.claimedSafe, hnotSpent]
        cases note_opt <;> exact hdue
    · cases hopt
  unfold claimM at h
  rw [DbM.bind_eq, dbm_run_bind] at h
  simp only [TableRef.get, TableRef.getOp, DbM.run] at h
  cases hget : (ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at h
  | some raw =>
    simp only [hget] at h
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec] at h
      split at h
      · split at h
        · rw [run_discard_replace] at h; simp [DbM.pure_eq, DbM.run] at h
        · split at h
          · rw [run_discard_replace] at h; simp [DbM.pure_eq, DbM.run] at h
          · simp [DbM.pure_eq, DbM.run] at h
      · simp [DbM.pure_eq, DbM.run] at h
    | some j =>
      simp only [hdec] at h
      split at h
      · split at h
        · exact hextract j none _ h
        · split at h
          · exact hextract j (some "") _ h
          · simp [DbM.pure_eq, DbM.run] at h
      · simp [DbM.pure_eq, DbM.run] at h

/-- **Atomic `onFinish` abort rollback (`DbM`).** If the `onFinish` transaction hook aborts with
`e` after the job row update, the enclosing `finishWithM` transaction aborts with `e` (so no
partial job-row mutation commits). -/
theorem finishWithM_abort {S E : Type} (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (onFinish : Job W → Verdict → TxnME S E Unit)
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    (db : S) {raw : JobRow} {j : Job W} {e : E}
    (hget : (ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hid : j.id = id)
    (hadmit : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finishedSafe now_ms j v))) = true)
    (hclash : ref.clashes (ref.getMap db) (q.encodeJobRow (cfg.finishedSafe now_ms j v)) = false)
    (habort : (onFinish j v).run m ids i
      (ref.setMap db ((ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finishedSafe now_ms j v))).2) =
      .error e) :
    (q.finishWithM ref cfg onFinish id lease now_ms v).run m ids i db = .error e := by
  have hfinId : (cfg.finishedSafe now_ms j v).id = id := by
    unfold Config.finishedSafe
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr, hid]
      · simp [he, hid]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs, hid]
    | fatal _ => simp [hid]
  have hrfKey : ref.codec.key.keyOf (q.encodeJobRow (cfg.finishedSafe now_ms j v)) = id := by
    rw [hkey]; exact hfinId
  have hupdFst : ((ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finishedSafe now_ms j v))).1 = true := by
    simp [TableMap.update, TableMap.updateReturning, hget]
  unfold finishWithM
  rw [DbM.bind_eq, dbm_run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hdec, hmatch, and_self, ↓reduceIte, hadmit]
  rw [DbM.bind_eq, dbm_run_bind]
  simp only [TableRef.replace, TableRef.replaceOp, DbM.run, hclash, Bool.false_eq_true, ↓reduceIte,
    hrfKey, hupdFst, DbM.bind_eq, dbm_run_bind, habort]

/-- **Only the current attempt counts (`DbM`).** Once `finishM` commits returning `true` on a
key-consistent row (`raw.id = id`), a second `finishM` with the same `(id, lease)` commits
returning `false` and leaves `db'` unchanged. -/
theorem finishM_once {S E : Type} (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id lease now_ms now_ms' : Int64) (v v' : Verdict)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S}
    (hwell : ∀ r, (ref.getMap db).get id = some r → r.id = id)
    (h1 : (q.finishM (E := E) ref cfg id lease now_ms v).run m ids i db = .ok (true, db', i')) :
    (q.finishM (E := E) ref cfg id lease now_ms' v').run m' ids' i₂ db' = .ok (false, db', i₂) := by
  have hfinished_ne : ∀ (j : Job W), j.lease = lease →
      (cfg.finishedSafe now_ms j v).lease ≠ lease := by
    intro j hj
    unfold Config.finishedSafe
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr, hj]
      · simp [he, hj]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs, hj]
    | fatal _ => simp [hj]
  have hfinished_id : ∀ (j : Job W), (cfg.finishedSafe now_ms j v).id = j.id := by
    intro j; unfold Config.finishedSafe
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr]
      · simp [he]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs]
    | fatal _ => rfl
  unfold finishM finishWithM at h1 ⊢
  rw [DbM.bind_eq, dbm_run_bind] at h1 ⊢
  simp only [TableRef.get, TableRef.getOp, DbM.run] at h1 ⊢
  cases hget : (ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at h1
  | some raw =>
    simp only [hget] at h1
    have hrawId : raw.id = id := hwell raw hget
    cases hdec : q.decodeJobRow raw with
    | none => simp [hdec, DbM.pure_eq, DbM.run] at h1
    | some j =>
      simp only [hdec] at h1
      have hjId : j.id = id := by
        unfold decodeJobRow at hdec
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
        obtain ⟨_, _, _, _, rfl⟩ := hdec
        exact hrawId
      split at h1
      · next hmatch =>
        have hstep : ∀ (jnext : Job W), jnext.id = id → jnext.lease ≠ lease →
            ((ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then (pure () : TxnME S E Unit) >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (true, db', i') →
            (ref.getMap db').get id = some (q.encodeJobRow jnext) := by
          intro jnext hnid hnlease hrep
          rw [DbM.bind_eq, dbm_run_bind] at hrep
          simp only [TableRef.replace, TableRef.replaceOp, DbM.run] at hrep
          split at hrep
          · simp [DbM.pure_eq, DbM.run] at hrep
          · simp only [DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run, ite_self,
              Except.ok.injEq, Prod.mk.injEq] at hrep
            obtain ⟨-, rfl, -⟩ := hrep
            have hk : ref.codec.key.keyOf (q.encodeJobRow jnext) = id := by
              rw [hkey]; exact hnid
            rw [TableRef.get_set, hk, TableMap.get_update_snd, hget]
            simp
        have hex : ∃ jnext : Job W, jnext.lease ≠ lease ∧
            (ref.getMap db').get id = some (q.encodeJobRow jnext) := by
          by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finishedSafe now_ms j v))) = true
          · simp only [ha1, ↓reduceIte] at h1
            exact ⟨cfg.finishedSafe now_ms j v, hfinished_ne j hmatch.2,
              hstep _ (by rw [hfinished_id, hjId]) (hfinished_ne j hmatch.2) h1⟩
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at h1
            by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finishedSafe now_ms j v with note := "" })) = true
            · simp only [ha2, ↓reduceIte] at h1
              exact ⟨{ cfg.finishedSafe now_ms j v with note := "" },
                by simpa using hfinished_ne j hmatch.2,
                hstep _ (by simp [hfinished_id, hjId]) (by simpa using hfinished_ne j hmatch.2) h1⟩
            · simp [ha2, DbM.pure_eq, DbM.run] at h1
        obtain ⟨jnext, hnlease, hget'⟩ := hex
        simp [hget', q.decodeJobRow_encodeJobRow, hnlease, DbM.pure_eq, DbM.run]
      · simp [DbM.pure_eq, DbM.run] at h1

/-- **Pending jobs survive terminal pruning (`DbM`).** `pruneTerminalBeforeM` leaves every
`.pending` job row in `ref.getMap db` intact. -/
theorem pruneTerminalBeforeM_preserves_pending {S E : Type} (ref : TableRef S Int64 JobRow)
    (cutoff_ms : Int64)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {id : Int64} {r : JobRow}
    (hget : (ref.getMap db).get id = some r)
    (hpend : r.status = Status.pending.code)
    (hrun : (q.pruneTerminalBeforeM (E := E) ref cutoff_ms hdueGet hdueSet hdueValid
      hstGet hstSet hstValid).run m ids i db = .ok (n, db', i')) :
    (ref.getMap db').get id = some r := by
  simp only [pruneTerminalBeforeM, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hget]
  simp [WhereClause.and, ColOf.ne, ColOf.lt, JobRow.colStatus, JobRow.colDueMs, ColOf.of, hpend]

end Queue

end Lanes.Db.Jobs
