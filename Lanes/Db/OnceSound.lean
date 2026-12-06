/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Sound
public import Lanes.Db.Once
public import Lanes.Db.Wp
public import Lanes.Db.DbMSound

/-!
A run under a key that committed makes every later run under it, of any body, a no-op that
answers the same (`Keys.once_again`): the key and the answer were stored in the run's own
transaction, so a database that has the run has the key.
-/

@[expose] public section

namespace Lanes.Db.Keys

variable {A : Type} (k : Keys A)

theorem get_apply {key : String} {db : Db} {r : Option Row} {db' : Db}
    (h : (Op.get k.rows.table [.text key]).apply db = .ok (r, db')) {db₂ : Db}
    (hheld : db₂.holds k.rows.table.name = true) :
    (Op.get k.rows.table [.text key]).apply db₂ =
      .ok ((db₂.rows k.name).find? (k.table.hasKey [.text key]), db₂) := by
  obtain ⟨hv, -⟩ := Op.apply_ok _ h
  unfold Op.apply
  simp only [hv, show (Op.get k.rows.table [.text key]).table = k.rows.table from rfl, hheld,
    Bool.and_self, ↓reduceIte, Op.writes]
  rfl

theorem find_only {l : List Row} {p : Row → Bool} {r : Row} (hr : r ∈ l) (hp : p r = true)
    (honly : ∀ x ∈ l, p x = true → x = r) : l.find? p = some r := by
  cases h : l.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.mp h r hr)
  | some y => rw [honly y (List.mem_of_find?_eq_some h) (List.find?_some h)]

/-- **Once.** A run of `once key body` that committed leaves a database on which every run of
`once key body'`, whatever `body'` and timestamp, answers the same and changes nothing. -/
theorem once_again (key : String) (body body' : Txn A) {t t' : Int64} {db : Db} {a : A} {db' : Db}
    (h : (k.once key body t).run db = .ok (a, db')) : (k.once key body' t').run db' = .ok (a, db') := by
  simp only [once, Txn.bind_eq] at h ⊢
  obtain ⟨found, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain rfl := (TableOf.get_reads _ _).run h₁
  obtain ⟨row, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₁
  have ha := Txn.run_single h₃
  obtain rfl := Op.apply_read _ rfl ha
  cases found with
  | some p =>
    obtain ⟨x, a₀, ts⟩ := p
    simp only at h₂
    simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    rw [Txn.run_bind, h₁]
    rfl
  | none =>
    simp only at h₂
    obtain ⟨a', db₃, h₅, h₆⟩ := Txn.run_bind_ok_inv h₂
    obtain ⟨ok, db₄, h₇, h₈⟩ := Txn.run_bind_ok_inv h₆
    cases ok with
    | false => simp at h₈
    | true =>
      simp only [↓reduceIte, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₈
      obtain ⟨rfl, rfl⟩ := h₈
      have hi := Txn.run_single h₇
      obtain ⟨-, hret⟩ := Op.apply_ok _ hi
      obtain ⟨hnew', hfresh⟩ := Op.insert_onRows _ _ _ hret.symm
      have hrows := Op.rows_apply _ hi k.name
      have hnew : db₄.rows k.name = k.table.insertSorted (k.rows.toRow (key, a', t)) (db₃.rows k.name) := by
        rw [hrows]
        split
        · exact hnew'
        · next hc => exact absurd ⟨rfl, rfl⟩ hc
      have hkey : k.table.keyOf (k.rows.toRow (key, a', t)) = [.text key] := rfl
      have hheld : db₄.holds k.rows.table.name = true := by
        rw [(Op.apply_holds _ hi).2]
        exact (Op.apply_holds _ hi).1
      have hget := get_apply k ha hheld
      have hfind : (db₄.rows k.name).find? (k.table.hasKey [.text key]) = some (k.rows.toRow (key, a', t)) := by
        rw [hnew]
        refine find_only ((k.table.mem_insertSorted _ _ _).mpr (.inl rfl)) ?_ fun x hx hk => ?_
        · simp [Table.hasKey, hkey]
        · rcases (k.table.mem_insertSorted _ _ x).mp hx with rfl | hx
          · rfl
          · exfalso
            apply hfresh x hx
            change k.table.keyOf x = k.table.keyOf (k.rows.toRow (key, a', t))
            rw [hkey]
            simpa [Table.hasKey] using hk
      have hg : (k.rows.get [.text key]).run db₄ = .ok (some (key, a', t), db₄) := by
        simp only [TableOf.get, Txn.bind_eq, Txn.get]
        rw [Txn.run_bind]
        erw [Txn.run_op_ok _ hget]
        change (match (db₄.rows k.name).find? (k.table.hasKey [.text key]) with
          | some r => some <$> k.rows.decode r
          | none => pure none).run db₄ = _
        rw [hfind]
        simp [TableOf.decode, rows, ofRow, k.payload.decode_encode]
        rfl
      rw [Txn.run_bind, hg]
      rfl

/-- A transaction under a key asks what its body asks, and reads and writes the keys' table. -/
theorem once_all {P : Op → Prop} (hP : ∀ o, o.table.name = k.name → P o) (key : String) {body : Txn A}
    {now_ms : Int64} (hbody : body.All P) : (k.once key body now_ms).All P := by
  refine Txn.All.bind (Txn.All.bind (Txn.All.single (hP _ rfl)) fun r => ?_) fun found => ?_
  · cases r with
    | some x =>
      refine Txn.All.bind ?_ fun _ => .pure _
      unfold TableOf.decode; split
      · exact .pure _
      · exact .abort _
    | none => exact .pure _
  · cases found with
    | some p => exact .pure _
    | none =>
      refine Txn.All.bind hbody fun a => Txn.All.bind (Txn.All.single (hP _ rfl)) fun b => ?_
      cases b
      · exact .abort _
      · exact .pure _

theorem wp_once (key : String) (body : Txn A) (post : A → Db → Prop) (db : Db)
    (now_ms : Int64 := 0) :
    (k.once key body now_ms).wp post db ↔
      ((Op.get k.rows.table [.text key]).valid = true ∧ db.holds k.rows.table.name = true →
        ((db.rows k.rows.table.name).find? (k.rows.table.hasKey [.text key]) = none →
          body.wp (fun a db₁ =>
            ∀ db₂, (Op.insert k.rows.table (k.rows.toRow (key, a, now_ms))).apply db₁ = .ok (true, db₂) →
              post a db₂) db) ∧
        ∀ r, (db.rows k.rows.table.name).find? (k.rows.table.hasKey [.text key]) = some r →
          ∀ p, k.rows.ofRow r = some p → post p.2.1 db) := by
  unfold once
  simp only [Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, TableOf.wp_get]
  refine imp_congr_right fun _ => ?_
  refine and_congr ?_ (forall_congr' fun r => imp_congr_right fun _ =>
    forall_congr' fun p => imp_congr_right fun _ => Iff.rfl)
  refine imp_congr_right fun _ => ?_
  simp only [TableOf.wp_insert, Txn.wp_ite, Txn.wp_pure, Txn.wp_abort]
  simp only [Txn.wp_iff]
  refine forall_congr' fun a => forall_congr' fun db₁ => imp_congr_right fun _ => ?_
  constructor
  · intro h db₂ happ
    exact h true db₂ happ
  · intro h b db₂ happ
    cases b with
    | false => trivial
    | true => exact h db₂ happ

/-- `k.once key body` keeps an invariant `I` when `body` keeps `I` and inserting into the keys
table keeps `I`. -/
theorem wp_once_keeps (key : String) {body : Txn A} {I : Db → Prop} {db : Db} {now_ms : Int64}
    (hI : I db) (hbody : body.wp (fun _ db₁ => I db₁) db)
    (hins : ∀ a db₁ db₂, I db₁ →
      (Op.insert k.rows.table (k.rows.toRow (key, a, now_ms))).apply db₁ = .ok (true, db₂) → I db₂) :
    (k.once key body now_ms).wp (fun _ db' => I db') db := by
  rw [wp_once k key body _ db now_ms]
  intro _
  refine ⟨fun _ => Txn.wp_mono hbody fun a db₁ h₁ db₂ happ => hins a db₁ db₂ h₁ happ,
          fun _ _ _ _ => hI⟩

theorem deleteKeys_all {P : Op → Prop} (hP : ∀ o, o.table.name = k.name → P o) :
    ∀ rs, (k.deleteKeys rs).All P
  | [] => .pure _
  | r :: rs => by
    unfold deleteKeys
    cases r with
    | nil =>
      refine Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteKeys_all hP rs) fun _ => .pure _
    | cons v rest =>
      cases v with
      | text key =>
        cases rest with
        | nil =>
          refine Txn.All.bind (Txn.All.single (hP _ rfl)) fun b => ?_
          cases b <;>
            exact Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteKeys_all hP rs) fun _ => .pure _
        | cons _ _ =>
          refine Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteKeys_all hP rs) fun _ => .pure _
      | _ =>
        refine Txn.All.bind (.pure _) fun _ => Txn.All.bind (deleteKeys_all hP rs) fun _ => .pure _

/-- `pruneBefore` touches only the keys table. -/
theorem pruneBefore_all {P : Op → Prop} (hP : ∀ o, o.table.name = k.name → P o)
    (cutoff_ms : Int64) (limit : Nat) : (k.pruneBefore cutoff_ms limit).All P := by
  unfold pruneBefore
  split
  · exact .pure _
  · exact Txn.All.bind (Txn.All.single (hP _ rfl)) fun rs => k.deleteKeys_all hP rs

private theorem deleteKeys_preserves {r : Row} {rs : List Row} {db db' : Db} {n : Nat}
    (hr : r ∈ db.rows k.name)
    (hskip : ∀ x ∈ rs, ∀ key, x = [.text key] → k.table.hasKey [.text key] r = false)
    (h : (k.deleteKeys rs).run db = .ok (n, db')) :
    r ∈ db'.rows k.name := by
  induction rs generalizing db n db' with
  | nil =>
    simp only [deleteKeys, Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hr
  | cons x rest ih =>
    unfold deleteKeys at h
    have hstep : ∀ (db₁ : Db) (m : Nat), r ∈ db₁.rows k.name →
        ((k.deleteKeys rest).bind fun a => Txn.pure (m + a)).run db₁ = .ok (n, db') →
        r ∈ db'.rows k.name := fun db₁ m hr₁ hrest => by
      obtain ⟨a, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv hrest
      simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₄
      exact h₄.2 ▸ ih hr₁ (fun y hy => hskip y (List.mem_cons_of_mem _ hy)) h₃
    cases x with
    | nil =>
      simp only [Txn.bind_eq, Txn.pure_eq] at h
      obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv h
      simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
      exact hstep db₁ m (hm.2 ▸ hr) hrest
    | cons v restx =>
      cases v with
      | text key =>
        cases restx with
        | nil =>
          simp only [Txn.bind_eq] at h
          obtain ⟨b, db₀, hdel, hcont⟩ := Txn.run_bind_ok_inv h
          have ha := Txn.run_single hdel
          have hne := hskip [.text key] List.mem_cons_self key rfl
          have hr₀ : r ∈ db₀.rows k.name := by
            have hrows := Op.rows_apply _ ha k.name
            rw [hrows]
            split
            · simp only [Op.onRows]
              exact List.mem_filter.mpr ⟨hr, by simp [hne]⟩
            · exact hr
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Txn.pure_eq] at hcont
          · obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv hcont
            simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
            exact hstep db₁ m (hm.2 ▸ hr₀) hrest
          · obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv hcont
            simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
            exact hstep db₁ m (hm.2 ▸ hr₀) hrest
        | cons _ _ =>
          simp only [Txn.bind_eq, Txn.pure_eq] at h
          obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv h
          simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
          exact hstep db₁ m (hm.2 ▸ hr) hrest
      | _ =>
        simp only [Txn.bind_eq, Txn.pure_eq] at h
        obtain ⟨m, db₁, hm, hrest⟩ := Txn.run_bind_ok_inv h
        simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at hm
        exact hstep db₁ m (hm.2 ▸ hr) hrest

/-- **Recent idempotency keys survive pruning.** Every row with `created_at_ms ≥ cutoff_ms` whose
primary key is unique in the table stays in the table after `pruneBefore cutoff_ms limit`. -/
theorem pruneBefore_preserves_recent (cutoff_ms : Int64) (limit : Nat) {db db' : Db} {n : Nat}
    {key ans : String} {ts : Int64}
    (hr : [.text key, .text ans, .int ts] ∈ db.rows k.name)
    (huniq : ∀ x ∈ db.rows k.name, k.table.hasKey [.text key] x = true →
      x = [.text key, .text ans, .int ts])
    (hrecent : cutoff_ms.toInt ≤ ts.toInt)
    (h : (k.pruneBefore cutoff_ms limit).run db = .ok (n, db')) :
    [.text key, .text ans, .int ts] ∈ db'.rows k.name := by
  unfold pruneBefore at h
  split at h
  · simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hr
  · simp only [Txn.bind_eq] at h
    obtain ⟨rs, db₁, hscan, hdel⟩ := Txn.run_bind_ok_inv h
    have ha := Txn.run_single hscan
    obtain rfl := Op.apply_read _ rfl ha
    obtain ⟨-, hres⟩ := Op.apply_ok _ ha
    refine k.deleteKeys_preserves hr (fun x hx delKey hxeq => ?_) hdel
    rw [hres] at hx
    simp only [Op.onRows, List.mem_map] at hx
    obtain ⟨row, hrow_in, hproj⟩ := hx
    have hrow_filt := List.mem_mergeSort.mp (List.mem_of_mem_take hrow_in)
    obtain ⟨hrow_db, hmatch⟩ := List.mem_filter.mp hrow_filt
    cases hhk : k.table.hasKey [.text delKey] [.text key, .text ans, .int ts] with
    | false => rfl
    | true =>
      exfalso
      have hkeq : delKey = key := by
        simp [Table.hasKey, Table.keyOf, Keys.table] at hhk
        exact hhk.symm
      subst hkeq
      have hrow_key : k.table.hasKey [.text delKey] row = true := by
        rw [hxeq] at hproj
        cases row with
        | nil => simp [List.getD] at hproj
        | cons v0 rest =>
          simp only [List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero,
            Option.getD_some, List.cons.injEq, and_true] at hproj
          subst hproj
          simp [Table.hasKey, Table.keyOf, Keys.table]
      have hrow_eq := huniq row hrow_db hrow_key
      subst hrow_eq
      simp only [Scan.matches, Scan.conds, Scan.columns, Keys.byCreated,
        List.all_eq_true, List.mem_append] at hmatch
      have hlt := hmatch (2, .lt (.int cutoff_ms)) (by simp)
      simp only [Cond.holds, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Value.compare, compare, compareOfLessAndEq] at hlt
      split at hlt
      · omega
      · split at hlt <;> simp at hlt

/-! ## `DbM` / `TableRef` Idempotency & Payload-Mismatch Safety Theorems -/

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

private theorem checkM_run {S E : Type} {eff : Effect} (ref : TableRef S String KeyEntry)
    (key reqHash : String) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    (k.checkM (E := E) (eff := eff) ref key reqHash).run m ids i db =
      match (ref.getMap db).get key with
      | none => .ok (.fresh, db, i)
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => .ok (.replay a, db, i)
          | none => .ok (.mismatch, db, i)
        else .ok (.mismatch, db, i) := by
  unfold checkM
  rw [DbM.bind_eq, dbm_run_bind]
  change (match (ref.getMap db).get key with
    | none => DbM.pure CheckResult.fresh
    | some entry =>
      if entry.requestHash == reqHash then
        match k.payload.decode entry.answer with
        | some a => DbM.pure (CheckResult.replay a)
        | none => DbM.pure CheckResult.mismatch
      else DbM.pure CheckResult.mismatch).run m ids i db = _
  cases (ref.getMap db).get key with
  | none => rfl
  | some entry =>
    by_cases h : (entry.requestHash == reqHash) = true
    · simp only [h, ↓reduceIte]
      cases k.payload.decode entry.answer <;> rfl
    · simp only [h]; rfl

/-- **Idempotent replay (`DbM`).** Once `onceM ref key reqHash body onMismatch` commits with
`(a, db')`, any subsequent `onceM ref key reqHash body' onMismatch'` on `db'` returns `a`
immediately without running `body'` and without mutating `db'`. -/
theorem onceM_replay {S E : Type} (ref : TableRef S String KeyEntry)
    (hkey : ∀ e : KeyEntry, ref.codec.key.keyOf e = e.key)
    (key reqHash : String) (body body' : TxnME S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.onceM ref key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.onceM ref key reqHash body' onMismatch').run m' ids' i₂ db' = .ok (a, db', i₂) := by
  unfold onceM at h ⊢
  rw [DbM.bind_eq, dbm_run_bind, checkM_run] at h ⊢
  cases hget : (ref.getMap db).get key with
  | some entry =>
    simp only [hget] at h
    by_cases heq : (entry.requestHash == reqHash) = true
    · simp only [heq, ↓reduceIte] at h
      cases hdec : k.payload.decode entry.answer with
      | none => simp [hdec, DbM.run] at h
      | some a₀ =>
        simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp [hget, heq, hdec, DbM.pure_eq, DbM.run]
    · simp [heq, DbM.run] at h
  | none =>
    simp only [hget, DbM.bind_eq, dbm_run_bind, DbM.nowMs, DbM.run] at h
    cases hbody : body.run m ids i db with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨a₀, db₁, i₁⟩
      simp only [hbody, recordM, TableRef.insert, TableRef.insertOp, DbM.run] at h
      split at h
      · simp [DbM.run] at h
      · have hke : ref.codec.key.keyOf
            { key := key, requestHash := reqHash, answer := k.payload.encode a₀,
              created_at_ms := Int64.ofNat m.now_ms } = key := hkey _
        rw [hke] at h
        cases hc : (ref.getMap db₁).contains key with
        | true => simp [TableMap.insert, hc, DbM.run] at h
        | false =>
          simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          simp [TableRef.get_set, TableMap.get_upsert, k.payload.decode_encode, DbM.pure_eq, DbM.run]

/-- **Payload-mismatch rejection (`DbM`).** Once `onceM ref key reqHash body onMismatch` commits
with `(a, db')`, replaying the same `key` with a different `reqHash' ≠ reqHash` aborts with
`onMismatch'` without running `body'`. -/
theorem onceM_mismatch {S E : Type} (ref : TableRef S String KeyEntry)
    (hkey : ∀ e : KeyEntry, ref.codec.key.keyOf e = e.key)
    (key reqHash reqHash' : String) (hne : reqHash' ≠ reqHash)
    (body body' : TxnME S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.onceM ref key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.onceM ref key reqHash' body' onMismatch').run m' ids' i₂ db' = .error onMismatch' := by
  unfold onceM at h ⊢
  rw [DbM.bind_eq, dbm_run_bind, checkM_run] at h ⊢
  cases hget : (ref.getMap db).get key with
  | some entry =>
    simp only [hget] at h
    by_cases heq : (entry.requestHash == reqHash) = true
    · simp only [heq, ↓reduceIte] at h
      have hrh : entry.requestHash = reqHash := by simpa using heq
      cases hdec : k.payload.decode entry.answer with
      | none => simp [hdec, DbM.run] at h
      | some a₀ =>
        simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        have hne_b : (entry.requestHash == reqHash') = false := by
          rw [hrh]; exact beq_eq_false_iff_ne.mpr (Ne.symm hne)
        simp [hget, hne_b, DbM.run]
    · simp [heq, DbM.run] at h
  | none =>
    simp only [hget, DbM.bind_eq, dbm_run_bind, DbM.nowMs, DbM.run] at h
    cases hbody : body.run m ids i db with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨a₀, db₁, i₁⟩
      simp only [hbody, recordM, TableRef.insert, TableRef.insertOp, DbM.run] at h
      split at h
      · simp [DbM.run] at h
      · have hke : ref.codec.key.keyOf
            { key := key, requestHash := reqHash, answer := k.payload.encode a₀,
              created_at_ms := Int64.ofNat m.now_ms } = key := hkey _
        rw [hke] at h
        cases hc : (ref.getMap db₁).contains key with
        | true => simp [TableMap.insert, hc, DbM.run] at h
        | false =>
          simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          have hne_b : (reqHash == reqHash') = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
          simp [TableRef.get_set, TableMap.get_upsert, hne_b, DbM.run]

/-- **Recent idempotency keys survive pruning (`DbM`).** `pruneBeforeM ref cutoff_ms` preserves
every key whose `created_at_ms ≥ cutoff_ms`. -/
theorem pruneBeforeM_preserves_recent {S E : Type} (ref : TableRef S String KeyEntry)
    (cutoff_ms : Int64)
    (hget : ∀ e, (ref.codec.of.toRow e).getD 3 .null = .int e.created_at_ms)
    (hset : ∀ e ts, (ref.codec.of.toRow e).set 3 (.int ts) =
      ref.codec.of.toRow { e with created_at_ms := ts })
    (hvalid : 3 < ref.table.columns.length)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {key : String} {entry : KeyEntry}
    (hrow : (ref.getMap db).get key = some entry)
    (hrecent : cutoff_ms ≤ entry.created_at_ms)
    (hrun : (pruneBeforeM (E := E) ref cutoff_ms hget hset hvalid).run m ids i db =
      .ok (n, db', i')) :
    (ref.getMap db').get key = some entry := by
  simp only [pruneBeforeM, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (entry.created_at_ms < cutoff_ms) := Int64.not_lt.mpr hrecent
  simp [ColOf.lt, KeyEntry.colCreatedAt, ColOf.of, hnotlt]

end Lanes.Db.Keys
