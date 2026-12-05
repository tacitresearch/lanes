/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Sound
public import Lanes.Db.Once
public import Lanes.Db.Wp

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

end Lanes.Db.Keys
