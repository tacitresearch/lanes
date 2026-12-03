/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Sequenced
public import Lanes.Db.Wp

/-! # `Txn.All` and weakest-precondition framing lemmas for sequenced tables -/

@[expose] public section

namespace Lanes.Db.Sequenced

variable {α : Type} (s : Sequenced α)

theorem insert_all {ids : Nat} (c : Handler.Ctx ids) (a : α) {P : Op → Prop}
    (h : P (.insert s.stagedTable (s.staged.toRow (Int64.ofNat c.order, a)))) :
    (s.insert c a).All P := by
  unfold insert
  split
  · exact .abort _
  · refine Txn.All.bind (s.staged.insert_all _ h) fun ok => ?_
    cases ok with
    | false => exact .abort _
    | true => exact .pure ()

theorem sequence_all (limit : Nat) {P : Op → Prop}
    (h : ∀ o, o.table = s.stagedTable ∨ o.table = s.numberedTable → P o) :
    (s.sequence limit).All P := by
  unfold sequence
  refine Txn.All.bind (s.staged.scan_all _ (h _ (.inl rfl))) fun staged => ?_
  refine Txn.All.bind (s.numbered.scan_all _ (h _ (.inr rfl))) fun _ => ?_
  refine Txn.All.bind (Txn.All.forIn_list _ (fun p _ => ?_) staged.zipIdx ()) fun _ => ?_
  · refine Txn.All.bind (s.staged.delete_all _ (h _ (.inl rfl))) fun ok => ?_
    cases ok with
    | false => exact .abort _
    | true =>
      refine Txn.All.bind (s.numbered.insert_all _ (h _ (.inr rfl))) fun ok₂ => ?_
      cases ok₂ with
      | false => exact .abort _
      | true => exact .pure _
  · refine Txn.All.bind (s.numbered.scan_all _ (h _ (.inr rfl))) fun old => ?_
    refine Txn.All.bind (Txn.All.forIn_list _ (fun n _ => ?_) old ()) fun _ => .pure _
    refine Txn.All.bind (s.numbered.delete_all _ (h _ (.inr rfl))) fun ok => ?_
    cases ok with
    | false => exact .abort _
    | true => exact .pure _

theorem wp_insert {ids : Nat} (c : Handler.Ctx ids) (a : α) (post : Unit → Db → Prop) (db : Db) :
    (s.insert c a).wp post db ↔
      (c.order ≠ 0 →
        ∀ db', (Op.insert s.stagedTable (s.staged.toRow (Int64.ofNat c.order, a))).apply db
          = .ok (true, db') → post () db') := by
  unfold insert
  simp only [Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, Txn.wp_ite, Txn.wp_abort, Txn.wp_pure,
    TableOf.wp_insert]
  split
  · next hc => simp [hc]
  · next hc =>
    constructor
    · intro h _ db' happ
      exact h true db' happ
    · intro h b db' happ
      cases b with
      | false => trivial
      | true => exact h hc db' happ

theorem wp_insert_keeps_other {ids : Nat} (c : Handler.Ctx ids) (a : α) {I : Db → Prop}
    (hI : ∀ db r db', I db →
      (Op.insert s.stagedTable (s.staged.toRow (Int64.ofNat c.order, a))).apply db = .ok (r, db') →
      I db')
    {db : Db} (hdb : I db) :
    (s.insert c a).wp (fun _ db' => I db') db :=
  (s.wp_insert c a _ db).mpr fun _ db' happ => hI db true db' hdb happ

theorem wp_insert_other_table {ids : Nat} (c : Handler.Ctx ids) (a : α) {name : String}
    (hn : s.stagedTable.name ≠ name) (db : Db) :
    (s.insert c a).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (s.insert_all c a fun _ => hn) db

theorem wp_sequence_other_table (limit : Nat) {name : String}
    (hs : s.stagedTable.name ≠ name) (hnum : s.numberedTable.name ≠ name) (db : Db) :
    (s.sequence limit).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (s.sequence_all limit fun o ho _ => by
    rcases ho with h | h <;> rw [h]
    · exact hs
    · exact hnum) db

end Lanes.Db.Sequenced
