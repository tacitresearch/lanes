/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM

/-!
Soundness proofs and verification toolkit for `DbM`: retry-memoized `freshId` equivalence
(`DbM.runMemo_eq_run`), partial/total/typed-outcome weakest preconditions (`wp`, `wpTotal`,
`wpResult`, `commits`), `QueryM.preserves_all`, `db_wp`, SQL-lowering soundness for all 24
primitive `TableRef` operations (with unique secondary-index enforcement and exact equality), and
the whole-program SQL simulation theorem (`DbM.runViaSql_eq_run`).
-/

@[expose] public section

namespace Lanes.Db

namespace DbM

namespace IdMemo


theorem take_eq_stream {s : IdMemo} {i : Nat} (hle : i ≤ s.memo.length) :
    (s.take i).1 = s.stream i ∧
      (s.take i).2.stream = s.stream ∧
      i + 1 ≤ (s.take i).2.memo.length := by
  unfold take
  cases hget : s.memo[i]? with
  | some id =>
    have hlt : i < s.memo.length := by
      cases Nat.lt_or_ge i s.memo.length with
      | inl h => exact h
      | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
    refine ⟨by simp [stream, hget], rfl, by dsimp only; omega⟩
  | none =>
    have heq : i = s.memo.length := by
      have hge : s.memo.length ≤ i := List.getElem?_eq_none_iff.mp hget
      omega
    subst heq
    refine ⟨by simp [stream], ?_, by simp⟩
    funext j
    simp only [stream]
    by_cases hlt : j < s.memo.length
    · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    · by_cases heq : j = s.memo.length
      · subst heq
        rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_eq_none (Nat.le_refl _)]
        simp
      · have hgt : s.memo.length < j := by omega
        have hlen : (s.memo ++ [s.next]).length = s.memo.length + 1 := by simp
        rw [List.getElem?_eq_none (by omega : s.memo.length ≤ j)]
        rw [List.getElem?_eq_none (by rw [hlen]; omega : (s.memo ++ [s.next]).length ≤ j)]
        rw [hlen]
        have hsub : j - s.memo.length = 1 + (j - (s.memo.length + 1)) := by omega
        rw [hsub, Int64.ofNat_add, Int64.add_assoc]
        rfl

end IdMemo


/-- Lazy retry-memoized execution (`runMemo`) agrees identically with `run` on `memo.stream`,
and preserves the stream invariant across steps and retries. -/
theorem runMemo_eq_run {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) (m : Moment)
    (memo : IdMemo) (i : Nat) (db : Db) (hle : i ≤ memo.memo.length) :
    (t.runMemo m memo i db).1 = t.run m memo.stream i db ∧
      (t.runMemo m memo i db).2.stream = memo.stream ∧
      ∀ a db' i', (t.runMemo m memo i db).1 = .ok (a, db', i') →
        i' ≤ (t.runMemo m memo i db).2.memo.length := by
  induction t generalizing memo i db with
  | pure a =>
    exact ⟨rfl, rfl, fun a' db' i' h => by
      simp only [runMemo, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩; exact hle⟩
  | abort e =>
    exact ⟨rfl, rfl, fun _ _ _ h => by cases h⟩
  | moment k ih =>
    exact ih m memo i db hle
  | freshIdK _ k ih =>
    obtain ⟨hid, hst, hle'⟩ := IdMemo.take_eq_stream hle
    have hih := ih (memo.take i).1 (memo.take i).2 (i + 1) db hle'
    simp only [runMemo, run]
    rw [hid]
    rw [hid, hst] at hih
    exact hih
  | read op k ih =>
    exact ih (op.eval db) memo i db hle
  | write _ op k ih =>
    exact ih (op.eval db).1 memo i (op.eval db).2 hle
  | bothK _ l r k ihl ihr ihk =>
    simp only [runMemo, run]
    obtain ⟨hl1, hl2, hl3⟩ := ihl memo i db hle
    cases hml : l.runMemo m memo i db with
    | mk res₁ memo₁ =>
      rw [hml] at hl1 hl2 hl3
      dsimp only at hl1 hl2 hl3
      rw [← hl1]
      cases res₁ with
      | error e =>
        exact ⟨rfl, hl2, fun _ _ _ h => by cases h⟩
      | ok p₁ =>
        rcases p₁ with ⟨a₁, db₁, i₁⟩
        dsimp only
        have hle₁ := hl3 a₁ db₁ i₁ rfl
        obtain ⟨hr1, hr2, hr3⟩ := ihr memo₁ i₁ db₁ hle₁
        cases hmr : r.runMemo m memo₁ i₁ db₁ with
        | mk res₂ memo₂ =>
          rw [hmr] at hr1 hr2 hr3
          dsimp only at hr1 hr2 hr3
          rw [hl2] at hr1
          rw [← hr1]
          cases res₂ with
          | error e =>
            exact ⟨rfl, hr2.trans hl2, fun _ _ _ h => by cases h⟩
          | ok p₂ =>
            rcases p₂ with ⟨b₁, db₂, i₂⟩
            dsimp only
            have hle₂ := hr3 b₁ db₂ i₂ rfl
            obtain ⟨hk1, hk2, hk3⟩ := ihk (a₁, b₁) memo₂ i₂ db₂ hle₂
            rw [hr2, hl2] at hk1
            exact ⟨hk1, (hk2.trans hr2).trans hl2, hk3⟩

/-! ### Weakest preconditions (`wp`, `wpTotal`, `wpResult`) & commit-existence (`commits`) -/

/-- Partial weakest precondition: every committed run of `t` at `m` from `db` (for every fresh-id
stream) satisfies `post a db'`. On `.abort e`, the transaction rolls back and trivially satisfies
partial correctness. -/
def wp {eff : Effect} {Db E α : Type} :
    DbM eff Db E α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => True
  | .moment k, post, m, db => (k m).wp post m db
  | .freshIdK _ k, post, m, db => ∀ id : Int64, (k id).wp post m db
  | .read op k, post, m, db => (k (op.eval db)).wp post m db
  | .write _ op k, post, m, db =>
    let (r, db') := op.eval db
    (k r).wp post m db'
  | .bothK _ l r k, post, m, db =>
    l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db

/-- Total weakest precondition: `t` commits (never aborts) for every fresh-id stream and its
committed answer and post-state satisfy `post a db'`. -/
def wpTotal {eff : Effect} {Db E α : Type} :
    DbM eff Db E α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => False
  | .moment k, post, m, db => (k m).wpTotal post m db
  | .freshIdK _ k, post, m, db => ∀ id : Int64, (k id).wpTotal post m db
  | .read op k, post, m, db => (k (op.eval db)).wpTotal post m db
  | .write _ op k, post, m, db =>
    let (r, db') := op.eval db
    (k r).wpTotal post m db'
  | .bothK _ l r k, post, m, db =>
    l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => (k (a, b)).wpTotal post m db₂) m db₁) m db

/-- Full typed-outcome weakest precondition: every run either commits with `postOk a db'` or
aborts with `postErr e` (rolling back to the caller's pre-state). -/
def wpResult {eff : Effect} {Db E α : Type} :
    DbM eff Db E α → (α → Db → Prop) → (E → Prop) → Moment → Db → Prop
  | .pure a, postOk, _, _, db => postOk a db
  | .abort e, _, postErr, _, _ => postErr e
  | .moment k, postOk, postErr, m, db => (k m).wpResult postOk postErr m db
  | .freshIdK _ k, postOk, postErr, m, db => ∀ id : Int64, (k id).wpResult postOk postErr m db
  | .read op k, postOk, postErr, m, db => (k (op.eval db)).wpResult postOk postErr m db
  | .write _ op k, postOk, postErr, m, db =>
    let (r, db') := op.eval db
    (k r).wpResult postOk postErr m db'
  | .bothK _ l r k, postOk, postErr, m, db =>
    l.wpResult
      (fun a db₁ => r.wpResult (fun b db₂ => (k (a, b)).wpResult postOk postErr m db₂) postErr m db₁)
      postErr m db

/-- Commit-existence predicate: `t` commits without aborting from `db` at `m` for every id stream. -/
def commits {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) (m : Moment) (db : Db) : Prop :=
  t.wpTotal (fun _ _ => True) m db

theorem wp_sound {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wp post m db) :
    ∀ ids i a db' i', t.run m ids i db = .ok (a, db', i') → post a db' := by
  induction t generalizing db with
  | pure a =>
    intro ids i a' db' i' hrun
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, _⟩
    exact hwp
  | abort e =>
    intro ids i a' db' i' hrun; cases hrun
  | moment k ih =>
    intro ids i a' db' i' hrun
    exact ih m post db hwp ids i a' db' i' hrun
  | freshIdK _ k ih =>
    intro ids i a' db' i' hrun
    exact ih (ids i) post db (hwp (ids i)) ids (i + 1) a' db' i' hrun
  | read op k ih =>
    intro ids i a' db' i' hrun
    exact ih (op.eval db) post db hwp ids i a' db' i' hrun
  | write _ op k ih =>
    intro ids i a' db' i' hrun
    exact ih (op.eval db).1 post (op.eval db).2 hwp ids i a' db' i' hrun
  | bothK _ l r k ihl ihr ihk =>
    intro ids i a' db' i' hrun
    simp only [run] at hrun
    cases hl : l.run m ids i db with
    | error e => simp [hl] at hrun
    | ok res₁ =>
      rcases res₁ with ⟨a₁, db₁, i₁⟩
      simp only [hl] at hrun
      cases hr : r.run m ids i₁ db₁ with
      | error e => simp [hr] at hrun
      | ok res₂ =>
        rcases res₂ with ⟨b₁, db₂, i₂⟩
        simp only [hr] at hrun
        have h1 := ihl _ db hwp ids i a₁ db₁ i₁ hl
        have h2 := ihr _ db₁ h1 ids i₁ b₁ db₂ i₂ hr
        exact ihk (a₁, b₁) post db₂ h2 ids i₂ a' db' i' hrun

theorem wpTotal_sound {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wpTotal post m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') ∧ post a db' := by
  induction t generalizing db with
  | pure a =>
    intro ids i
    exact ⟨a, db, i, rfl, hwp⟩
  | abort _ =>
    exact False.elim hwp
  | moment k ih =>
    intro ids i
    exact ih m post db hwp ids i
  | freshIdK _ k ih =>
    intro ids i
    exact ih (ids i) post db (hwp (ids i)) ids (i + 1)
  | read op k ih =>
    intro ids i
    exact ih (op.eval db) post db hwp ids i
  | write _ op k ih =>
    intro ids i
    exact ih (op.eval db).1 post (op.eval db).2 hwp ids i
  | bothK _ l r k ihl ihr ihk =>
    intro ids i
    obtain ⟨a₁, db₁, i₁, hl, hp₁⟩ := ihl _ db hwp ids i
    obtain ⟨b₁, db₂, i₂, hr, hp₂⟩ := ihr _ db₁ hp₁ ids i₁
    obtain ⟨a', db', i', hk, hp'⟩ := ihk (a₁, b₁) post db₂ hp₂ ids i₂
    exact ⟨a', db', i', by simp [run, hl, hr, hk], hp'⟩

theorem wpResult_sound {eff : Effect} {Db E α : Type} (t : DbM eff Db E α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db)
    (hwp : t.wpResult postOk postErr m db) :
    ∀ ids i,
      match t.run m ids i db with
      | .ok (a, db', _) => postOk a db'
      | .error e => postErr e := by
  induction t generalizing db with
  | pure a => intro _ _; exact hwp
  | abort e => intro _ _; exact hwp
  | moment k ih => intro ids i; exact ih m postOk db hwp ids i
  | freshIdK _ k ih => intro ids i; exact ih (ids i) postOk db (hwp (ids i)) ids (i + 1)
  | read op k ih => intro ids i; exact ih (op.eval db) postOk db hwp ids i
  | write _ op k ih => intro ids i; exact ih (op.eval db).1 postOk (op.eval db).2 hwp ids i
  | bothK _ l r k ihl ihr ihk =>
    intro ids i
    simp only [run]
    have hl := ihl _ db hwp ids i
    cases hrl : l.run m ids i db with
    | error e => simpa [hrl] using hl
    | ok res₁ =>
      rcases res₁ with ⟨a₁, db₁, i₁⟩
      rw [hrl] at hl
      dsimp only at hl ⊢
      have hr := ihr _ db₁ hl ids i₁
      cases hrr : r.run m ids i₁ db₁ with
      | error e => simpa [hrr] using hr
      | ok res₂ =>
        rcases res₂ with ⟨b₁, db₂, i₂⟩
        rw [hrr] at hr
        dsimp only at hr ⊢
        exact ihk (a₁, b₁) postOk db₂ hr ids i₂

theorem commits_sound {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) (m : Moment) (db : Db)
    (hc : t.commits m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') := by
  intro ids i
  obtain ⟨a, db', i', hrun, _⟩ := wpTotal_sound t _ m db hc ids i
  exact ⟨a, db', i', hrun⟩

theorem wp_mono {eff : Effect} {Db E α : Type} {t : DbM eff Db E α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wp P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wp Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => trivial
  | moment k ih => exact ih m h himpl
  | freshIdK _ k ih => intro id; exact ih id (h id) himpl
  | read op k ih => exact ih (op.eval db) h himpl
  | write _ op k ih => exact ih (op.eval db).1 h himpl
  | bothK _ l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

theorem wpTotal_mono {eff : Effect} {Db E α : Type} {t : DbM eff Db E α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wpTotal P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wpTotal Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => exact False.elim h
  | moment k ih => exact ih m h himpl
  | freshIdK _ k ih => intro id; exact ih id (h id) himpl
  | read op k ih => exact ih (op.eval db) h himpl
  | write _ op k ih => exact ih (op.eval db).1 h himpl
  | bothK _ l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

theorem wpResult_mono {eff : Effect} {Db E α : Type} {t : DbM eff Db E α}
    {P Q : α → Db → Prop} {PE QE : E → Prop} {m : Moment} {db : Db}
    (h : t.wpResult P PE m db) (hOk : ∀ a db', P a db' → Q a db') (hErr : ∀ e, PE e → QE e) :
    t.wpResult Q QE m db := by
  induction t generalizing db with
  | pure a => exact hOk a db h
  | abort e => exact hErr e h
  | moment k ih => exact ih m h hOk
  | freshIdK _ k ih => intro id; exact ih id (h id) hOk
  | read op k ih => exact ih (op.eval db) h hOk
  | write _ op k ih => exact ih (op.eval db).1 h hOk
  | bothK _ l r k ihl ihr ihk =>
    exact ihl h (fun a db₁ h₁ =>
      ihr h₁ (fun b db₂ h₂ => ihk (a, b) h₂ hOk))

theorem wpTotal_implies_wp {eff : Effect} {Db E α : Type} {t : DbM eff Db E α}
    {post : α → Db → Prop} {m : Moment} {db : Db} (h : t.wpTotal post m db) : t.wp post m db := by
  induction t generalizing db with
  | pure _ => exact h
  | abort _ => exact False.elim h
  | moment k ih => exact ih m h
  | freshIdK _ k ih => intro id; exact ih id (h id)
  | read op k ih => exact ih (op.eval db) h
  | write _ op k ih => exact ih (op.eval db).1 h
  | bothK _ l r k ihl ihr ihk =>
    simp only [wpTotal, wp] at h ⊢
    exact wp_mono (ihl h) fun a db₁ h₁ =>
      wp_mono (ihr h₁) fun b db₂ h₂ => ihk (a, b) h₂

/-- Every read-only `QueryME` leaves `db` completely unchanged. -/
theorem query_run_db_eq {Db E α : Type} (q : QueryME Db E α) (m : Moment) (ids : Nat → Int64)
    (i : Nat) (db : Db) {a : α} {db' : Db} {i' : Nat}
    (h : q.run m ids i db = .ok (a, db', i')) : db' = db := by
  induction q generalizing i db db' i' with
  | pure x =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | abort _ => cases h
  | moment k ih => exact ih m i db h
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) i db h
  | write hw _ _ => cases hw
  | bothK _ l r k ihl ihr ihk =>
    simp only [run] at h
    cases hl : l.run m ids i db with
    | error _ => simp [hl] at h
    | ok r₁ =>
      rcases r₁ with ⟨a₁, db₁, i₁⟩
      simp only [hl] at h
      cases hr : r.run m ids i₁ db₁ with
      | error _ => simp [hr] at h
      | ok r₂ =>
        rcases r₂ with ⟨b₁, db₂, i₂⟩
        simp only [hr] at h
        have hdb1 := ihl i db hl
        have hdb2 := ihr i₁ db₁ hr
        have hdb3 := ihk (a₁, b₁) i₂ db₂ h
        rw [hdb3, hdb2, hdb1]

/-- Every `QueryME` preserves every invariant `P : Db → Prop` trivially. -/
theorem query_wp_const {Db E α : Type} (q : QueryME Db E α) (P : Db → Prop) (m : Moment) (db : Db)
    (hp : P db) : q.wp (fun _ db' => P db') m db := by
  induction q generalizing db with
  | pure _ => exact hp
  | abort _ => trivial
  | moment k ih => exact ih m db hp
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) db hp
  | write hw _ _ => cases hw
  | bothK _ l r k ihl ihr ihk =>
    simp only [wp]
    exact wp_mono (ihl db hp) fun a db₁ h₁ =>
      wp_mono (ihr db₁ h₁) fun b db₂ h₂ =>
        ihk (a, b) db₂ h₂

/-! ### `wp`, `wpTotal`, and `wpResult` rewrite lemmas -/

@[simp] theorem wp_pure {eff : Effect} {Db E α : Type} (a : α) (post : α → Db → Prop) (m : Moment)
    (db : Db) : (DbM.pure (eff := eff) (E := E) a).wp post m db ↔ post a db := .rfl

@[simp] theorem wp_abort {eff : Effect} {Db E α : Type} (e : E) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) e).wp post m db ↔ True := .rfl

@[simp] theorem wp_moment {eff : Effect} {Db E α : Type} (k : Moment → DbM eff Db E α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wp post m db ↔ (k m).wp post m db := .rfl

@[simp] theorem wp_freshIdK {eff : Effect} {Db E α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wp post m db ↔ ∀ id : Int64, (k id).wp post m db := .rfl

@[simp] theorem wp_read {eff : Effect} {Db E α β : Type} (op : ReadOp Db β)
    (k : β → DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read op k).wp post m db ↔ (k (op.eval db)).wp post m db := .rfl

@[simp] theorem wp_write {eff : Effect} {Db E α β : Type} (hw : eff = .write) (op : WriteOp Db β)
    (k : β → DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw op k).wp post m db ↔ (k (op.eval db).1).wp post m (op.eval db).2 := .rfl

@[simp] theorem wp_bothK {eff : Effect} {Db E α β γ : Type} (hr : eff = .read) (l : DbM eff Db E β)
    (r : DbM eff Db E γ) (k : β × γ → DbM eff Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (DbM.bothK hr l r k).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db := .rfl

theorem wp_bind {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α) (f : α → DbM eff Db E β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wp post m db ↔ t.wp (fun a db' => (f a).wp post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wp]
    exact forall_congr' fun id => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | bothK _ l r k ihl ihr ihk =>
    simp only [bind, wp]
    constructor
    · intro h
      exact wp_mono h fun a db₁ h₁ =>
        wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂
    · intro h
      exact wp_mono h fun a db₁ h₁ =>
        wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂

theorem wp_map {eff : Effect} {Db E α β : Type} (f : α → β) (t : DbM eff Db E α)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (f <$> t).wp post m db ↔ t.wp (fun a db' => post (f a) db') m db :=
  wp_bind t (fun a => DbM.pure (f a)) post m db

theorem wp_seq {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α) (u : Unit → DbM eff Db E β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wp post m db ↔ t.wp (fun _ db' => (u ()).wp post m db') m db :=
  wp_bind t (fun _ => u ()) post m db

theorem wp_seqLeft {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α)
    (u : Unit → DbM eff Db E β) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wp post m db ↔
      t.wp (fun a db' => (u ()).wp (fun _ db'' => post a db'') m db') m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wp post m db ↔ _
  simp only [wp_bind, wp_pure]

theorem wp_ite {eff : Effect} {Db E α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (if c then t else e).wp post m db ↔ (c → t.wp post m db) ∧ (¬ c → e.wp post m db) := by
  by_cases hc : c <;> simp [hc]

theorem wp_mapError {eff : Effect} {Db E E' α : Type} (f : E → E') (t : DbM eff Db E α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (t.mapError f).wp post m db ↔ t.wp post m db := by
  induction t generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK _ k ih =>
    simp only [mapError, wp]
    exact forall_congr' fun id => ih id post db
  | read op k ih => exact ih (op.eval db) post db
  | write _ op k ih => exact ih (op.eval db).1 post (op.eval db).2
  | bothK _ l r k ihl ihr ihk =>
    simp only [mapError, wp]
    constructor
    · intro h
      exact (ihl _ db).mp (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wp_liftQuery {Db E α : Type} (q : QueryME Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wp post m db ↔ q.wp post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) post db
  | write hw _ _ => cases hw
  | bothK _ l r k ihl ihr ihk =>
    simp only [liftQuery, wp_bind, wp]
    constructor
    · intro h
      exact (ihl _ db).mp (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wp_getMoment {eff : Effect} {Db E : Type} (post : Moment → Db → Prop)
    (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db) (E := E)).wp post m db ↔ post m db := .rfl

theorem wp_nowMs {eff : Effect} {Db E : Type} (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wp post m db ↔ post (Int64.ofNat m.now_ms) db := .rfl

theorem wp_freshId {Db E : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db) (E := E)).wp post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wp_both {Db E α β : Type} (l : QueryME Db E α) (r : QueryME Db E β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both l r).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

@[simp] theorem wpTotal_pure {eff : Effect} {Db E α : Type} (a : α) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.pure (eff := eff) (E := E) a).wpTotal post m db ↔ post a db := .rfl

@[simp] theorem wpTotal_abort {eff : Effect} {Db E α : Type} (e : E) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) e).wpTotal post m db ↔ False := .rfl

@[simp] theorem wpTotal_moment {eff : Effect} {Db E α : Type} (k : Moment → DbM eff Db E α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wpTotal post m db ↔ (k m).wpTotal post m db := .rfl

@[simp] theorem wpTotal_freshIdK {eff : Effect} {Db E α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wpTotal post m db ↔ ∀ id : Int64, (k id).wpTotal post m db := .rfl

@[simp] theorem wpTotal_read {eff : Effect} {Db E α β : Type} (op : ReadOp Db β)
    (k : β → DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read op k).wpTotal post m db ↔ (k (op.eval db)).wpTotal post m db := .rfl

@[simp] theorem wpTotal_write {eff : Effect} {Db E α β : Type} (hw : eff = .write)
    (op : WriteOp Db β) (k : β → DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw op k).wpTotal post m db ↔ (k (op.eval db).1).wpTotal post m (op.eval db).2 := .rfl

@[simp] theorem wpTotal_bothK {eff : Effect} {Db E α β γ : Type} (hr : eff = .read) (l : DbM eff Db E β)
    (r : DbM eff Db E γ) (k : β × γ → DbM eff Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (DbM.bothK hr l r k).wpTotal post m db ↔
      l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => (k (a, b)).wpTotal post m db₂) m db₁) m db := .rfl

theorem wpTotal_bind {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α) (f : α → DbM eff Db E β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wpTotal post m db ↔ t.wpTotal (fun a db' => (f a).wpTotal post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wpTotal]
    exact forall_congr' fun id => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | bothK _ l r k ihl ihr ihk =>
    simp only [bind, wpTotal]
    constructor
    · intro h
      exact wpTotal_mono h fun a db₁ h₁ =>
        wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂
    · intro h
      exact wpTotal_mono h fun a db₁ h₁ =>
        wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂

theorem wpTotal_map {eff : Effect} {Db E α β : Type} (f : α → β) (t : DbM eff Db E α)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (f <$> t).wpTotal post m db ↔ t.wpTotal (fun a db' => post (f a) db') m db :=
  wpTotal_bind t (fun a => DbM.pure (f a)) post m db

theorem wpTotal_seq {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α)
    (u : Unit → DbM eff Db E β) (post : β → Db → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wpTotal post m db ↔
      t.wpTotal (fun _ db' => (u ()).wpTotal post m db') m db :=
  wpTotal_bind t (fun _ => u ()) post m db

theorem wpTotal_seqLeft {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α)
    (u : Unit → DbM eff Db E β) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wpTotal post m db ↔
      t.wpTotal (fun a db' => (u ()).wpTotal (fun _ db'' => post a db'') m db') m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wpTotal post m db ↔ _
  simp only [wpTotal_bind, wpTotal_pure]

theorem wpTotal_ite {eff : Effect} {Db E α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (if c then t else e).wpTotal post m db ↔
      (c → t.wpTotal post m db) ∧ (¬ c → e.wpTotal post m db) := by
  by_cases hc : c <;> simp [hc]

theorem wpTotal_mapError {eff : Effect} {Db E E' α : Type} (f : E → E') (t : DbM eff Db E α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (t.mapError f).wpTotal post m db ↔ t.wpTotal post m db := by
  induction t generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK _ k ih =>
    simp only [mapError, wpTotal]
    exact forall_congr' fun id => ih id post db
  | read op k ih => exact ih (op.eval db) post db
  | write _ op k ih => exact ih (op.eval db).1 post (op.eval db).2
  | bothK _ l r k ihl ihr ihk =>
    simp only [mapError, wpTotal]
    constructor
    · intro h
      exact (ihl _ db).mp (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wpTotal_liftQuery {Db E α : Type} (q : QueryME Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wpTotal post m db ↔ q.wpTotal post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) post db
  | write hw _ _ => cases hw
  | bothK _ l r k ihl ihr ihk =>
    simp only [liftQuery, wpTotal_bind, wpTotal]
    constructor
    · intro h
      exact (ihl _ db).mp (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wpTotal_getMoment {eff : Effect} {Db E : Type} (post : Moment → Db → Prop)
    (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db) (E := E)).wpTotal post m db ↔ post m db := .rfl

theorem wpTotal_nowMs {eff : Effect} {Db E : Type} (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wpTotal post m db ↔ post (Int64.ofNat m.now_ms) db := .rfl

theorem wpTotal_freshId {Db E : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db) (E := E)).wpTotal post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wpTotal_both {Db E α β : Type} (l : QueryME Db E α) (r : QueryME Db E β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both l r).wpTotal post m db ↔
      l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

@[simp] theorem wpResult_pure {eff : Effect} {Db E α : Type} (a : α) (postOk : α → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.pure (eff := eff) (E := E) a).wpResult postOk postErr m db ↔ postOk a db := .rfl

@[simp] theorem wpResult_abort {eff : Effect} {Db E α : Type} (e : E) (postOk : α → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.abort (eff := eff) (α := α) e).wpResult postOk postErr m db ↔ postErr e := .rfl

@[simp] theorem wpResult_moment {eff : Effect} {Db E α : Type} (k : Moment → DbM eff Db E α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wpResult postOk postErr m db ↔ (k m).wpResult postOk postErr m db := .rfl

@[simp] theorem wpResult_freshIdK {eff : Effect} {Db E α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wpResult postOk postErr m db ↔
      ∀ id : Int64, (k id).wpResult postOk postErr m db := .rfl

@[simp] theorem wpResult_read {eff : Effect} {Db E α β : Type} (op : ReadOp Db β)
    (k : β → DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.read op k).wpResult postOk postErr m db ↔
      (k (op.eval db)).wpResult postOk postErr m db := .rfl

@[simp] theorem wpResult_write {eff : Effect} {Db E α β : Type} (hw : eff = .write)
    (op : WriteOp Db β) (k : β → DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.write hw op k).wpResult postOk postErr m db ↔
      (k (op.eval db).1).wpResult postOk postErr m (op.eval db).2 := .rfl

@[simp] theorem wpResult_bothK {eff : Effect} {Db E α β γ : Type} (hr : eff = .read) (l : DbM eff Db E β)
    (r : DbM eff Db E γ) (k : β × γ → DbM eff Db E α) (postOk : α → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.bothK hr l r k).wpResult postOk postErr m db ↔
      l.wpResult (fun a db₁ => r.wpResult (fun b db₂ => (k (a, b)).wpResult postOk postErr m db₂)
        postErr m db₁) postErr m db := .rfl

theorem wpResult_bind {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α)
    (f : α → DbM eff Db E β) (postOk : β → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.bind f).wpResult postOk postErr m db ↔
      t.wpResult (fun a db' => (f a).wpResult postOk postErr m db') postErr m db := by
  induction t generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wpResult]
    exact forall_congr' fun id => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | bothK _ l r k ihl ihr ihk =>
    simp only [bind, wpResult]
    constructor
    · intro h
      exact wpResult_mono h (fun a db₁ h₁ =>
        wpResult_mono h₁ (fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂) fun _ he => he) fun _ he => he
    · intro h
      exact wpResult_mono h (fun a db₁ h₁ =>
        wpResult_mono h₁ (fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂) fun _ he => he) fun _ he => he

theorem wpResult_ite {eff : Effect} {Db E α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (if c then t else e).wpResult postOk postErr m db ↔
      (c → t.wpResult postOk postErr m db) ∧ (¬ c → e.wpResult postOk postErr m db) := by
  by_cases hc : c <;> simp [hc]

theorem wpResult_mapError {eff : Effect} {Db E E' α : Type} (f : E → E') (t : DbM eff Db E α)
    (postOk : α → Db → Prop) (postErr : E' → Prop) (m : Moment) (db : Db) :
    (t.mapError f).wpResult postOk postErr m db ↔ t.wpResult postOk (fun e => postErr (f e)) m db := by
  induction t generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m postOk db
  | freshIdK _ k ih =>
    simp only [mapError, wpResult]
    exact forall_congr' fun id => ih id postOk db
  | read op k ih => exact ih (op.eval db) postOk db
  | write _ op k ih => exact ih (op.eval db).1 postOk (op.eval db).2
  | bothK _ l r k ihl ihr ihk =>
    simp only [mapError, wpResult]
    constructor
    · intro h
      exact (ihl _ db).mp (wpResult_mono h (fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpResult_mono h₁ (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mp h₂) fun _ he => he))
        fun _ he => he)
    · intro h
      exact (ihl _ db).mpr (wpResult_mono h (fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpResult_mono h₁ (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mpr h₂) fun _ he => he))
        fun _ he => he)

theorem wpResult_liftQuery {Db E α : Type} (q : QueryME Db E α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (liftQuery q).wpResult postOk postErr m db ↔ q.wpResult postOk postErr m db := by
  induction q generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m postOk db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) postOk db
  | write hw _ _ => cases hw
  | bothK _ l r k ihl ihr ihk =>
    simp only [liftQuery, wpResult_bind, wpResult]
    constructor
    · intro h
      exact (ihl _ db).mp (wpResult_mono h (fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpResult_mono h₁ (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mp h₂) fun _ he => he))
        fun _ he => he)
    · intro h
      exact (ihl _ db).mpr (wpResult_mono h (fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpResult_mono h₁ (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mpr h₂) fun _ he => he))
        fun _ he => he)

theorem wpResult_getMoment {eff : Effect} {Db E : Type} (postOk : Moment → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db) (E := E)).wpResult postOk postErr m db ↔ postOk m db := .rfl

theorem wpResult_nowMs {eff : Effect} {Db E : Type} (postOk : Int64 → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wpResult postOk postErr m db ↔
      postOk (Int64.ofNat m.now_ms) db := .rfl

theorem wpResult_freshId {Db E : Type} (postOk : Int64 → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (freshId (Db := Db) (E := E)).wpResult postOk postErr m db ↔
      ∀ id : Int64, postOk id db := .rfl

theorem wpResult_both {Db E α β : Type} (l : QueryME Db E α) (r : QueryME Db E β)
    (postOk : α × β → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (both l r).wpResult postOk postErr m db ↔
      l.wpResult (fun a db₁ => r.wpResult (fun b db₂ => postOk (a, b) db₂) postErr m db₁)
        postErr m db := .rfl

/-! ### Invariant preservation & indexed write GADT interface (`Cmd`, `TypedStore`, `TypedRunner`) -/

/-- A `DbM` preserves `I` when every committed run from an `I`-satisfying `db` ends in one. -/
def Preserves {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) (I : Db → Prop) : Prop :=
  ∀ m db, I db → t.wp (fun _ db' => I db') m db

/-- Soundness of `Preserves` with respect to `DbM.run` over all fresh-id streams. -/
theorem Preserves.run_ok {eff : Effect} {Db E α : Type} {t : DbM eff Db E α} {I : Db → Prop}
    (hp : t.Preserves I) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hdb : I db) {a : α} {db' : Db} {i' : Nat} (hrun : t.run m ids i db = .ok (a, db', i')) :
    I db' :=
  wp_sound t (fun _ db' => I db') m db (hp m db hdb) ids i a db' i' hrun

/-- **Every read-only `QueryME` preserves every invariant `I` trivially.** -/
theorem QueryM.preserves_all {Db E α : Type} (q : QueryME Db E α) (I : Db → Prop) : q.Preserves I :=
  fun m db hdb => query_wp_const q I m db hdb

/-- Every write command in an indexed GADT `Cmd : Type → Type` preserves `I`. -/
def CmdPreserves {Db E : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnME Db E R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).Preserves I

/-- Every write command in `Cmd` commits without aborting from any `I`-satisfying `db`. -/
def CmdCommits {Db E : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnME Db E R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R) (m : Moment) (db : Db), I db → (runCmd c).commits m db

end DbM

namespace TypedRunnerE

/-- On typed abort, `TypedRunnerE.exec` rolls back and preserves `r.db` identically. -/
theorem exec_abort_preserves_db {Db E : Type} {Cmd : Type → Type} {R : Type}
    (r : TypedRunnerE Db E Cmd) (m : Moment) (cmd : Cmd R) {e : E} {r' : TypedRunnerE Db E Cmd}
    (h : r.exec m cmd = (.aborted e, r')) : r'.db = r.db := by
  unfold exec at h
  cases hrun : (r.handler.run cmd).runMemo m { next := r.nextId } 0 r.db with
  | mk res memo =>
    rw [hrun] at h
    cases res with
    | ok _ => cases h
    | error _ => cases h; rfl

end TypedRunnerE

namespace TableRef

variable {Db K V : Type}

/-! ### `wp`, `wpTotal`, and `wpResult` lemmas for `TableRef` operations -/

theorem wp_get {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wp post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wp_contains {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) (E := E) k).wp post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wp_getMany {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (ks : List K)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) (E := E) ks).wp post m db ↔ post ((t.getMap db).getMany ks) db := .rfl

theorem wp_countWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) (E := E) w).wp post m db ↔
      post ((t.getMap db).countWhere w.eval) db := .rfl

theorem wp_existsWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) (E := E) w).wp post m db ↔
      post ((t.getMap db).existsWhere w.eval) db := .rfl

theorem wp_scanWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) (E := E) w order limit).wp post m db ↔
      post ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

theorem wp_scanKeyset {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) (E := E) w order after? limit).wp post m db ↔
      post ((t.getMap db).scanKeyset w.eval order.before after? (fun c v => c.eval v) limit) db := .rfl

theorem wp_forUpdateSkipLocked {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.forUpdateSkipLocked (E := E) w order limit).wp post m db ↔
      post ((t.getMap db).forUpdateSkipLocked w.eval order.before limit) db := .rfl

theorem wp_sumWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) (E := E) w col).wp post m db ↔
      post ((t.getMap db).sumWhere w.eval col.get) db := .rfl

theorem wp_minWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) (E := E) w col).wp post m db ↔
      post ((t.getMap db).minWhere w.eval col.get) db := .rfl

theorem wp_maxWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) (E := E) w col).wp post m db ↔
      post ((t.getMap db).maxWhere w.eval col.get) db := .rfl

theorem wp_avgWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option (Int64 × Nat) → Db → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) (E := E) w col).wp post m db ↔
      post ((t.getMap db).avgWhere w.eval col.get) db := .rfl

theorem wp_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wp post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).insert (t.codec.key.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.key.keyOf v) v).2) := by
  simp only [insert, DbM.wp_write, DbM.wp_pure, insertOp]
  split <;> rfl

theorem wp_upsert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert (E := E) v).wp post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post true (t.setMap db ((t.getMap db).upsert (t.codec.key.keyOf v) v)) := by
  simp only [upsert, DbM.wp_write, DbM.wp_pure, upsertOp]
  split <;> rfl

theorem wp_replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.replace (E := E) v).wp post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).2) := by
  simp only [replace, DbM.wp_write, DbM.wp_pure, replaceOp]
  split <;> rfl

theorem wp_replaceReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.replaceReturning (E := E) v).wp post m db ↔
      if t.clashes (t.getMap db) v then post none db
      else post ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).2) := by
  simp only [replaceReturning, DbM.wp_write, DbM.wp_pure, replaceReturningOp]
  split <;> rfl

theorem wp_patch {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.patch (E := E) k sets).wp post m db ↔
      post (t.patchMap (t.getMap db) k sets).1.isSome
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

theorem wp_patchReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.patchReturning (E := E) k sets).wp post m db ↔
      post (t.patchMap (t.getMap db) k sets).1
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

theorem wp_updateWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere (E := E) w sets).wp post m db ↔
      if t.updateWhereClashes (t.getMap db) w sets then post [] db
      else post (((t.getMap db).updateWhere w.eval sets.apply).1.mergeSort (OrderBy.pk (t := t.codec.of)).before)
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := by
  simp only [updateWhere, DbM.wp_write, DbM.wp_pure, updateWhereOp]
  split <;> rfl

theorem wp_updateWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhereCount (E := E) w sets).wp post m db ↔
      if t.updateWhereClashes (t.getMap db) w sets then post 0 db
      else post ((t.getMap db).updateWhere w.eval sets.apply).1.length
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := by
  simp only [updateWhereCount, DbM.wp_write, DbM.wp_pure, updateWhereCountOp]
  split <;> rfl

theorem wp_delete {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.delete (E := E) k).wp post m db ↔
      post ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wp_deleteReturning {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning (E := E) k).wp post m db ↔
      post ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wp_deleteWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere (E := E) w).wp post m db ↔
      post (((t.getMap db).deleteWhere w.eval).1.mergeSort (OrderBy.pk (t := t.codec.of)).before)
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wp_deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount (E := E) w).wp post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpTotal_get {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wpTotal post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wpTotal_contains {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) (E := E) k).wpTotal post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wpTotal_getMany {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (ks : List K)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) (E := E) ks).wpTotal post m db ↔ post ((t.getMap db).getMany ks) db := .rfl

theorem wpTotal_countWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) (E := E) w).wpTotal post m db ↔
      post ((t.getMap db).countWhere w.eval) db := .rfl

theorem wpTotal_existsWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) (E := E) w).wpTotal post m db ↔
      post ((t.getMap db).existsWhere w.eval) db := .rfl

theorem wpTotal_scanWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) (E := E) w order limit).wpTotal post m db ↔
      post ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

theorem wpTotal_scanKeyset {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (order : OrderBy t.codec.of)
    (after? : Option (KeysetCursor t.codec.of)) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) (E := E) w order after? limit).wpTotal post m db ↔
      post ((t.getMap db).scanKeyset w.eval order.before after? (fun c v => c.eval v) limit) db := .rfl

theorem wpTotal_forUpdateSkipLocked {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.forUpdateSkipLocked (E := E) w order limit).wpTotal post m db ↔
      post ((t.getMap db).forUpdateSkipLocked w.eval order.before limit) db := .rfl

theorem wpTotal_sumWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (col : ColOf t.codec.of Int64)
    (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) (E := E) w col).wpTotal post m db ↔
      post ((t.getMap db).sumWhere w.eval col.get) db := .rfl

theorem wpTotal_minWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (col : ColOf t.codec.of Int64)
    (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) (E := E) w col).wpTotal post m db ↔
      post ((t.getMap db).minWhere w.eval col.get) db := .rfl

theorem wpTotal_maxWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (col : ColOf t.codec.of Int64)
    (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) (E := E) w col).wpTotal post m db ↔
      post ((t.getMap db).maxWhere w.eval col.get) db := .rfl

theorem wpTotal_avgWhere {eff : Effect} {E : Type} (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (col : ColOf t.codec.of Int64)
    (post : Option (Int64 × Nat) → Db → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) (E := E) w col).wpTotal post m db ↔
      post ((t.getMap db).avgWhere w.eval col.get) db := .rfl

theorem wpTotal_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wpTotal post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).insert (t.codec.key.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.key.keyOf v) v).2) := by
  simp only [insert, DbM.wpTotal_write, DbM.wpTotal_pure, insertOp]
  split <;> rfl

theorem wpTotal_upsert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert (E := E) v).wpTotal post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post true (t.setMap db ((t.getMap db).upsert (t.codec.key.keyOf v) v)) := by
  simp only [upsert, DbM.wpTotal_write, DbM.wpTotal_pure, upsertOp]
  split <;> rfl

theorem wpTotal_replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.replace (E := E) v).wpTotal post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).2) := by
  simp only [replace, DbM.wpTotal_write, DbM.wpTotal_pure, replaceOp]
  split <;> rfl

theorem wpTotal_replaceReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.replaceReturning (E := E) v).wpTotal post m db ↔
      if t.clashes (t.getMap db) v then post none db
      else post ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).2) := by
  simp only [replaceReturning, DbM.wpTotal_write, DbM.wpTotal_pure, replaceReturningOp]
  split <;> rfl

theorem wpTotal_patch {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.patch (E := E) k sets).wpTotal post m db ↔
      post (t.patchMap (t.getMap db) k sets).1.isSome
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

theorem wpTotal_patchReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.patchReturning (E := E) k sets).wpTotal post m db ↔
      post (t.patchMap (t.getMap db) k sets).1
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

theorem wpTotal_updateWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere (E := E) w sets).wpTotal post m db ↔
      if t.updateWhereClashes (t.getMap db) w sets then post [] db
      else post (((t.getMap db).updateWhere w.eval sets.apply).1.mergeSort (OrderBy.pk (t := t.codec.of)).before)
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := by
  simp only [updateWhere, DbM.wpTotal_write, DbM.wpTotal_pure, updateWhereOp]
  split <;> rfl

theorem wpTotal_updateWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhereCount (E := E) w sets).wpTotal post m db ↔
      if t.updateWhereClashes (t.getMap db) w sets then post 0 db
      else post ((t.getMap db).updateWhere w.eval sets.apply).1.length
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := by
  simp only [updateWhereCount, DbM.wpTotal_write, DbM.wpTotal_pure, updateWhereCountOp]
  split <;> rfl

theorem wpTotal_delete {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.delete (E := E) k).wpTotal post m db ↔
      post ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wpTotal_deleteReturning {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning (E := E) k).wpTotal post m db ↔
      post ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wpTotal_deleteWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere (E := E) w).wpTotal post m db ↔
      post (((t.getMap db).deleteWhere w.eval).1.mergeSort (OrderBy.pk (t := t.codec.of)).before)
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpTotal_deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount (E := E) w).wpTotal post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpResult_get {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wpResult postOk postErr m db ↔
      postOk ((t.getMap db).get k) db := .rfl

theorem wpResult_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wpResult postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk ((t.getMap db).insert (t.codec.key.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.key.keyOf v) v).2) := by
  simp only [insert, DbM.wpResult_write, DbM.wpResult_pure, insertOp]
  split <;> rfl

theorem wpResult_upsert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.upsert (E := E) v).wpResult postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk true (t.setMap db ((t.getMap db).upsert (t.codec.key.keyOf v) v)) := by
  simp only [upsert, DbM.wpResult_write, DbM.wpResult_pure, upsertOp]
  split <;> rfl

theorem wpResult_replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.replace (E := E) v).wpResult postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).2) := by
  simp only [replace, DbM.wpResult_write, DbM.wpResult_pure, replaceOp]
  split <;> rfl

theorem wpResult_patch {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (postOk : Bool → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.patch (E := E) k sets).wpResult postOk postErr m db ↔
      postOk (t.patchMap (t.getMap db) k sets).1.isSome
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

theorem wpResult_delete {E : Type} [BEq K] (t : TableRef Db K V) (k : K)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.delete (E := E) k).wpResult postOk postErr m db ↔
      postOk ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

end TableRef

/-! ## `db_wp` tactic: collapses `DbM.wp`, `DbM.wpTotal`, `DbM.wpResult`, and `DbM.commits` directly to `TableMap` goals -/

syntax (name := dbWp) "db_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| db_wp [$defs,*]) => `(tactic|
      (simp only [$defs,*, DbM.commits, DbM.bind_eq, DbM.pure_eq,
        DbM.wp_pure, DbM.wp_abort, DbM.wp_moment, DbM.wp_freshIdK, DbM.wp_read,
        DbM.wp_write, DbM.wp_bothK, DbM.wp_bind, DbM.wp_map, DbM.wp_seq, DbM.wp_seqLeft, DbM.wp_ite,
        DbM.wp_mapError, DbM.wp_liftQuery, DbM.wp_getMoment, DbM.wp_nowMs,
        DbM.wp_freshId, DbM.wp_both,
        DbM.wpTotal_pure, DbM.wpTotal_abort, DbM.wpTotal_moment, DbM.wpTotal_freshIdK,
        DbM.wpTotal_read, DbM.wpTotal_write, DbM.wpTotal_bothK,
        DbM.wpTotal_bind, DbM.wpTotal_map, DbM.wpTotal_seq, DbM.wpTotal_seqLeft, DbM.wpTotal_ite,
        DbM.wpTotal_mapError, DbM.wpTotal_liftQuery, DbM.wpTotal_getMoment, DbM.wpTotal_nowMs, DbM.wpTotal_freshId, DbM.wpTotal_both,
        DbM.wpResult_pure, DbM.wpResult_abort, DbM.wpResult_moment, DbM.wpResult_freshIdK,
        DbM.wpResult_read, DbM.wpResult_write, DbM.wpResult_bothK,
        DbM.wpResult_bind, DbM.wpResult_ite, DbM.wpResult_mapError, DbM.wpResult_liftQuery,
        DbM.wpResult_getMoment, DbM.wpResult_nowMs, DbM.wpResult_freshId,
        DbM.wpResult_both,
        TableRef.wp_get, TableRef.wp_contains, TableRef.wp_getMany, TableRef.wp_countWhere,
        TableRef.wp_existsWhere, TableRef.wp_scanWhere, TableRef.wp_scanKeyset,
        TableRef.wp_forUpdateSkipLocked, TableRef.wp_sumWhere, TableRef.wp_minWhere,
        TableRef.wp_maxWhere, TableRef.wp_avgWhere, TableRef.wp_insert, TableRef.wp_upsert,
        TableRef.wp_replace, TableRef.wp_replaceReturning, TableRef.wp_patch,
        TableRef.wp_patchReturning, TableRef.wp_updateWhere, TableRef.wp_updateWhereCount,
        TableRef.wp_delete, TableRef.wp_deleteReturning, TableRef.wp_deleteWhere,
        TableRef.wp_deleteWhereCount,
        TableRef.wpTotal_get, TableRef.wpTotal_contains, TableRef.wpTotal_getMany,
        TableRef.wpTotal_countWhere, TableRef.wpTotal_existsWhere, TableRef.wpTotal_scanWhere,
        TableRef.wpTotal_scanKeyset, TableRef.wpTotal_forUpdateSkipLocked,
        TableRef.wpTotal_sumWhere, TableRef.wpTotal_minWhere, TableRef.wpTotal_maxWhere,
        TableRef.wpTotal_avgWhere, TableRef.wpTotal_insert, TableRef.wpTotal_upsert,
        TableRef.wpTotal_replace, TableRef.wpTotal_replaceReturning, TableRef.wpTotal_patch,
        TableRef.wpTotal_patchReturning, TableRef.wpTotal_updateWhere,
        TableRef.wpTotal_updateWhereCount, TableRef.wpTotal_delete, TableRef.wpTotal_deleteReturning,
        TableRef.wpTotal_deleteWhere, TableRef.wpTotal_deleteWhereCount,
        TableRef.wpResult_get, TableRef.wpResult_insert, TableRef.wpResult_upsert,
        TableRef.wpResult_replace, TableRef.wpResult_patch, TableRef.wpResult_delete,
        implies_true, and_true, true_and, ite_self];
       try simp (discharger := decide) only [TableRef.clashes_eq_false_of_no_unique,
         TableRef.updateWhereClashes_eq_false_of_no_unique, TableRef.patchMap_of_no_unique,
         Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.not_false, Bool.and_true]))
  | `(tactic| db_wp) => `(tactic| db_wp [DbM.bind_eq])

/-! ## SQL-lowering soundness (`TableRef.*_sql_sound`) and whole-program `DbM.runViaSql_eq_run` -/

/-! ### Total preorder, antisymmetry, and permutation-invariance helpers -/

private theorem valueCompare_swap (a b : Value) :
    Value.compare b a = (Value.compare a b).swap := by
  cases a <;> cases b <;> simp only [Value.compare, Value.rank] <;>
    first | exact Std.OrientedOrd.eq_swap | decide

private theorem valueCompare_eq_iff (a b : Value) : Value.compare a b = .eq ↔ a = b := by
  cases a with
  | null => cases b <;> simp [Value.compare, Value.rank]
  | int x =>
    cases b with
    | int y =>
      simp only [Value.compare, Value.int.injEq]
      constructor
      · intro h; exact Int64.toInt_inj.mp (Std.LawfulEqOrd.eq_of_compare h)
      · rintro rfl; exact Std.ReflOrd.compare_self
    | null | bytes _ | text _ | bool _ => simp [Value.compare, Value.rank]
  | bytes x =>
    cases b with
    | bytes y =>
      simp only [Value.compare, Value.bytes.injEq]
      constructor
      · exact Std.LawfulEqOrd.eq_of_compare
      · rintro rfl; exact Std.ReflOrd.compare_self
    | null | int _ | text _ | bool _ => simp [Value.compare, Value.rank]
  | text x =>
    cases b with
    | text y =>
      simp only [Value.compare, Value.text.injEq]
      constructor
      · exact Std.LawfulEqOrd.eq_of_compare
      · rintro rfl; exact Std.ReflOrd.compare_self
    | null | int _ | bytes _ | bool _ => simp [Value.compare, Value.rank]
  | bool x =>
    cases b with
    | bool y => cases x <;> cases y <;> decide
    | null | int _ | bytes _ | text _ => simp [Value.compare, Value.rank]

private theorem valueCompare_rank_le {a b : Value} (h : (Value.compare a b).isLE) :
    a.rank ≤ b.rank := by
  cases a <;> cases b <;> simp [Value.compare, Value.rank] at h ⊢ <;> exact absurd h (by decide)

private theorem valueCompare_of_rank_lt {a b : Value} (h : a.rank < b.rank) :
    Value.compare a b = .lt := by
  cases a <;> cases b <;> simp [Value.rank] at h <;> simp [Value.compare, Value.rank] <;> decide

private theorem valueCompare_trans {a b c : Value} :
    (Value.compare a b).isLE → (Value.compare b c).isLE → (Value.compare a c).isLE := by
  intro h1 h2
  have hab := valueCompare_rank_le h1
  have hbc := valueCompare_rank_le h2
  by_cases hlt : a.rank < c.rank
  · rw [valueCompare_of_rank_lt hlt]; rfl
  · cases a <;> cases b <;> cases c <;>
      first
      | (simp only [Value.rank] at hab hbc hlt; omega)
      | (simp only [Value.compare] at h1 h2 ⊢; exact Std.TransOrd.isLE_trans h1 h2)

private theorem valueCompare_eq_trans {a b c : Value} :
    Value.compare a b = .eq → Value.compare b c = .eq → Value.compare a c = .eq := by
  intro h1 h2
  rw [valueCompare_eq_iff] at h1 h2 ⊢
  exact h1.trans h2

private theorem valueCompare_lt_of_lt_le {a b c : Value} :
    Value.compare a b = .lt → (Value.compare b c).isLE → Value.compare a c = .lt := by
  intro h1 h2
  have hle : (Value.compare a c).isLE := valueCompare_trans (by simp [h1]) h2
  cases h : Value.compare a c with
  | lt => rfl
  | gt => simp [h] at hle
  | eq =>
    have hac : a = c := (valueCompare_eq_iff a c).mp h
    subst hac
    rw [valueCompare_swap, h1] at h2
    simp at h2

private theorem valueCompare_lt_of_le_lt {a b c : Value} :
    (Value.compare a b).isLE → Value.compare b c = .lt → Value.compare a c = .lt := by
  intro h1 h2
  have hle : (Value.compare a c).isLE := valueCompare_trans h1 (by simp [h2])
  cases h : Value.compare a c with
  | lt => rfl
  | gt => simp [h] at hle
  | eq =>
    have hac : a = c := (valueCompare_eq_iff a c).mp h
    subst hac
    rw [valueCompare_swap, h2] at h1
    simp at h1

private theorem compareRows_swap : ∀ (a b : Row), compareRows b a = (compareRows a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [compareRows, valueCompare_swap a b, compareRows_swap as bs, Ordering.swap_then]

private theorem compareRows_eq_iff : ∀ (a b : Row), compareRows a b = .eq ↔ a = b
  | [], [] => by simp [compareRows]
  | [], _ :: _ => by simp [compareRows]
  | _ :: _, [] => by simp [compareRows]
  | a :: as, b :: bs => by
    simp only [compareRows, Ordering.then_eq_eq, valueCompare_eq_iff, compareRows_eq_iff,
      List.cons.injEq]

private theorem compareRows_le_trans :
    ∀ {a b c : Row}, (compareRows a b).isLE → (compareRows b c).isLE → (compareRows a c).isLE
  | [], [], [], _, _ => by simp [compareRows]
  | [], [], _ :: _, _, _ => by simp [compareRows]
  | [], _ :: _, [], _, h2 => by simp [compareRows] at h2
  | [], _ :: _, _ :: _, _, _ => by simp [compareRows]
  | _ :: _, [], _, h1, _ => by simp [compareRows] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [compareRows] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [compareRows] at h1 h2 ⊢
    cases hab : Value.compare a b <;> cases hbc : Value.compare b c
    · rw [valueCompare_lt_of_lt_le hab (by simp [hbc])]; rfl
    · rw [valueCompare_lt_of_lt_le hab (by simp [hbc])]; rfl
    · rw [hbc] at h2; simp at h2
    · rw [valueCompare_lt_of_le_lt (by simp [hab]) hbc]; rfl
    · rw [hab] at h1; rw [hbc] at h2
      rw [valueCompare_eq_trans hab hbc]
      exact compareRows_le_trans h1 h2
    · rw [hbc] at h2; simp at h2
    · rw [hab] at h1; simp at h1
    · rw [hab] at h1; simp at h1
    · rw [hab] at h1; simp at h1

private theorem flipOrder_eq_swap (o : Ordering) : flipOrder o = o.swap := by
  cases o <;> rfl

private theorem compareSpecs_swap (specs : List OrderSpec) (a b : Row) :
    compareSpecs specs b a = (compareSpecs specs a b).swap := by
  induction specs with
  | nil => rfl
  | cons sp rest ih =>
    rw [compareSpecs, compareSpecs, valueCompare_swap, ih]
    cases sp.order
    · simp only [Ordering.swap_then]
    · simp only [flipOrder_eq_swap, Ordering.swap_then, Ordering.swap_swap]

private theorem compareSpecs_le_trans (specs : List OrderSpec) {a b c : Row} :
    (compareSpecs specs a b).isLE → (compareSpecs specs b c).isLE →
    (compareSpecs specs a c).isLE := by
  induction specs with
  | nil => intro _ _; rfl
  | cons sp rest ih =>
    intro h1 h2
    simp only [compareSpecs] at h1 h2 ⊢
    cases ho : sp.order <;> simp only [ho] at h1 h2 ⊢
    · cases hab : Value.compare (a.getD sp.column .null) (b.getD sp.column .null) <;>
        cases hbc : Value.compare (b.getD sp.column .null) (c.getD sp.column .null)
      · rw [valueCompare_lt_of_lt_le hab (by simp only [hbc, Ordering.isLE])]; rfl
      · rw [valueCompare_lt_of_lt_le hab (by simp only [hbc, Ordering.isLE])]; rfl
      · rw [hbc] at h2; simp at h2
      · rw [valueCompare_lt_of_le_lt (by simp only [hab, Ordering.isLE]) hbc]; rfl
      · rw [hab] at h1; rw [hbc] at h2
        rw [valueCompare_eq_trans hab hbc]; exact ih h1 h2
      · rw [hbc] at h2; simp at h2
      · rw [hab] at h1; simp at h1
      · rw [hab] at h1; simp at h1
      · rw [hab] at h1; simp at h1
    · cases hab : Value.compare (b.getD sp.column .null) (a.getD sp.column .null) <;>
        cases hbc : Value.compare (c.getD sp.column .null) (b.getD sp.column .null) <;>
        (have hab' : Value.compare (a.getD sp.column .null) (b.getD sp.column .null) =
            (Value.compare (b.getD sp.column .null) (a.getD sp.column .null)).swap :=
          valueCompare_swap _ _
         have hbc' : Value.compare (b.getD sp.column .null) (c.getD sp.column .null) =
            (Value.compare (c.getD sp.column .null) (b.getD sp.column .null)).swap :=
          valueCompare_swap _ _
         have hac' : Value.compare (a.getD sp.column .null) (c.getD sp.column .null) =
            (Value.compare (c.getD sp.column .null) (a.getD sp.column .null)).swap :=
          valueCompare_swap _ _)
      · have hle_ba : (Value.compare (b.getD sp.column .null) (a.getD sp.column .null)).isLE := by rw [hab]; rfl
        have hca := valueCompare_lt_of_lt_le hbc hle_ba
        rw [hac', hca]; rfl
      · have hle_cb : (Value.compare (c.getD sp.column .null) (b.getD sp.column .null)).isLE := by rw [hbc]; rfl
        have hca := valueCompare_lt_of_le_lt hle_cb hab
        rw [hac', hca]; rfl
      · rw [hbc', hbc] at h2; simp [flipOrder] at h2
      · have hle_ba : (Value.compare (b.getD sp.column .null) (a.getD sp.column .null)).isLE := by rw [hab]; rfl
        have hca := valueCompare_lt_of_lt_le hbc hle_ba
        rw [hac', hca]; rfl
      · have hca := valueCompare_eq_trans hbc hab
        rw [hab', hab] at h1; rw [hbc', hbc] at h2
        rw [hac', hca]; exact ih h1 h2
      · rw [hbc', hbc] at h2; simp [flipOrder] at h2
      · rw [hab', hab] at h1; simp [flipOrder] at h1
      · rw [hab', hab] at h1; simp [flipOrder] at h1
      · rw [hab', hab] at h1; simp [flipOrder] at h1

private theorem compareBy_swap (specs : List OrderSpec) (tbl : Table) (a b : Row) :
    RichScan.compareBy specs tbl b a = (RichScan.compareBy specs tbl a b).swap := by
  rw [RichScan.compareBy_eq_compareSpecs, RichScan.compareBy_eq_compareSpecs,
    compareSpecs_swap, compareRows_swap, Ordering.swap_then]

private theorem compareBy_le_trans (specs : List OrderSpec) (tbl : Table) {a b c : Row}
    (h1 : (RichScan.compareBy specs tbl a b).isLE)
    (h2 : (RichScan.compareBy specs tbl b c).isLE) :
    (RichScan.compareBy specs tbl a c).isLE := by
  simp only [RichScan.compareBy_eq_compareSpecs] at h1 h2 ⊢
  cases hab : compareSpecs specs a b <;> cases hbc : compareSpecs specs b c
  · have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    cases hac : compareSpecs specs a c with
    | lt => rfl
    | gt => simp [hac] at hle
    | eq =>
      have hba : (compareSpecs specs b a).isLE := by
        have hca : (compareSpecs specs c a).isLE := by rw [compareSpecs_swap, hac]; rfl
        exact compareSpecs_le_trans specs hle_bc hca
      rw [compareSpecs_swap, hab] at hba; simp at hba
  · have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    cases hac : compareSpecs specs a c with
    | lt => rfl
    | gt => simp [hac] at hle
    | eq =>
      have hba : (compareSpecs specs b a).isLE := by
        have hca : (compareSpecs specs c a).isLE := by rw [compareSpecs_swap, hac]; rfl
        exact compareSpecs_le_trans specs hle_bc hca
      rw [compareSpecs_swap, hab] at hba; simp at hba
  · rw [hbc] at h2; simp at h2
  · have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    cases hac : compareSpecs specs a c with
    | lt => rfl
    | gt => simp [hac] at hle
    | eq =>
      have hcb : (compareSpecs specs c b).isLE := by
        have hca : (compareSpecs specs c a).isLE := by rw [compareSpecs_swap, hac]; rfl
        exact compareSpecs_le_trans specs hca hle_ab
      rw [compareSpecs_swap, hbc] at hcb; simp at hcb
  · rw [hab] at h1; rw [hbc] at h2
    have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle1 : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    have hle2 : (compareSpecs specs c a).isLE := by
      have hba : (compareSpecs specs b a).isLE := by rw [compareSpecs_swap, hab]; rfl
      have hcb : (compareSpecs specs c b).isLE := by rw [compareSpecs_swap, hbc]; rfl
      exact compareSpecs_le_trans specs hcb hba
    rw [compareSpecs_swap] at hle2
    cases hac : compareSpecs specs a c with
    | lt => rw [hac] at hle2; simp at hle2
    | gt => rw [hac] at hle1; simp at hle1
    | eq => exact compareRows_le_trans h1 h2
  · rw [hbc] at h2; simp at h2
  · rw [hab] at h1; simp at h1
  · rw [hab] at h1; simp at h1
  · rw [hab] at h1; simp at h1

private theorem richScan_before_total (s : RichScan) (a b : Row) :
    (s.before a b || s.before b a) = true := by
  simp only [RichScan.before]
  rw [compareBy_swap s.orderBy s.table a b]
  cases RichScan.compareBy s.orderBy s.table a b <;> rfl

private theorem richScan_before_trans (s : RichScan) (a b c : Row) :
    s.before a b = true → s.before b c = true → s.before a c = true := by
  intro h1 h2
  simp only [RichScan.before] at h1 h2 ⊢
  have h1' : (RichScan.compareBy s.orderBy s.table a b).isLE := by
    cases h : RichScan.compareBy s.orderBy s.table a b <;> simp_all
  have h2' : (RichScan.compareBy s.orderBy s.table b c).isLE := by
    cases h : RichScan.compareBy s.orderBy s.table b c <;> simp_all
  have h3 := compareBy_le_trans s.orderBy s.table h1' h2'
  cases h : RichScan.compareBy s.orderBy s.table a c <;> simp_all

private theorem richScan_before_antisymm (s : RichScan) (a b : Row)
    (h1 : s.before a b = true) (h2 : s.before b a = true) :
    s.table.keyOf a = s.table.keyOf b := by
  simp only [RichScan.before] at h1 h2
  rw [compareBy_swap] at h2
  have heq : RichScan.compareBy s.orderBy s.table a b = .eq := by
    cases h : RichScan.compareBy s.orderBy s.table a b <;> simp_all
  rw [RichScan.compareBy_eq_compareSpecs, Ordering.then_eq_eq] at heq
  exact (compareRows_eq_iff _ _).mp heq.2

private theorem orderBy_before_total {V : Type} {t : TableOf V} (o : OrderBy t) (a b : V) :
    (o.before a b || o.before b a) = true := by
  let s : RichScan := { table := t.table, orderBy := o.specs }
  have h1 := o.before_eq_richScan s rfl rfl a b
  have h2 := o.before_eq_richScan s rfl rfl b a
  rw [← h1, ← h2]
  exact richScan_before_total s (t.toRow a) (t.toRow b)

private theorem orderBy_before_trans {V : Type} {t : TableOf V} (o : OrderBy t) (a b c : V) :
    o.before a b = true → o.before b c = true → o.before a c = true := by
  let s : RichScan := { table := t.table, orderBy := o.specs }
  have h1 := o.before_eq_richScan s rfl rfl a b
  have h2 := o.before_eq_richScan s rfl rfl b c
  have h3 := o.before_eq_richScan s rfl rfl a c
  rw [← h1, ← h2, ← h3]
  exact richScan_before_trans s (t.toRow a) (t.toRow b) (t.toRow c)

private theorem orderBy_before_antisymm {V : Type} {t : TableOf V} (o : OrderBy t) (a b : V)
    (h1 : o.before a b = true) (h2 : o.before b a = true) :
    t.table.keyOf (t.toRow a) = t.table.keyOf (t.toRow b) := by
  let s : RichScan := { table := t.table, orderBy := o.specs }
  rw [← o.before_eq_richScan s rfl rfl a b] at h1
  rw [← o.before_eq_richScan s rfl rfl b a] at h2
  exact richScan_before_antisymm s (t.toRow a) (t.toRow b) h1 h2

/-- Two lists that are permutations of each other, have distinct keys, and are both sorted by a
key-antisymmetric comparator are identically equal. -/
private theorem eq_of_sorted_perm {α : Type} {le : α → α → Bool} {key : α → Row}
    (hanti : ∀ a b, le a b = true → le b a = true → key a = key b)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂)
    (hnd : (l₁.map key).Nodup)
    (hs₁ : l₁.Pairwise (fun a b => le a b = true))
    (hs₂ : l₂.Pairwise (fun a b => le a b = true)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hperm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => cases hperm.symm.nil_eq
    | cons b t₂ =>
      have hne_key : ∀ x ∈ t₁, key a ≠ key x := by
        intro x hx heq
        exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)
      have hab : a = b := by
        have ha_in : a ∈ b :: t₂ := hperm.subset List.mem_cons_self
        have hb_in : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_in with rfl | ha_t₂
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_t₁
          · rfl
          · have hle1 : le a b = true := (List.pairwise_cons.mp hs₁).1 b hb_t₁
            have hle2 : le b a = true := (List.pairwise_cons.mp hs₂).1 a ha_t₂
            exact absurd (hanti a b hle1 hle2) (hne_key b hb_t₁)
      subst hab
      congr 1
      exact ih hperm.cons_inv (List.nodup_cons.mp hnd).2
        (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2

private theorem mergeSort_perm_eq {α : Type} {le : α → α → Bool} {key : α → Row}
    (htot : ∀ a b, (le a b || le b a) = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b, le a b = true → le b a = true → key a = key b)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (hnd : (l₁.map key).Nodup) :
    l₁.mergeSort le = l₂.mergeSort le := by
  have hp₁ := List.mergeSort_perm l₁ le
  have hp₂ := List.mergeSort_perm l₂ le
  have hperm' : (l₁.mergeSort le).Perm (l₂.mergeSort le) := (hp₁.trans hperm).trans hp₂.symm
  have hnd' : ((l₁.mergeSort le).map key).Nodup := (hp₁.map key).nodup_iff.mpr hnd
  have hs₁ : (l₁.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le) (fun a b c h1 h2 => htrans a b c h1 h2)
      (fun a b => by simpa using htot a b) l₁
  have hs₂ : (l₂.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le) (fun a b c h1 h2 => htrans a b c h1 h2)
      (fun a b => by simpa using htot a b) l₂
  exact eq_of_sorted_perm hanti hperm' hnd' hs₁ hs₂

private theorem mergeSort_richScan_map_toRow {V : Type} {t : TableOf V}
    (s : RichScan) (o : OrderBy t) (ht : s.table = t.table) (ho : s.orderBy = o.specs)
    {rs : List Row} {vs : List V}
    (hperm : rs.Perm (vs.map t.toRow))
    (hnd : (vs.map fun v => t.table.keyOf (t.toRow v)).Nodup) :
    rs.mergeSort s.before = (vs.mergeSort o.before).map t.toRow := by
  have hp_rs := List.mergeSort_perm rs s.before
  have hp_vs := List.mergeSort_perm vs o.before
  have hperm' : (rs.mergeSort s.before).Perm ((vs.mergeSort o.before).map t.toRow) :=
    (hp_rs.trans hperm).trans (hp_vs.symm.map t.toRow)
  have hnd_vs : (rs.map s.table.keyOf).Nodup := by
    rw [ht]
    have hmap : (vs.map t.toRow).map t.table.keyOf = vs.map (fun v => t.table.keyOf (t.toRow v)) := by
      simp [List.map_map, Function.comp_def]
    exact (hperm.map t.table.keyOf).nodup_iff.mpr (hmap ▸ hnd)
  have hnd' : ((rs.mergeSort s.before).map s.table.keyOf).Nodup :=
    (hp_rs.map s.table.keyOf).nodup_iff.mpr hnd_vs
  have hs₁ : (rs.mergeSort s.before).Pairwise (fun a b => s.before a b = true) :=
    List.pairwise_mergeSort (le := s.before) (fun a b c h1 h2 => richScan_before_trans s a b c h1 h2)
      (fun a b => by simpa using richScan_before_total s a b) rs
  have hs_vs : (vs.mergeSort o.before).Pairwise (fun a b => o.before a b = true) :=
    List.pairwise_mergeSort (le := o.before) (fun a b c h1 h2 => orderBy_before_trans o a b c h1 h2)
      (fun a b => by simpa using orderBy_before_total o a b) vs
  have hs₂ : ((vs.mergeSort o.before).map t.toRow).Pairwise (fun a b => s.before a b = true) :=
    List.pairwise_map.mpr (hs_vs.imp fun h => by rw [o.before_eq_richScan s ht ho]; exact h)
  exact eq_of_sorted_perm (richScan_before_antisymm s) hperm' hnd' hs₁ hs₂

private theorem foldl_perm {α β : Type} (f : β → α → β)
    (hcomm : ∀ acc a b, f (f acc a) b = f (f acc b) a)
    {l₁ l₂ : List α} (h : l₁.Perm l₂) (init : β) :
    l₁.foldl f init = l₂.foldl f init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih _
  | swap x y l => simp only [List.foldl_cons, hcomm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ init).trans (ih₂ init)

private theorem int64_add_right_comm (acc a b : Int64) : acc + a + b = acc + b + a := by
  rw [Int64.add_assoc, Int64.add_comm a b, ← Int64.add_assoc]

private def minInt64Step (acc : Option Int64) (x : Int64) : Option Int64 :=
  match acc with
  | none => some x
  | some c => some (if x < c then x else c)

private theorem minInt64Step_right_comm (acc : Option Int64) (a b : Int64) :
    minInt64Step (minInt64Step acc a) b = minInt64Step (minInt64Step acc b) a := by
  cases acc with
  | none =>
    simp only [minInt64Step, Option.some.injEq]
    by_cases h1 : b < a <;> by_cases h2 : a < b
    · rw [Int64.lt_iff_toInt_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      rw [Int64.lt_iff_toInt_lt] at h1 h2
      exact Int64.toInt_inj.mp (by omega)
  | some c =>
    simp only [minInt64Step, Option.some.injEq]
    by_cases h1 : a < c <;> by_cases h2 : b < c <;> by_cases h3 : b < a <;> by_cases h4 : a < b <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      simp only [Int64.lt_iff_toInt_lt] at h1 h2 h3 h4 <;>
      first | rfl | (exact Int64.toInt_inj.mp (by omega)) | omega

private def maxInt64Step (acc : Option Int64) (x : Int64) : Option Int64 :=
  match acc with
  | none => some x
  | some c => some (if c < x then x else c)

private theorem maxInt64Step_right_comm (acc : Option Int64) (a b : Int64) :
    maxInt64Step (maxInt64Step acc a) b = maxInt64Step (maxInt64Step acc b) a := by
  cases acc with
  | none =>
    simp only [maxInt64Step, Option.some.injEq]
    by_cases h1 : a < b <;> by_cases h2 : b < a
    · rw [Int64.lt_iff_toInt_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      rw [Int64.lt_iff_toInt_lt] at h1 h2
      exact Int64.toInt_inj.mp (by omega)
  | some c =>
    simp only [maxInt64Step, Option.some.injEq]
    by_cases h1 : c < a <;> by_cases h2 : c < b <;> by_cases h3 : a < b <;> by_cases h4 : b < a <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      simp only [Int64.lt_iff_toInt_lt] at h1 h2 h3 h4 <;>
      first | rfl | (exact Int64.toInt_inj.mp (by omega)) | omega

/-! ### Physical `Db` and `Table` helper lemmas -/

theorem db_holds_setRows (db : Db) (name : String) (rows : List Row) (n : String) :
    (db.setRows name rows).holds n = db.holds n := by
  simp only [Db.holds, Db.setRows, List.any_map]
  generalize db.tables = l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.any_cons, Function.comp_apply, ih]
    cases p.1 == name <;> rfl

theorem Db.rows_setRows_same (db : Db) (name : String) (rows : List Row)
    (h : db.holds name = true) :
    (db.setRows name rows).rows name = rows := by
  simp only [Db.rows, Db.setRows]
  simp only [Db.holds] at h
  generalize db.tables = l at h ⊢
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨n, rs⟩
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.map_cons]
    by_cases hne : n = name
    · subst hne; simp
    · have h1 : (n == name) = false := beq_eq_false_iff_ne.mpr hne
      have h2 : (name == n) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, h2]
      exact ih (h.resolve_left hne)

theorem Db.rows_setRows_other (db : Db) (name : String) (rows : List Row) {n : String}
    (hne : n ≠ name) :
    (db.setRows name rows).rows n = db.rows n := by
  simp only [Db.rows, Db.setRows]
  generalize db.tables = l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, rs⟩
    simp only [List.map_cons]
    by_cases hm : m = name
    · subst hm
      have h1 : (n == m) = false := beq_eq_false_iff_ne.mpr hne
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons, h1]
      exact ih
    · have h1 : (m == name) = false := beq_eq_false_iff_ne.mpr hm
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      cases n == m
      · exact ih
      · rfl

theorem Table.clashes_perm (t : Table) {rs₁ rs₂ : List Row} (h : rs₁.Perm rs₂) (r : Row) :
    t.clashes rs₁ r = t.clashes rs₂ r := by
  unfold Table.clashes
  congr 1
  funext i
  congr 1
  exact h.any_eq

theorem Table.insertSorted_perm (t : Table) (r : Row) (rows : List Row) :
    (t.insertSorted r rows).Perm (r :: rows) := by
  induction rows with
  | nil => exact List.Perm.refl _
  | cons x rest ih =>
    simp only [Table.insertSorted]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap r x rest)

theorem KeyOf.encode_inj {V K : Type} {t : TableOf V} (key : KeyOf t K) {k₁ k₂ : K}
    (h : key.encode k₁ = key.encode k₂) : k₁ = k₂ := by
  have hd := key.decode_encode k₁
  rw [h, key.decode_encode] at hd
  exact Option.some.inj hd.symm

theorem KeyOf.keyOf_setClause {V K : Type} {t : TableOf V} (key : KeyOf t K)
    (sets : SetClause t) (v : V) :
    key.keyOf (sets.apply v) = key.keyOf v := by
  apply key.encode_inj
  rw [key.encode_keyOf, key.encode_keyOf]
  exact sets.apply_preserves_key v

private theorem decodeRows_map_toRow {V : Type} (of : TableOf V) (vs : List V) :
    TableRef.decodeRows of (vs.map of.toRow) = .ok vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, TableRef.decodeRows, TableRef.decodeRow, of.ofRow_toRow, ih]
    rfl

private theorem decodeRows_perm_toRow {V : Type} (of : TableOf V) {rs : List Row} {vs : List V}
    (hperm : rs.Perm (vs.map of.toRow)) :
    ∃ vs', TableRef.decodeRows of rs = .ok vs' ∧ vs'.Perm vs := by
  induction rs generalizing vs with
  | nil =>
    have hnil : vs.map of.toRow = [] := (List.Perm.nil_eq hperm).symm
    have hvs : vs = [] := List.map_eq_nil_iff.mp hnil
    subst hvs
    exact ⟨[], rfl, List.Perm.refl _⟩
  | cons r rest ih =>
    have hr_mem : r ∈ vs.map of.toRow := hperm.subset List.mem_cons_self
    obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hr_mem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv_mem
    have hperm_vs : (l₁ ++ v :: l₂).Perm (v :: (l₁ ++ l₂)) := List.perm_middle
    have hperm_rest : rest.Perm ((l₁ ++ l₂).map of.toRow) := by
      have h1 : (of.toRow v :: rest).Perm (of.toRow v :: (l₁ ++ l₂).map of.toRow) :=
        hperm.trans (hperm_vs.map of.toRow)
      exact h1.cons_inv
    obtain ⟨vs', hdec, hvs'_perm⟩ := ih hperm_rest
    refine ⟨v :: vs', ?_, (hvs'_perm.cons v).trans hperm_vs.symm⟩
    simp only [TableRef.decodeRows, TableRef.decodeRow, of.ofRow_toRow, hdec]
    rfl

private theorem hasKey_toRow [BEq K] [LawfulBEq K] {V : Type} (c : TableCodec K V)
    (k : K) (v : V) :
    c.of.table.hasKey (c.key.encode k) (c.of.toRow v) = (c.key.keyOf v == k) := by
  simp only [Table.hasKey, ← c.key.encode_keyOf]
  by_cases h : c.key.keyOf v = k
  · subst h; simp
  · have hne : c.key.encode (c.key.keyOf v) ≠ c.key.encode k :=
      fun he => h (c.key.encode_inj he)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem perm_find?_eq_of_unique_match {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (hperm : l₁.Perm l₂)
    (huniq : ∀ a ∈ l₂, ∀ b ∈ l₂, p a = true → p b = true → a = b) :
    l₁.find? p = l₂.find? p := by
  cases h₂ : l₂.find? p with
  | none =>
    cases h₁ : l₁.find? p with
    | none => rfl
    | some a =>
      have ha_mem : a ∈ l₁ := List.mem_of_find?_eq_some h₁
      have ha_p : p a = true := List.find?_some h₁
      have ha_l₂ : a ∈ l₂ := hperm.subset ha_mem
      have hnone := List.find?_eq_none.mp h₂ a ha_l₂
      simp [ha_p] at hnone
  | some b =>
    have hb_mem : b ∈ l₂ := List.mem_of_find?_eq_some h₂
    have hb_p : p b = true := List.find?_some h₂
    cases h₁ : l₁.find? p with
    | none =>
      have hb_l₁ : b ∈ l₁ := hperm.symm.subset hb_mem
      have hnone := List.find?_eq_none.mp h₁ b hb_l₁
      simp [hb_p] at hnone
    | some a =>
      have ha_mem : a ∈ l₂ := hperm.subset (List.mem_of_find?_eq_some h₁)
      have ha_p : p a = true := List.find?_some h₁
      exact congrArg some (huniq a ha_mem b hb_mem ha_p hb_p)

/-! ### `TableRef.Represents` and SQL-soundness predicates -/

/-- Representation relation tying one typed `TableRef` field of `s : S` to its physical table in
a raw SQL database `raw : Db`. -/
structure TableRef.Represents {S K V : Type} (t : TableRef S K V) (s : S) (raw : Db) : Prop where
  /-- The raw database holds table `t.name`. -/
  holds : raw.holds t.name = true
  /-- Every `(k, v)` entry in `t.getMap s` stores `k = t.codec.key.keyOf v`. -/
  keysMatch : ∀ kv ∈ (t.getMap s).entries, kv.1 = t.codec.key.keyOf kv.2
  /-- The raw rows of `t.name` are a permutation of the encoded rows of `t.getMap s`. -/
  rowsPerm : (raw.rows t.name).Perm ((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2)

/-- Frame lemma: mutating a disjoint table `t₂` on both `s` and `raw` preserves `t₁.Represents`. -/
theorem TableRef.Represents.frame {S K₁ V₁ K₂ V₂ : Type}
    {t₁ : TableRef S K₁ V₁} {t₂ : TableRef S K₂ V₂}
    (hdisj : t₁.Disjoint t₂) (hname : t₁.name ≠ t₂.name)
    {s : S} {raw raw' : Db} {m₂ : TableMap K₂ V₂}
    (hr : t₁.Represents s raw)
    (hholds : ∀ n, raw'.holds n = raw.holds n)
    (hrows : ∀ n, n ≠ t₂.name → raw'.rows n = raw.rows n) :
    t₁.Represents (t₂.setMap s m₂) raw' where
  holds := by rw [hholds]; exact hr.holds
  keysMatch := by rw [hdisj]; exact hr.keysMatch
  rowsPerm := by rw [hrows t₁.name hname, hdisj]; exact hr.rowsPerm

/-- A read step `op` is SQL-sound under representation relation `R` if running `op.sql` on any
related `raw` leaves `raw` unchanged and decodes to `op.eval s`. -/
def ReadOp.SqlSound {S α : Type} (R : S → Db → Prop) (op : ReadOp S α) : Prop :=
  ∀ s raw, R s raw →
    ∃ res, op.sql.exec raw = .ok (res, raw) ∧ op.decode res = .ok (op.eval s)

/-- A write step `op` is SQL-sound under representation relation `R` if running `op.sql` on any
related `raw` produces a related post-state `raw'` and decodes to `(op.eval s).1`. -/
def WriteOp.SqlSound {S α : Type} (R : S → Db → Prop) (op : WriteOp S α) : Prop :=
  ∀ s raw, R s raw →
    ∃ res raw', op.sql.exec raw = .ok (res, raw') ∧ op.decode res = .ok (op.eval s).1 ∧
      R (op.eval s).2 raw'

/-- Frame-aware SQL soundness for a write step targeting table `t`: preserves `t.Represents`,
only writes through `t.setMap`, and leaves every other table name in `raw` untouched. -/
def WriteOp.SqlSoundOn {S K V α : Type} (t : TableRef S K V) (op : WriteOp S α) : Prop :=
  ∀ s raw, t.Represents s raw →
    ∃ res raw' m', op.sql.exec raw = .ok (res, raw')
      ∧ op.decode res = .ok (op.eval s).1
      ∧ (op.eval s).2 = t.setMap s m'
      ∧ t.Represents (op.eval s).2 raw'
      ∧ (∀ n, raw'.holds n = raw.holds n)
      ∧ (∀ n, n ≠ t.name → raw'.rows n = raw.rows n)

theorem ReadOp.SqlSound.weaken {S α : Type} {R₁ R₂ : S → Db → Prop} {op : ReadOp S α}
    (himp : ∀ s raw, R₂ s raw → R₁ s raw) (h : op.SqlSound R₁) : op.SqlSound R₂ :=
  fun s raw hr => h s raw (himp s raw hr)

theorem WriteOp.SqlSoundOn.toSqlSound {S K V α : Type} {t : TableRef S K V} {op : WriteOp S α}
    (h : op.SqlSoundOn t) : op.SqlSound t.Represents := by
  intro s raw hr
  obtain ⟨res, raw', _, hsql, hdec, _, hr', _, _⟩ := h s raw hr
  exact ⟨res, raw', hsql, hdec, hr'⟩

/-- Lift a single-table `WriteOp.SqlSoundOn t` to any richer representation `R` whose additional
invariant `P` is preserved by `t.setMap` and by raw mutations limited to `t.name`. -/
theorem WriteOp.SqlSoundOn.lift_conj {S K V α : Type} {t : TableRef S K V} {op : WriteOp S α}
    {P : S → Db → Prop}
    (h : op.SqlSoundOn t)
    (hframe : ∀ s raw raw' m', P s raw → (∀ n, raw'.holds n = raw.holds n) →
      (∀ n, n ≠ t.name → raw'.rows n = raw.rows n) → P (t.setMap s m') raw') :
    op.SqlSound (fun s raw => t.Represents s raw ∧ P s raw) := by
  intro s raw ⟨hr, hp⟩
  obtain ⟨res, raw', m', hsql, hdec, hset, hr', hholds, hrows⟩ := h s raw hr
  refine ⟨res, raw', hsql, hdec, hr', ?_⟩
  rw [hset]
  exact hframe s raw raw' m' hp hholds hrows

/-- Every read and write step reachable along a `DbM` computation is SQL-sound under `R`. -/
def DbM.AllSqlSound {eff : Effect} {S E α : Type} (R : S → Db → Prop) : DbM eff S E α → Prop
  | .pure _ => True
  | .abort _ => True
  | .moment k => ∀ m, (k m).AllSqlSound R
  | .freshIdK _ k => ∀ id, (k id).AllSqlSound R
  | .read op k => op.SqlSound R ∧ ∀ r, (k r).AllSqlSound R
  | .write _ op k => op.SqlSound R ∧ ∀ r, (k r).AllSqlSound R
  | .bothK _ l r k => l.AllSqlSound R ∧ r.AllSqlSound R ∧ ∀ ab, (k ab).AllSqlSound R

namespace DbM

theorem allSqlSound_pure {eff : Effect} {S E α : Type} {R : S → Db → Prop} (a : α) :
    (DbM.pure (eff := eff) (Db := S) (E := E) a).AllSqlSound R := trivial

theorem allSqlSound_abort {eff : Effect} {S E α : Type} {R : S → Db → Prop} (e : E) :
    (DbM.abort (eff := eff) (Db := S) (E := E) (α := α) e).AllSqlSound R := trivial

theorem allSqlSound_getMoment {eff : Effect} {S E : Type} {R : S → Db → Prop} :
    (DbM.getMoment (eff := eff) (Db := S) (E := E)).AllSqlSound R := fun _ => trivial

theorem allSqlSound_nowMs {eff : Effect} {S E : Type} {R : S → Db → Prop} :
    (DbM.nowMs (eff := eff) (Db := S) (E := E)).AllSqlSound R := fun _ => trivial

theorem allSqlSound_freshId {S E : Type} {R : S → Db → Prop} :
    (DbM.freshId (Db := S) (E := E)).AllSqlSound R := fun _ => trivial

theorem allSqlSound_bind {eff : Effect} {S E α β : Type} {R : S → Db → Prop}
    {t : DbM eff S E α} {f : α → DbM eff S E β}
    (ht : t.AllSqlSound R) (hf : ∀ a, (f a).AllSqlSound R) :
    (t.bind f).AllSqlSound R := by
  induction t with
  | pure a => exact hf a
  | abort _ => trivial
  | moment k ih => intro m; exact ih m (ht m) hf
  | freshIdK hw k ih => intro id; exact ih id (ht id) hf
  | read op k ih => exact ⟨ht.1, fun r => ih r (ht.2 r) hf⟩
  | write hw op k ih => exact ⟨ht.1, fun r => ih r (ht.2 r) hf⟩
  | bothK hr l r k _ _ ihk => exact ⟨ht.1, ht.2.1, fun ab => ihk ab (ht.2.2 ab) hf⟩

theorem allSqlSound_both {S E α β : Type} {R : S → Db → Prop}
    {l : QueryME S E α} {r : QueryME S E β}
    (hl : l.AllSqlSound R) (hr : r.AllSqlSound R) :
    (DbM.both l r).AllSqlSound R :=
  ⟨hl, hr, fun _ => trivial⟩

theorem allSqlSound_mapError {eff : Effect} {S E E' α : Type} {R : S → Db → Prop}
    (f : E → E') {t : DbM eff S E α} (ht : t.AllSqlSound R) :
    (t.mapError f).AllSqlSound R := by
  induction t with
  | pure _ => trivial
  | abort _ => trivial
  | moment k ih => intro m; exact ih m (ht m)
  | freshIdK hw k ih => intro id; exact ih id (ht id)
  | read op k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | write hw op k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | bothK hr l r k ihl ihr ihk => exact ⟨ihl ht.1, ihr ht.2.1, fun ab => ihk ab (ht.2.2 ab)⟩

theorem allSqlSound_liftQuery {S E α : Type} {R : S → Db → Prop}
    {q : QueryME S E α} (hq : q.AllSqlSound R) :
    (DbM.liftQuery q).AllSqlSound R := by
  induction q with
  | pure _ => trivial
  | abort _ => trivial
  | moment k ih => intro m; exact ih m (hq m)
  | freshIdK hw _ => nomatch hw
  | read op k ih => exact ⟨hq.1, fun r => ih r (hq.2 r)⟩
  | write hw _ _ => nomatch hw
  | bothK hr l r k ihl ihr ihk =>
    exact allSqlSound_bind (ihl hq.1) fun a =>
      allSqlSound_bind (ihr hq.2.1) fun b => ihk (a, b) (hq.2.2 (a, b))

/-- Whole-program SQL simulation theorem: for any `DbM eff S E α` whose steps are SQL-sound under
representation relation `R`, executing `t` purely via `op.sql` + `op.decode` on any raw database
`raw` representing `s` yields the exact same result, id index, typed abort, and related post-state
as `DbM.run`. -/
theorem runViaSql_eq_run {eff : Effect} {S E α : Type} {R : S → Db → Prop}
    (t : DbM eff S E α) (hs : t.AllSqlSound R)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (s : S) (raw : Db) (hr : R s raw) :
    match t.run m ids i s with
    | .error e => t.runViaSql m ids i raw = .error (.aborted e)
    | .ok (a, s', i') => ∃ raw', t.runViaSql m ids i raw = .ok (a, raw', i') ∧ R s' raw' := by
  induction t generalizing i s raw with
  | pure a => exact ⟨raw, rfl, hr⟩
  | abort e => rfl
  | moment k ih => exact ih m (hs m) i s raw hr
  | freshIdK hw k ih => exact ih (ids i) (hs (ids i)) (i + 1) s raw hr
  | read op k ih =>
    obtain ⟨hop, hk⟩ := hs
    obtain ⟨res, hsql, hdec⟩ := hop s raw hr
    simp only [run, runViaSql, hsql, hdec]
    exact ih (op.eval s) (hk (op.eval s)) i s raw hr
  | write hw op k ih =>
    obtain ⟨hop, hk⟩ := hs
    obtain ⟨res, raw', hsql, hdec, hr'⟩ := hop s raw hr
    simp only [run, runViaSql, hsql, hdec]
    exact ih (op.eval s).1 (hk (op.eval s).1) i (op.eval s).2 raw' hr'
  | bothK hr_eff l r k ihl ihr ihk =>
    obtain ⟨hl_s, hr_s, hk_s⟩ := hs
    have hl := ihl hl_s i s raw hr
    simp only [run, runViaSql]
    cases hl_run : l.run m ids i s with
    | error e =>
      rw [hl_run] at hl
      simp [hl]
    | ok res1 =>
      rcases res1 with ⟨a, s₁, i₁⟩
      rw [hl_run] at hl
      obtain ⟨raw₁, hl_sql, hr₁⟩ := hl
      simp only [hl_sql]
      have hr_ih := ihr hr_s i₁ s₁ raw₁ hr₁
      cases hr_run : r.run m ids i₁ s₁ with
      | error e =>
        rw [hr_run] at hr_ih
        simp [hr_ih]
      | ok res2 =>
        rcases res2 with ⟨b, s₂, i₂⟩
        rw [hr_run] at hr_ih
        obtain ⟨raw₂, hr_sql, hr₂⟩ := hr_ih
        simp only [hr_sql]
        exact ihk (a, b) (hk_s (a, b)) i₂ s₂ raw₂ hr₂

/-- Corollary of `DbM.runViaSql_eq_run` for read-only `QueryME`: `runQueryViaSql` agrees identically
with `runQuery` on both `.ok` values and `.aborted` errors. -/
theorem runQueryViaSql_eq_runQuery {S E α : Type} {R : S → Db → Prop}
    (q : QueryME S E α) (hs : q.AllSqlSound R) (m : Moment) (s : S) (raw : Db) (hr : R s raw) :
    q.runQueryViaSql m raw =
      match q.runQuery m s with
      | .ok a => .ok a
      | .error e => .error (.aborted e) := by
  have h := runViaSql_eq_run q hs m (fun _ => 0) 0 s raw hr
  simp only [runQuery, runQueryViaSql]
  cases hrun : q.run m (fun _ => 0) 0 s with
  | error e =>
    rw [hrun] at h
    simp [h, Except.map]
  | ok res =>
    rcases res with ⟨a, s', i'⟩
    rw [hrun] at h
    obtain ⟨raw', hsql, _⟩ := h
    simp [hsql, Except.map]

end DbM

/-! ### All 24 primitive `TableRef.*_sql_sound` theorems (exact equality, zero `hnoclash`) -/

namespace TableRef

section Primitives

variable {S K V : Type}

private theorem sqlOp_exec_of_valid {o : SqlOp} {raw : Db}
    (hnr : ∀ ts sql ps, o ≠ .rawRead ts sql ps)
    (hv : o.valid = true) (hh : raw.holds o.table.name = true) :
    o.exec raw = .ok (o.toResult (o.onRows (raw.rows o.table.name)).1,
      if o.writes then raw.setRows o.table.name (o.onRows (raw.rows o.table.name)).2 else raw) := by
  cases o <;> simp_all [SqlOp.exec, SqlOp.apply, Except.map]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hnot (hinj b a hfb ▸ hb)

private theorem keys_nodup_toRow {t : TableRef S K V} {s : S} {raw : Db}
    (hr : t.Represents s raw) :
    (((t.getMap s).entries.map Prod.snd).map fun v => t.table.keyOf (t.codec.of.toRow v)).Nodup := by
  have heq :
      (((t.getMap s).entries.map Prod.snd).map fun v => t.table.keyOf (t.codec.of.toRow v)) =
      ((t.getMap s).entries.map Prod.fst).map t.codec.key.encode := by
    have hkeys := hr.keysMatch
    generalize (t.getMap s).entries = l at hkeys ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have h1 : kv.1 = t.codec.key.keyOf kv.2 := hkeys kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.key.keyOf x.2 :=
        fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, ih hrest, h1, t.codec.key.encode_keyOf]
  rw [heq]
  exact nodup_map_inj (fun _ _ h => t.codec.key.encode_inj h) (t.getMap s).nodup

private theorem find?_hasKey_eq [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S} {raw : Db}
    (hr : t.Represents s raw) (k : K) :
    (raw.rows t.name).find? (t.table.hasKey (t.codec.key.encode k)) =
      ((t.getMap s).get k).map t.codec.of.toRow := by
  have huniq : ∀ a ∈ ((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2),
      ∀ b ∈ ((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2),
      t.table.hasKey (t.codec.key.encode k) a = true →
      t.table.hasKey (t.codec.key.encode k) b = true → a = b := by
    intro a ha b hb hka hkb
    obtain ⟨⟨k₁, v₁⟩, hm₁, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨k₂, v₂⟩, hm₂, rfl⟩ := List.mem_map.mp hb
    rw [hasKey_toRow, beq_iff_eq] at hka hkb
    have hk₁ : k₁ = k := (hr.keysMatch (k₁, v₁) hm₁).trans hka
    have hk₂ : k₂ = k := (hr.keysMatch (k₂, v₂) hm₂).trans hkb
    rcases hk₁ with rfl; rcases hk₂ with rfl
    have hv₁ := (TableMap.get_some_iff_mem (t.getMap s) _ v₁).mpr hm₁
    have hv₂ := (TableMap.get_some_iff_mem (t.getMap s) _ v₂).mpr hm₂
    rw [hv₁] at hv₂
    cases hv₂
    rfl
  rw [perm_find?_eq_of_unique_match hr.rowsPerm huniq]
  have hkeys := hr.keysMatch
  simp only [TableMap.get]
  generalize (t.getMap s).entries = l at hkeys ⊢
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    have h1 : kv.1 = t.codec.key.keyOf kv.2 := hkeys kv List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 = t.codec.key.keyOf x.2 :=
      fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.find?_cons, hasKey_toRow, ← h1]
    cases kv.1 == k
    · exact ih hrest
    · rfl

private theorem any_hasKey_eq [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S} {raw : Db}
    (hr : t.Represents s raw) (k : K) :
    (raw.rows t.name).any (t.table.hasKey (t.codec.key.encode k)) =
      (t.getMap s).contains k := by
  have h := find?_hasKey_eq hr k
  rw [TableMap.contains]
  cases hf : (t.getMap s).get k with
  | none =>
    rw [hf] at h
    have hnone := List.find?_eq_none.mp h
    cases ha : (raw.rows t.name).any (t.table.hasKey (t.codec.key.encode k)) with
    | false => rfl
    | true =>
      obtain ⟨r, hrm, hrp⟩ := List.any_eq_true.mp ha
      have := hnone r hrm; simp [hrp] at this
  | some v =>
    rw [hf] at h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp [List.any_eq_true.mpr ⟨_, hm, hp⟩]

private theorem without_perm_delete [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S} {raw : Db}
    (hr : t.Represents s raw) (k : K) :
    (t.table.without (t.codec.key.encode k) (raw.rows t.name)).Perm
      (((t.getMap s).delete k).entries.map fun kv => t.codec.of.toRow kv.2) := by
  unfold Table.without TableMap.delete
  have h1 := hr.rowsPerm.filter (fun r => !t.table.hasKey (t.codec.key.encode k) r)
  have hkeys := hr.keysMatch
  have h2 : (((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).filter
        fun r => !t.table.hasKey (t.codec.key.encode k) r) =
      (((t.getMap s).entries.filter fun kv => !(kv.1 == k)).map fun kv => t.codec.of.toRow kv.2) := by
    generalize (t.getMap s).entries = l at hkeys ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have hk1 : kv.1 = t.codec.key.keyOf kv.2 := hkeys kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.key.keyOf x.2 :=
        fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.filter_cons, hasKey_toRow, ← hk1]
      cases kv.1 == k <;> simp [ih hrest]
  rw [h2] at h1
  exact h1

private theorem clashes_raw_eq {t : TableRef S K V} {s : S} {raw : Db}
    (hr : t.Represents s raw) (v : V) :
    t.table.clashes (raw.rows t.name) (t.codec.of.toRow v) = t.clashes (t.getMap s) v :=
  Table.clashes_perm t.table hr.rowsPerm (t.codec.of.toRow v)

private theorem entries_perm_cons_delete [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K} {v : V}
    (hget : m.get k = some v) :
    m.entries.Perm ((k, v) :: (m.delete k).entries) := by
  have hmem : (k, v) ∈ m.entries := (TableMap.get_some_iff_mem m k v).mp hget
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hnd := m.nodup
  rw [hl] at hnd
  have hnot : k ∉ (l₁ ++ l₂).map Prod.fst := by
    have hpm : (l₁ ++ (k, v) :: l₂).Perm ((k, v) :: (l₁ ++ l₂)) := List.perm_middle
    have hnd' : (((k, v) :: (l₁ ++ l₂)).map Prod.fst).Nodup :=
      (hpm.map Prod.fst).nodup_iff.mp hnd
    exact (List.nodup_cons.mp hnd').1
  have hfilt : (m.delete k).entries = l₁ ++ l₂ := by
    simp only [TableMap.delete, hl, List.filter_append, List.filter_cons, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfl : ∀ l : List (K × V), k ∉ l.map Prod.fst → l.filter (fun kv => !(kv.1 == k)) = l := by
      intro l hnl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnl
        have hne : (x.1 == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnl.1)
        simp [hne, ih hnl.2]
    have hnot1 : k ∉ l₁.map Prod.fst := fun h => hnot (by simp [h])
    have hnot2 : k ∉ l₂.map Prod.fst := fun h => hnot (by simp [h])
    rw [hfl l₁ hnot1, hfl l₂ hnot2]
  rw [hfilt, hl]
  exact List.perm_middle

private theorem map_replace_hasKey_perm [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S}
    {raw : Db} (hr : t.Represents s raw) {k : K} {old v' : V} (hget : (t.getMap s).get k = some old) :
    ((raw.rows t.name).map fun x =>
        if t.table.hasKey (t.codec.key.encode k) x then t.codec.of.toRow v' else x).Perm
      (((t.getMap s).upsert k v').entries.map fun kv => t.codec.of.toRow kv.2) := by
  have hp1 : (raw.rows t.name).Perm
      (t.codec.of.toRow old :: (((t.getMap s).delete k).entries.map fun kv => t.codec.of.toRow kv.2)) :=
    hr.rowsPerm.trans (by simpa [List.map_cons] using (entries_perm_cons_delete hget).map (fun kv => t.codec.of.toRow kv.2))
  have hp2 := hp1.map fun x =>
    if t.table.hasKey (t.codec.key.encode k) x then t.codec.of.toRow v' else x
  have hold_key : k = t.codec.key.keyOf old :=
    hr.keysMatch (k, old) ((TableMap.get_some_iff_mem (t.getMap s) k old).mp hget)
  have hhead : (if t.table.hasKey (t.codec.key.encode k) (t.codec.of.toRow old)
      then t.codec.of.toRow v' else t.codec.of.toRow old) = t.codec.of.toRow v' := by
    simp [hasKey_toRow, ← hold_key]
  have htail : ((((t.getMap s).delete k).entries.map fun kv => t.codec.of.toRow kv.2).map fun x =>
        if t.table.hasKey (t.codec.key.encode k) x then t.codec.of.toRow v' else x) =
      (((t.getMap s).delete k).entries.map fun kv => t.codec.of.toRow kv.2) := by
    have hmem_del : ∀ kv ∈ ((t.getMap s).delete k).entries,
        kv.1 = t.codec.key.keyOf kv.2 ∧ kv.1 ≠ k := by
      intro kv hkv
      simp only [TableMap.delete, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hkv
      exact ⟨hr.keysMatch kv hkv.1, hkv.2⟩
    generalize ((t.getMap s).delete k).entries = l at hmem_del ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have h1 := hmem_del kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.key.keyOf x.2 ∧ x.1 ≠ k :=
        fun x hx => hmem_del x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, hasKey_toRow, ← h1.1, beq_eq_false_iff_ne.mpr h1.2,
        Bool.false_eq_true, ↓reduceIte, ih hrest]
  simp only [List.map_cons, hhead, htail] at hp2
  simpa [TableMap.upsert] using hp2

private theorem richScan_matches_toRow {t : TableRef S K V} (w : WhereClause t.codec.of)
    (after? : Option (KeysetCursor t.codec.of)) (order : OrderBy t.codec.of) (limit : Nat)
    (forUpdate skipLocked : Bool) (v : V) :
    ({ table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
       orderBy := order.specs, limit, forUpdate, skipLocked } : RichScan).matches
      (t.codec.of.toRow v) =
      (w.eval v && match after? with | none => true | some c => c.eval v) := by
  simp only [RichScan.matches, List.all_nil, Bool.true_and, w.sound]
  cases after? with
  | none => simp
  | some c => simp [c.sound]

private theorem filter_perm_where {t : TableRef S K V} {s : S} {raw : Db}
    (hr : t.Represents s raw) (w : WhereClause t.codec.of)
    (after? : Option (KeysetCursor t.codec.of)) (order : OrderBy t.codec.of) (limit : Nat)
    (forUpdate skipLocked : Bool) :
    let sc : RichScan :=
      { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
        orderBy := order.specs, limit, forUpdate, skipLocked }
    let pred v := w.eval v && match after? with | none => true | some c => c.eval v
    (raw.rows t.name |>.filter sc.matches).Perm (((t.getMap s).filter pred).map t.codec.of.toRow) := by
  intro sc pred
  have h1 := hr.rowsPerm.filter sc.matches
  have h2 : (((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).filter sc.matches) =
      (((t.getMap s).filter pred).map t.codec.of.toRow) := by
    simp only [TableMap.filter]
    generalize (t.getMap s).entries = l
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.map_cons, List.filter_cons]
      have hm : sc.matches (t.codec.of.toRow kv.2) = pred kv.2 :=
        richScan_matches_toRow w after? order limit forUpdate skipLocked kv.2
      rw [hm]
      cases pred kv.2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]
  rw [h2] at h1
  exact h1

/-- 1/24: SQL soundness of `TableRef.getOp`. -/
theorem get_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.getOp k).sql.valid = true) :
    (t.getOp k).SqlSound t.Represents := by
  intro s raw hr
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.key.encode k))), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [getOp]) hvalid (by simpa [getOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [getOp, find?_hasKey_eq hr k]
    cases (t.getMap s).get k with
    | none => rfl
    | some v => simp [decodeOptRow, decodeRow, t.codec.of.ofRow_toRow, Except.map]

/-- 2/24: SQL soundness of `TableRef.containsOp`. -/
theorem contains_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.containsOp k).sql.valid = true) :
    (t.containsOp k).SqlSound t.Represents := by
  intro s raw hr
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.key.encode k))), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [containsOp]) hvalid (by simpa [containsOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [containsOp, find?_hasKey_eq hr k, TableMap.contains]
    cases (t.getMap s).get k <;> rfl

private theorem val_compare_eq_iff_public (a b : Value) : (a.compare b == .eq) = (a == b) := by
  cases h : a.compare b with
  | eq =>
    have heq := (valueCompare_eq_iff a b).mp h
    simp [heq]
  | lt =>
    have hne : a ≠ b := fun he => by
      have : a.compare b = .eq := (valueCompare_eq_iff a b).mpr he
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]
  | gt =>
    have hne : a ≠ b := fun he => by
      have : a.compare b = .eq := (valueCompare_eq_iff a b).mpr he
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem key_cols_nonnull {t : Table} (hvalid : t.valid = true) {key : Row}
    (hadm : t.admitsKey key = true) :
    key.length = t.key ∧ ∀ i, i < t.key → key.getD i .null ≠ .null := by
  simp only [Table.valid, Bool.and_eq_true, List.all_eq_true] at hvalid
  simp only [Table.admitsKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hadm
  obtain ⟨⟨hlen, hzip⟩, _⟩ := hadm
  refine ⟨hlen, fun i hi => ?_⟩
  have hreq : t.required i = true := hvalid.1.1.1.2 i (List.mem_range.mpr hi)
  have hkle : t.key ≤ t.columns.length := of_decide_eq_true hvalid.1.1.1.1.2
  have hcol_lt : i < t.columns.length := Nat.lt_of_lt_of_le hi hkle
  simp only [Table.required, List.getElem?_eq_getElem hcol_lt, Option.any_some, Bool.not_eq_true'] at hreq
  have hi_key : i < key.length := hlen ▸ hi
  have hmem_zip : (t.columns[i], key[i]) ∈ (t.columns.take t.key).zip key := by
    have hlt_zip : i < ((t.columns.take t.key).zip key).length := by
      simp [List.length_zip, List.length_take]; omega
    have hget : ((t.columns.take t.key).zip key)[i] = (t.columns[i], key[i]) := by
      simp [List.getElem_zip, List.getElem_take]
    rw [← hget]
    exact List.getElem_mem hlt_zip
  have hc := hzip (t.columns[i], key[i]) hmem_zip
  have hgetD : key.getD i .null = key[i] := by simp [List.getD_eq_getElem?_getD, hi_key]
  rw [hgetD]
  intro hnull
  rw [hnull, Column.admits, hreq] at hc
  cases hc

private theorem keyMatch_holds_iff [BEq K] [LawfulBEq K] {V : Type} (c : TableCodec K V)
    (hvalid : c.of.table.valid = true)
    (hkey : ∀ k, c.of.table.admitsKey (c.key.encode k) = true) (k : K) (v : V) :
    (SqlWhere.ofConds ((c.key.encode k).zipIdx.map fun (val, i) => (i, SqlCond.eq val))).holds
      (c.of.toRow v) = (c.key.keyOf v == k) := by
  have hofConds : ∀ (cs : List (Nat × SqlCond)) (r : Row),
      (SqlWhere.ofConds cs).holds r = cs.all fun (i, cond) => cond.holds (r.getD i .null) := by
    intro cs r
    induction cs with
    | nil => rfl
    | cons p rest ih =>
      cases rest with
      | nil => simp [SqlWhere.ofConds, SqlWhere.holds]
      | cons q qs =>
        simp only [SqlWhere.ofConds, SqlWhere.holds, List.all_cons]
        rw [ih]
        rfl
  rw [hofConds, List.all_map]
  have ⟨hlen_k, _⟩ := key_cols_nonnull hvalid (hkey k)
  have ⟨hlen_v, hnn_v⟩ := key_cols_nonnull hvalid (hkey (c.key.keyOf v))
  have hkey_v : c.key.encode (c.key.keyOf v) = (c.of.toRow v).take c.of.table.key :=
    c.key.encode_keyOf v
  have hget_v : ∀ i, i < c.of.table.key →
      (c.of.toRow v).getD i .null = (c.key.encode (c.key.keyOf v)).getD i .null := by
    intro i hi
    rw [hkey_v]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  by_cases heq : c.key.keyOf v = k
  · subst heq
    simp only [beq_self_eq_true, List.all_eq_true, Function.comp_apply]
    intro p hp
    rcases p with ⟨val, i⟩
    have hzi := List.mem_zipIdx hp
    have hi_lt : i < (c.key.encode (c.key.keyOf v)).length := by omega
    have hval : (c.key.encode (c.key.keyOf v))[i] = val := by simpa using hzi.2.2.symm
    have hi_k : i < c.of.table.key := hlen_v ▸ hi_lt
    simp only [SqlCond.holds, hget_v i hi_k]
    have hgetD : (c.key.encode (c.key.keyOf v)).getD i .null = val := by
      simp [List.getD_eq_getElem?_getD, hi_lt, hval]
    rw [hgetD, val_compare_eq_iff_public]
    have hne : val ≠ .null := by rw [← hgetD]; exact hnn_v i hi_k
    simp [bne_iff_ne, hne]
  · rw [beq_eq_false_iff_ne.mpr heq]
    cases hall : ((c.key.encode k).zipIdx.all
        ((fun (p : Nat × SqlCond) => p.2.holds ((c.of.toRow v).getD p.1 .null)) ∘
          fun (p : Value × Nat) => (p.2, SqlCond.eq p.1))) with
    | false => rfl
    | true =>
      exfalso
      apply heq
      apply c.key.encode_inj
      apply List.ext_getElem (by omega)
      intro i hi₁ hi₂
      have hi_k : i < c.of.table.key := hlen_v ▸ hi₁
      have hmem : ((c.key.encode k)[i], i) ∈ (c.key.encode k).zipIdx := by
        have hlt : i < (c.key.encode k).zipIdx.length := by simp [hi₂]
        have hgi : (c.key.encode k).zipIdx[i] = ((c.key.encode k)[i], i) := by simp
        rw [← hgi]
        exact List.getElem_mem hlt
      have hcond := List.all_eq_true.mp hall _ hmem
      simp only [Function.comp_apply, SqlCond.holds, hget_v i hi_k, val_compare_eq_iff_public,
        Bool.and_eq_true, beq_iff_eq] at hcond
      have hgetD : (c.key.encode (c.key.keyOf v)).getD i .null =
          (c.key.encode (c.key.keyOf v))[i] := by
        simp [List.getD_eq_getElem?_getD, hi₁]
      rw [hgetD] at hcond
      exact hcond.2

private theorem keyInWhere_holds_iff [BEq K] [LawfulBEq K] {V : Type} (c : TableCodec K V)
    (hvalid : c.of.table.valid = true)
    (hkey : ∀ k, c.of.table.admitsKey (c.key.encode k) = true)
    (ks : List K) (v : V) :
    (keyInWhere c ks).holds (c.of.toRow v) = ks.contains (c.key.keyOf v) := by
  unfold keyInWhere
  split
  · next hk1 =>
    have hk_eq : c.of.table.key = 1 := beq_iff_eq.mp hk1
    have ⟨hlen_v, hnn_v⟩ := key_cols_nonnull hvalid (hkey (c.key.keyOf v))
    have h0_lt : 0 < c.of.table.key := by omega
    have hkey_v := c.key.encode_keyOf v
    have hget0 : (c.of.toRow v).getD 0 .null = (c.key.encode (c.key.keyOf v)).getD 0 .null := by
      rw [hkey_v, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp [Table.keyOf, List.getElem?_take_of_lt h0_lt]
    have hne0 : (c.of.toRow v).getD 0 .null ≠ .null := hget0 ▸ hnn_v 0 h0_lt
    have hve : ∃ v0, c.key.encode (c.key.keyOf v) = [v0] := by
      cases hv : c.key.encode (c.key.keyOf v) with
      | nil => rw [hv] at hlen_v; simp at hlen_v; omega
      | cons v0 tl =>
        cases tl with
        | nil => exact ⟨v0, rfl⟩
        | cons _ _ => rw [hv] at hlen_v; simp at hlen_v; omega
    obtain ⟨v0, hv0⟩ := hve
    have hgetv0 : (c.of.toRow v).getD 0 .null = v0 := by rw [hget0, hv0]; rfl
    simp only [SqlWhere.holds, SqlCond.holds, hgetv0]
    have hne_v0 : (v0 != .null) = true := by rw [← hgetv0]; exact bne_iff_ne.mpr hne0
    rw [hne_v0, Bool.true_and]
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have ⟨hlen_k, _⟩ := key_cols_nonnull hvalid (hkey k)
      cases henc : c.key.encode k with
      | nil => rw [henc] at hlen_k; simp at hlen_k; omega
      | cons val tail =>
        cases tail with
        | cons _ _ => rw [henc] at hlen_k; simp at hlen_k; omega
        | nil =>
          simp only [List.filterMap_cons, henc, List.any_cons, List.contains_cons, ih]
          congr 1
          rw [val_compare_eq_iff_public]
          by_cases hkv : c.key.keyOf v = k
          · subst hkv; rw [hv0] at henc; cases henc; simp
          · have hne_enc : v0 ≠ val := fun h => hkv (c.key.encode_inj (by rw [hv0, henc, h]))
            simp [beq_eq_false_iff_ne.mpr hne_enc, beq_eq_false_iff_ne.mpr hkv]
  · cases ks with
    | nil => rfl
    | cons k rest =>
      have hfold : ∀ (acc : SqlWhere) (l : List K),
          (l.foldl (fun a k' =>
              SqlWhere.or a (SqlWhere.ofConds ((c.key.encode k').zipIdx.map fun (val, i) => (i, SqlCond.eq val))))
            acc).holds (c.of.toRow v) =
          (acc.holds (c.of.toRow v) || l.contains (c.key.keyOf v)) := by
        intro acc l
        induction l generalizing acc with
        | nil => simp
        | cons k' rest' ih =>
          simp only [List.foldl_cons, List.contains_cons, ih, SqlWhere.holds,
            keyMatch_holds_iff c hvalid hkey, Bool.or_assoc]
      rw [hfold, keyMatch_holds_iff c hvalid hkey]
      simp

private theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem filter_length_le_keys [BEq K] [LawfulBEq K] {l : List (K × V)}
    (hnd : (l.map Prod.fst).Nodup) (ks : List K) :
    (l.filter fun kv => ks.contains kv.1).length ≤ ks.length := by
  have hnd_f : ((l.filter fun kv => ks.contains kv.1).map Prod.fst).Nodup :=
    TableMap.nodup_filter hnd _
  have hsub : ∀ x ∈ (l.filter fun kv => ks.contains kv.1).map Prod.fst, x ∈ ks := by
    intro x hx
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hx
    exact List.mem_of_elem_eq_true (List.mem_filter.mp hkv).2
  have hle : ((l.filter fun kv => ks.contains kv.1).map Prod.fst).length ≤ ks.length := by
    have hnd_sub : ∀ (a b : List K), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
      intro a
      induction a with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro b hnda hsub_a
        have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnda
        have hx_in : x ∈ b := hsub_a x List.mem_cons_self
        obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hx_in
        have hsub_xs : ∀ y ∈ xs, y ∈ b₁ ++ b₂ := by
          intro y hy
          have hyb := hsub_a y (List.mem_cons_of_mem _ hy)
          simp only [List.mem_append, List.mem_cons] at hyb ⊢
          rcases hyb with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd hy hx_not
          · exact Or.inr h2
        have ih' := ih (b₁ ++ b₂) hxs_nd hsub_xs
        simp only [List.length_cons, List.length_append] at ih' ⊢
        omega
    exact hnd_sub _ ks hnd_f hsub
  simpa using hle

/-- 3/24: SQL soundness of `TableRef.getManyOp`. -/
theorem getMany_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (ks : List K)
    (hvalid : (t.getManyOp ks).sql.valid = true)
    (hkey : ∀ k, t.table.admitsKey (t.codec.key.encode k) = true)
    (hlen : ks.length ≤ Scan.limit_max) :
    (t.getManyOp ks).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := keyInWhere t.codec ks, limit := Scan.limit_max }
  have htbl_valid : t.table.valid = true := by
    simp only [getManyOp, SqlOp.valid, RichScan.valid, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1.1.1
  have hfilt_perm : (raw.rows t.name |>.filter sc.matches).Perm
      (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map fun kv => t.codec.of.toRow kv.2) := by
    have h1 := hr.rowsPerm.filter sc.matches
    have hkeys := hr.keysMatch
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).filter sc.matches) =
        (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map fun kv => t.codec.of.toRow kv.2) := by
      generalize (t.getMap s).entries = l at hkeys ⊢
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        have hk1 : kv.1 = t.codec.key.keyOf kv.2 := hkeys kv List.mem_cons_self
        have hrest : ∀ x ∈ rest, x.1 = t.codec.key.keyOf x.2 :=
          fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.filter_cons]
        have hm : sc.matches (t.codec.of.toRow kv.2) = ks.contains kv.1 := by
          simp only [sc, RichScan.matches, List.all_nil, Bool.true_and, Option.all_none,
            Bool.and_true, keyInWhere_holds_iff t.codec htbl_valid hkey, ← hk1]
        rw [hm]
        cases ks.contains kv.1 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih hrest]
    rw [h2] at h1
    exact h1
  have hrun_len : (raw.rows t.name |>.filter sc.matches).length ≤ Scan.limit_max := by
    rw [hfilt_perm.length_eq, List.length_map]
    exact Nat.le_trans (filter_length_le_keys (t.getMap s).nodup ks) hlen
  have hrun_perm : (sc.run (raw.rows t.name)).Perm
      (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map fun kv => t.codec.of.toRow kv.2) := by
    simp only [RichScan.run]
    have hms := List.mergeSort_perm (raw.rows t.name |>.filter sc.matches) sc.before
    have htake : ((raw.rows t.name |>.filter sc.matches).mergeSort sc.before).take Scan.limit_max =
        (raw.rows t.name |>.filter sc.matches).mergeSort sc.before :=
      List.take_of_length_le (by rw [hms.length_eq]; exact hrun_len)
    rw [htake]
    exact hms.trans hfilt_perm
  have hrun_perm_vs : (sc.run (raw.rows t.name)).Perm
      ((((t.getMap s).entries.filter fun kv => ks.contains kv.1).map Prod.snd).map t.codec.of.toRow) := by
    simpa [List.map_map, Function.comp_def] using hrun_perm
  obtain ⟨vs, hdec, hvs_perm⟩ := decodeRows_perm_toRow t.codec.of hrun_perm_vs
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [getManyOp]) hvalid (by simpa [getManyOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [getManyOp, decodeRowList, hdec, TableMap.getMany]
    change Except.ok (ks.filterMap fun k => vs.find? fun v => t.codec.key.keyOf v == k) = _
    congr 1
    apply filterMap_congr
    intro k hk_mem
    have huniq : ∀ a ∈ (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map Prod.snd),
        ∀ b ∈ (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map Prod.snd),
        (t.codec.key.keyOf a == k) = true → (t.codec.key.keyOf b == k) = true → a = b := by
      intro a ha b hb hka hkb
      obtain ⟨⟨k₁, v₁⟩, hm₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨k₂, v₂⟩, hm₂, rfl⟩ := List.mem_map.mp hb
      have hm₁' := (List.mem_filter.mp hm₁).1
      have hm₂' := (List.mem_filter.mp hm₂).1
      have hk₁ : k₁ = k := (hr.keysMatch _ hm₁').trans (beq_iff_eq.mp hka)
      have hk₂ : k₂ = k := (hr.keysMatch _ hm₂').trans (beq_iff_eq.mp hkb)
      rw [hk₁] at hm₁'; rw [hk₂] at hm₂'
      have hv₁ := (TableMap.get_some_iff_mem (t.getMap s) k v₁).mpr hm₁'
      have hv₂ := (TableMap.get_some_iff_mem (t.getMap s) k v₂).mpr hm₂'
      rw [hv₁] at hv₂; cases hv₂; rfl
    rw [perm_find?_eq_of_unique_match hvs_perm huniq]
    have hkeys := hr.keysMatch
    have hkc : ks.contains k = true := List.elem_eq_true_of_mem hk_mem
    simp only [TableMap.get]
    generalize (t.getMap s).entries = l at hkeys ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have hk1 : kv.1 = t.codec.key.keyOf kv.2 := hkeys kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.key.keyOf x.2 :=
        fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
      simp only [List.filter_cons, List.find?_cons]
      by_cases hkv : kv.1 = k
      · subst hkv
        simp only [hkc, ↓reduceIte, List.map_cons, List.find?_cons, ← hk1, beq_self_eq_true,
          Option.map_some]
      · have hne : (kv.1 == k) = false := beq_eq_false_iff_ne.mpr hkv
        cases ks.contains kv.1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hne, ih hrest]
        | true => simp only [↓reduceIte, List.map_cons, List.find?_cons, ← hk1, hne, ih hrest]

/-- 4/24: SQL soundness of `TableRef.countWhereOp`. -/
theorem countWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (hvalid : (t.countWhereOp w).sql.valid = true) :
    (t.countWhereOp w).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
  refine ⟨.count ((raw.rows t.name).filter sc.matches).length, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [countWhereOp]) hvalid (by simpa [countWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [countWhereOp, decodeCount, TableMap.countWhere]
    have hfp := filter_perm_where hr w none .pk 0 false false
    have hlen := hfp.length_eq
    simp only [List.length_map, TableMap.filter, Bool.and_true] at hlen
    exact congrArg Except.ok hlen

/-- 5/24: SQL soundness of `TableRef.existsWhereOp`. -/
theorem existsWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (hvalid : (t.existsWhereOp w).sql.valid = true) :
    (t.existsWhereOp w).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 1 }
  refine ⟨.bool ((raw.rows t.name).any sc.matches), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [existsWhereOp]) hvalid (by simpa [existsWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [existsWhereOp, decodeBool, TableMap.existsWhere]
    rw [hr.rowsPerm.any_eq, List.any_map]
    congr 1
    generalize (t.getMap s).entries = l
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.any_cons, Function.comp_apply, sc, RichScan.matches, List.all_nil,
        Bool.true_and, Option.all_none, Bool.and_true, w.sound, ih]

private theorem scanCore_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat)
    (forUpdate skipLocked : Bool)
    {s : S} {raw : Db} (hr : t.Represents s raw) :
    let sc : RichScan :=
      { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
        orderBy := order.specs, limit, forUpdate, skipLocked }
    let pred v := w.eval v && match after? with | none => true | some c => c.eval v
    decodeRows t.codec.of (sc.run (raw.rows t.name)) =
      .ok ((t.getMap s).scanInOrder pred order.before limit) := by
  intro sc pred
  have hfp := filter_perm_where hr w after? order limit forUpdate skipLocked
  have hnd_sub : (((t.getMap s).filter pred).map fun v => t.table.keyOf (t.codec.of.toRow v)).Nodup := by
    have hsub : ((t.getMap s).filter pred).Sublist ((t.getMap s).entries.map Prod.snd) := by
      simp only [TableMap.filter]
      exact List.filter_sublist.map Prod.snd
    exact (keys_nodup_toRow hr).sublist (hsub.map _)
  have hms := mergeSort_richScan_map_toRow sc order rfl rfl hfp hnd_sub
  simp only [RichScan.run, TableMap.scanInOrder]
  rw [hms, ← List.map_take, decodeRows_map_toRow]

/-- 6/24: SQL soundness of `TableRef.scanWhereOp`. -/
theorem scanWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max)
    (hvalid : (t.scanWhereOp w order limit).sql.valid = true) :
    (t.scanWhereOp w order limit).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, orderBy := order.specs, limit }
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [scanWhereOp]) hvalid (by simpa [scanWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · have h := scanCore_sql_sound t w order none limit false false hr
    simpa [scanWhereOp, decodeRowList, sc] using h

/-- 7/24: SQL soundness of `TableRef.scanKeysetOp`. -/
theorem scanKeyset_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat)
    (hvalid : (t.scanKeysetOp w order after? limit).sql.valid = true) :
    (t.scanKeysetOp w order after? limit).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan :=
    { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
      orderBy := order.specs, limit }
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [scanKeysetOp]) hvalid (by simpa [scanKeysetOp, SqlOp.table] using hr.holds)]
    rfl
  · have h := scanCore_sql_sound t w order after? limit false false hr
    cases after? <;> simpa [scanKeysetOp, decodeRowList, sc, TableMap.scanKeyset] using h

/-- 8/24: SQL soundness of `TableRef.forUpdateSkipLockedOp`. -/
theorem forUpdateSkipLocked_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max)
    (hvalid : (t.forUpdateSkipLockedOp w order limit).sql.valid = true) :
    (t.forUpdateSkipLockedOp w order limit).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan :=
    { table := t.table, where_ := w.sql, orderBy := order.specs, limit,
      forUpdate := true, skipLocked := true }
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [forUpdateSkipLockedOp]) hvalid (by simpa [forUpdateSkipLockedOp, SqlOp.table] using hr.holds)]
    rfl
  · have h := scanCore_sql_sound t w order none limit true true hr
    simpa [forUpdateSkipLockedOp, decodeRowList, sc, TableMap.forUpdateSkipLocked] using h

private theorem agg_vals_perm (t : TableRef S K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (henc : col.encode = ColumnOf.toValue)
    {s : S} {raw : Db} (hr : t.Represents s raw) :
    let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
    ((raw.rows t.name |>.filter sc.matches).filterMap fun r =>
      match r.getD col.index .null with | .int i => some i | _ => none).Perm
      (((t.getMap s).filter w.eval).map col.get) := by
  intro sc
  have hfp := filter_perm_where hr w none .pk 0 false false
  simp only [Bool.and_true] at hfp
  have hf := hfp.filterMap fun r => match r.getD col.index .null with | .int i => some i | _ => none
  have hmap : (((t.getMap s).filter w.eval).map t.codec.of.toRow).filterMap
      (fun r => match r.getD col.index .null with | .int i => some i | _ => none) =
      ((t.getMap s).filter w.eval).map col.get := by
    generalize ((t.getMap s).filter w.eval) = l
    induction l with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map_cons, List.filterMap_cons, col.get_encode, henc, ColumnOf.toValue_scalar,
        Scalar.toValue_int64, ih]
  rw [hmap] at hf
  exact hf

/-- 9/24: SQL soundness of `TableRef.sumWhereOp`. -/
theorem sumWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64)
    (hvalid : (t.sumWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnOf.toValue := by rfl) :
    (t.sumWhereOp w col).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  refine ⟨.agg (.sum (vals.foldl (· + ·) 0)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [sumWhereOp]) hvalid (by simpa [sumWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [sumWhereOp, TableMap.sumWhere]
    have hp := agg_vals_perm t w col henc hr
    have hf := foldl_perm (· + ·) int64_add_right_comm hp 0
    rw [List.foldl_map] at hf
    exact congrArg Except.ok hf

/-- 10/24: SQL soundness of `TableRef.minWhereOp`. -/
theorem minWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64)
    (hvalid : (t.minWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnOf.toValue := by rfl) :
    (t.minWhereOp w col).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  refine ⟨.agg (.opt (vals.foldl minInt64Step none)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [minWhereOp]) hvalid (by simpa [minWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [minWhereOp, TableMap.minWhere]
    have hp := agg_vals_perm t w col henc hr
    have hf := foldl_perm minInt64Step minInt64Step_right_comm hp none
    rw [List.foldl_map] at hf
    exact congrArg Except.ok hf

/-- 11/24: SQL soundness of `TableRef.maxWhereOp`. -/
theorem maxWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64)
    (hvalid : (t.maxWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnOf.toValue := by rfl) :
    (t.maxWhereOp w col).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  refine ⟨.agg (.opt (vals.foldl maxInt64Step none)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [maxWhereOp]) hvalid (by simpa [maxWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [maxWhereOp, TableMap.maxWhere]
    have hp := agg_vals_perm t w col henc hr
    have hf := foldl_perm maxInt64Step maxInt64Step_right_comm hp none
    rw [List.foldl_map] at hf
    exact congrArg Except.ok hf

/-- 12/24: SQL soundness of `TableRef.avgWhereOp`. -/
theorem avgWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64)
    (hvalid : (t.avgWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnOf.toValue := by rfl) :
    (t.avgWhereOp w col).SqlSound t.Represents := by
  intro s raw hr
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  refine ⟨.agg (.avg (if vals.isEmpty then none else some (vals.foldl (· + ·) 0, vals.length))),
    ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [avgWhereOp]) hvalid (by simpa [avgWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [avgWhereOp, TableMap.avgWhere]
    have hp : vals.Perm (((t.getMap s).filter w.eval).map col.get) := agg_vals_perm t w col henc hr
    have hlen : vals.length = ((t.getMap s).filter w.eval).length := by
      have h := hp.length_eq
      rw [List.length_map] at h
      exact h
    have hemp : vals.isEmpty = ((t.getMap s).filter w.eval).isEmpty := by
      cases h1 : vals.isEmpty <;> cases h2 : ((t.getMap s).filter w.eval).isEmpty <;> try rfl
      · have hz := List.isEmpty_iff_length_eq_zero.mp h2
        have := List.isEmpty_iff_length_eq_zero.mpr (hlen.trans hz); simp_all
      · have hz := List.isEmpty_iff_length_eq_zero.mp h1
        have := List.isEmpty_iff_length_eq_zero.mpr (hlen.symm.trans hz); simp_all
    have hsum : vals.foldl (· + ·) 0 = ((t.getMap s).filter w.eval).foldl (fun acc v => acc + col.get v) 0 := by
      have h := foldl_perm (· + ·) int64_add_right_comm hp 0
      rw [List.foldl_map] at h
      exact h
    rw [hemp, hlen, hsum]

private theorem delete_eq_self_of_not_contains [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (hc : m.contains k = false) : (m.delete k).entries = m.entries := by
  have hnone : m.get k = none := by
    cases h : m.get k with
    | none => rfl
    | some v => simp [TableMap.contains, h] at hc
  have hnotmem : ∀ kv ∈ m.entries, kv.1 ≠ k := by
    intro kv hkv heq
    have hget := (TableMap.get_some_iff_mem m k kv.2).mpr (heq ▸ hkv)
    rw [hnone] at hget; cases hget
  simp only [TableMap.delete]
  generalize m.entries = l at hnotmem ⊢
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    have h1 := hnotmem kv List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 ≠ k := fun x hx => hnotmem x (List.mem_cons_of_mem _ hx)
    simp [beq_eq_false_iff_ne.mpr h1, ih hrest]

private theorem keysMatch_upsert [BEq K] [LawfulBEq K] {t : TableRef S K V} {m : TableMap K V}
    (hk : ∀ kv ∈ m.entries, kv.1 = t.codec.key.keyOf kv.2) {k : K} {v : V}
    (hkv : k = t.codec.key.keyOf v) :
    ∀ kv ∈ (m.upsert k v).entries, kv.1 = t.codec.key.keyOf kv.2 := by
  intro kv hmem
  simp only [TableMap.upsert, List.mem_cons, TableMap.delete, List.mem_filter] at hmem
  rcases hmem with rfl | ⟨hm, _⟩
  · exact hkv
  · exact hk kv hm

/-- 13/24: SQL soundness of `TableRef.insertOp` (exact equality, zero `hnoclash`). -/
theorem insert_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.insertOp v).sql.valid = true) :
    (t.insertOp v).SqlSoundOn t := by
  intro s raw hr
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.of.toRow v))) =
      (t.getMap s).contains (t.codec.key.keyOf v) := by
    rw [← t.codec.key.encode_keyOf]; exact any_hasKey_eq hr (t.codec.key.keyOf v)
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.insertOp v).sql) (raw := raw)
    (by intro _ _ _; simp [insertOp]) hvalid (by simpa [insertOp, SqlOp.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [insertOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
        hany, hcl, hclash]
    · simp [insertOp, decodeBool, hclash]
    · simp [insertOp, hclash]
    · simp only [insertOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    cases hc : (t.getMap s).contains (t.codec.key.keyOf v) with
    | true =>
      refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [insertOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
          hany, hcl, hclashF, hc]
      · simp [insertOp, decodeBool, hclashF, TableMap.insert, hc]
      · simp [insertOp, hclashF, TableMap.insert, hc]
      · simp only [insertOp, hclashF, TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte,
          TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
    | false =>
      let m' := (t.getMap s).upsert (t.codec.key.keyOf v) v
      let rows' := t.table.insertSorted (t.codec.of.toRow v) (raw.rows t.name)
      refine ⟨.bool true, raw.setRows t.name rows', m', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [insertOp, rows', SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
          SqlOp.table, hany, hcl, hclashF, hc]
      · simp [insertOp, decodeBool, hclashF, TableMap.insert, hc]
      · simp [insertOp, hclashF, TableMap.insert, hc, m']
      · simp only [insertOp, hclashF, TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
          rowsPerm := ?_
        }
        rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        have hdel := delete_eq_self_of_not_contains hc
        simp only [TableMap.upsert, List.map_cons, hdel]
        exact (Table.insertSorted_perm t.table _ _).trans (hr.rowsPerm.cons _)
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 14/24: SQL soundness of `TableRef.upsertOp` (exact equality, zero `hnoclash`). -/
theorem upsert_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.upsertOp v).sql.valid = true) :
    (t.upsertOp v).SqlSoundOn t := by
  intro s raw hr
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.upsertOp v).sql) (raw := raw)
    (by intro _ _ _; simp [upsertOp]) hvalid (by simpa [upsertOp, SqlOp.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [upsertOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
        hcl, hclash]
    · simp [upsertOp, decodeBool, hclash]
    · simp [upsertOp, hclash]
    · simp only [upsertOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    let rows' := t.table.insertSorted (t.codec.of.toRow v)
      (t.table.without (t.table.keyOf (t.codec.of.toRow v)) (raw.rows t.name))
    refine ⟨.bool true, raw.setRows t.name rows',
      (t.getMap s).upsert (t.codec.key.keyOf v) v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [upsertOp, rows', SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, hcl, hclashF]
    · simp [upsertOp, decodeBool, hclashF]
    · simp [upsertOp, hclashF]
    · simp only [upsertOp, hclashF, Bool.false_eq_true, ↓reduceIte]
      refine {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
        rowsPerm := ?_
      }
      rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]
      have hw : (t.table.without (t.table.keyOf (t.codec.of.toRow v)) (raw.rows t.name)).Perm
          (((t.getMap s).delete (t.codec.key.keyOf v)).entries.map fun kv => t.codec.of.toRow kv.2) := by
        rw [← t.codec.key.encode_keyOf]
        exact without_perm_delete hr (t.codec.key.keyOf v)
      simp only [rows', TableMap.upsert, List.map_cons]
      exact (Table.insertSorted_perm t.table _ _).trans (hw.cons _)
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 15/24: SQL soundness of `TableRef.replaceOp` (exact equality, zero `hnoclash`). -/
theorem replace_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.replaceOp v).sql.valid = true) :
    (t.replaceOp v).SqlSoundOn t := by
  intro s raw hr
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.of.toRow v))) =
      (t.getMap s).contains (t.codec.key.keyOf v) := by
    rw [← t.codec.key.encode_keyOf]; exact any_hasKey_eq hr (t.codec.key.keyOf v)
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.replaceOp v).sql) (raw := raw)
    (by intro _ _ _; simp [replaceOp]) hvalid (by simpa [replaceOp, SqlOp.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [replaceOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
        hany, hcl, hclash]
    · simp [replaceOp, decodeBool, hclash]
    · simp [replaceOp, hclash]
    · simp only [replaceOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    cases hget : (t.getMap s).get (t.codec.key.keyOf v) with
    | none =>
      have hc : (t.getMap s).contains (t.codec.key.keyOf v) = false := by
        simp [TableMap.contains, hget]
      refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
          hany, hcl, hclashF, hc]
      · simp [replaceOp, decodeBool, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp only [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
    | some old =>
      have hc : (t.getMap s).contains (t.codec.key.keyOf v) = true := by
        simp [TableMap.contains, hget]
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.table.keyOf (t.codec.of.toRow v)) x then t.codec.of.toRow v else x
      refine ⟨.bool true, raw.setRows t.name rows',
        (t.getMap s).upsert (t.codec.key.keyOf v) v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceOp, rows', SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
          SqlOp.table, hany, hcl, hclashF, hc]
      · simp [replaceOp, decodeBool, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp only [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
          rowsPerm := ?_
        }
        rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        simp only [rows', ← t.codec.key.encode_keyOf]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 16/24: SQL soundness of `TableRef.replaceReturningOp` (exact equality, zero `hnoclash`). -/
theorem replaceReturning_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.replaceReturningOp v).sql.valid = true) :
    (t.replaceReturningOp v).SqlSoundOn t := by
  intro s raw hr
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.of.toRow v))) =
      (t.getMap s).contains (t.codec.key.keyOf v) := by
    rw [← t.codec.key.encode_keyOf]; exact any_hasKey_eq hr (t.codec.key.keyOf v)
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.replaceReturningOp v).sql) (raw := raw)
    (by intro _ _ _; simp [replaceReturningOp]) hvalid
    (by simpa [replaceReturningOp, SqlOp.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [replaceReturningOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, hany, hcl, hclash]
    · simp [replaceReturningOp, decodeOptRow, hclash]
    · simp [replaceReturningOp, hclash]
    · simp only [replaceReturningOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    cases hget : (t.getMap s).get (t.codec.key.keyOf v) with
    | none =>
      have hc : (t.getMap s).contains (t.codec.key.keyOf v) = false := by
        simp [TableMap.contains, hget]
      refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceReturningOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
          SqlOp.table, hany, hcl, hclashF, hc]
      · simp [replaceReturningOp, decodeOptRow, hclashF, TableMap.updateReturning, hget]
      · simp [replaceReturningOp, hclashF, TableMap.updateReturning, hget]
      · simp only [replaceReturningOp, hclashF, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
    | some old =>
      have hc : (t.getMap s).contains (t.codec.key.keyOf v) = true := by
        simp [TableMap.contains, hget]
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.table.keyOf (t.codec.of.toRow v)) x then t.codec.of.toRow v else x
      refine ⟨.row (some (t.codec.of.toRow v)), raw.setRows t.name rows',
        (t.getMap s).upsert (t.codec.key.keyOf v) v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceReturningOp, rows', SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
          SqlOp.table, hany, hcl, hclashF, hc]
      · simp [replaceReturningOp, decodeOptRow, decodeRow, t.codec.of.ofRow_toRow, hclashF,
          TableMap.updateReturning, hget, Except.map]
      · simp [replaceReturningOp, hclashF, TableMap.updateReturning, hget]
      · simp only [replaceReturningOp, hclashF, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
          rowsPerm := ?_
        }
        rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        simp only [rows', ← t.codec.key.encode_keyOf]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 17/24: SQL soundness of `TableRef.patchOp` (exact equality, zero `hnoclash`). -/
theorem patch_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (sets : SetClause t.codec.of)
    (hvalid : (t.patchOp k sets).sql.valid = true)
    (hadmits : ∀ v, t.table.admits (t.codec.of.toRow (sets.apply v)) = true) :
    (t.patchOp k sets).SqlSoundOn t := by
  intro s raw hr
  have hfind := find?_hasKey_eq hr k
  have hexec := sqlOp_exec_of_valid (o := (t.patchOp k sets).sql) (raw := raw)
    (by intro _ _ _; simp [patchOp]) hvalid (by simpa [patchOp, SqlOp.table] using hr.holds)
  cases hget : (t.getMap s).get k with
  | none =>
    rw [hget] at hfind
    refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [patchOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table, hfind]
    · simp [patchOp, decodeBool, patchMap, hget]
    · simp [patchOp, patchMap, hget]
    · simp only [patchOp, patchMap, hget, TableRef.set_get]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  | some old =>
    rw [hget] at hfind
    have hcl := clashes_raw_eq hr (sets.apply old)
    have hadm := hadmits old
    by_cases hclash : t.clashes (t.getMap s) (sets.apply old) = true
    · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
          hfind, sets.sound, hadm, hcl, hclash]
      · simp [patchOp, decodeBool, patchMap, hget, hclash]
      · simp [patchOp, patchMap, hget, hclash]
      · simp only [patchOp, patchMap, hget, hclash, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
    · have hclashF : t.clashes (t.getMap s) (sets.apply old) = false := Bool.eq_false_iff.mpr hclash
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.codec.key.encode k) x then t.codec.of.toRow (sets.apply old) else x
      have hk_old : k = t.codec.key.keyOf (sets.apply old) := by
        rw [t.codec.key.keyOf_setClause]
        exact hr.keysMatch (k, old) ((TableMap.get_some_iff_mem (t.getMap s) k old).mp hget)
      refine ⟨.bool true, raw.setRows t.name rows', (t.getMap s).upsert k (sets.apply old),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchOp, rows', SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
          hfind, sets.sound, hadm, hcl, hclashF]
      · simp [patchOp, decodeBool, patchMap, hget, hclashF]
      · simp [patchOp, patchMap, hget, hclashF]
      · simp only [patchOp, patchMap, hget, hclashF, Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch hk_old
          rowsPerm := ?_
        }
        rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 18/24: SQL soundness of `TableRef.patchReturningOp` (exact equality, zero `hnoclash`). -/
theorem patchReturning_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (sets : SetClause t.codec.of)
    (hvalid : (t.patchReturningOp k sets).sql.valid = true)
    (hadmits : ∀ v, t.table.admits (t.codec.of.toRow (sets.apply v)) = true) :
    (t.patchReturningOp k sets).SqlSoundOn t := by
  intro s raw hr
  have hfind := find?_hasKey_eq hr k
  have hexec := sqlOp_exec_of_valid (o := (t.patchReturningOp k sets).sql) (raw := raw)
    (by intro _ _ _; simp [patchReturningOp]) hvalid
    (by simpa [patchReturningOp, SqlOp.table] using hr.holds)
  cases hget : (t.getMap s).get k with
  | none =>
    rw [hget] at hfind
    refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [patchReturningOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
        hfind]
    · simp [patchReturningOp, decodeOptRow, patchMap, hget]
    · simp [patchReturningOp, patchMap, hget]
    · simp only [patchReturningOp, patchMap, hget, TableRef.set_get]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  | some old =>
    rw [hget] at hfind
    have hcl := clashes_raw_eq hr (sets.apply old)
    have hadm := hadmits old
    by_cases hclash : t.clashes (t.getMap s) (sets.apply old) = true
    · refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchReturningOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
          SqlOp.table, hfind, sets.sound, hadm, hcl, hclash]
      · simp [patchReturningOp, decodeOptRow, patchMap, hget, hclash]
      · simp [patchReturningOp, patchMap, hget, hclash]
      · simp only [patchReturningOp, patchMap, hget, hclash, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
    · have hclashF : t.clashes (t.getMap s) (sets.apply old) = false := Bool.eq_false_iff.mpr hclash
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.codec.key.encode k) x then t.codec.of.toRow (sets.apply old) else x
      have hk_old : k = t.codec.key.keyOf (sets.apply old) := by
        rw [t.codec.key.keyOf_setClause]
        exact hr.keysMatch (k, old) ((TableMap.get_some_iff_mem (t.getMap s) k old).mp hget)
      refine ⟨.row (some (t.codec.of.toRow (sets.apply old))), raw.setRows t.name rows',
        (t.getMap s).upsert k (sets.apply old), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchReturningOp, rows', SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
          SqlOp.table, hfind, sets.sound, hadm, hcl, hclashF]
      · simp [patchReturningOp, decodeOptRow, decodeRow, t.codec.of.ofRow_toRow, patchMap, hget,
          hclashF, Except.map]
      · simp [patchReturningOp, patchMap, hget, hclashF]
      · simp only [patchReturningOp, patchMap, hget, hclashF, Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch hk_old
          rowsPerm := ?_
        }
        rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

private theorem updateWhere_core (t : TableRef S K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of)
    (hadmits : ∀ v, t.table.admits (t.codec.of.toRow (sets.apply v)) = true)
    {s : S} {raw : Db} (hr : t.Represents s raw) :
    let sc : RichScan := { table := t.table, conds := [], where_ := w.sql }
    let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
    let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
    let (rs, m') := (t.getMap s).updateWhere w.eval sets.apply
    nextRows.Perm (m'.entries.map fun kv => t.codec.of.toRow kv.2) ∧
    updated.Perm (rs.map t.codec.of.toRow) ∧
    (updated.all t.table.admits && !(updated.any fun r => t.table.clashes nextRows r)) =
      !(t.updateWhereClashes (t.getMap s) w sets) ∧
    (∀ kv ∈ m'.entries, kv.1 = t.codec.key.keyOf kv.2) := by
  intro sc nextRows updated
  have hsc_match : ∀ v, sc.matches (t.codec.of.toRow v) = w.eval v := fun v => by
    simp [sc, RichScan.matches, w.sound]
  have hnext_perm : nextRows.Perm
      (((t.getMap s).updateWhere w.eval sets.apply).2.entries.map fun kv => t.codec.of.toRow kv.2) := by
    have h1 := hr.rowsPerm.map fun r => if sc.matches r then applySets r sets.sql else r
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).map fun r =>
          if sc.matches r then applySets r sets.sql else r) =
        (((t.getMap s).updateWhere w.eval sets.apply).2.entries.map fun kv => t.codec.of.toRow kv.2) := by
      simp only [TableMap.updateWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, hsc_match, sets.sound]
        cases w.eval kv.2 <;> simp [ih]
    rw [h2] at h1
    exact h1
  have hupd_perm : updated.Perm
      (((t.getMap s).updateWhere w.eval sets.apply).1.map t.codec.of.toRow) := by
    have h1 := (hr.rowsPerm.filter sc.matches).map (applySets · sets.sql)
    have h2 : ((((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).filter sc.matches).map
          (applySets · sets.sql)) =
        (((t.getMap s).updateWhere w.eval sets.apply).1.map t.codec.of.toRow) := by
      simp only [TableMap.updateWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, List.filter_cons, hsc_match]
        cases w.eval kv.2 <;> simp [sets.sound, ih]
    rw [h2] at h1
    exact h1
  have hall_adm : updated.all t.table.admits = true := by
    rw [hupd_perm.all_eq, List.all_map]
    simp only [List.all_eq_true, Function.comp_apply, TableMap.updateWhere]
    intro v hv
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hv
    exact hadmits kv.2
  have hcl_eq : (updated.any fun r => t.table.clashes nextRows r) =
      t.updateWhereClashes (t.getMap s) w sets := by
    rw [hupd_perm.any_eq, List.any_map]
    unfold updateWhereClashes
    congr 1
    funext v
    exact Table.clashes_perm t.table hnext_perm (t.codec.of.toRow v)
  have hkeys' : ∀ kv ∈ ((t.getMap s).updateWhere w.eval sets.apply).2.entries,
      kv.1 = t.codec.key.keyOf kv.2 := by
    intro kv hkv
    simp only [TableMap.updateWhere, List.mem_map] at hkv
    obtain ⟨kv₀, hmem₀, hmk⟩ := hkv
    split at hmk
    · subst hmk
      simp only [t.codec.key.keyOf_setClause]
      exact hr.keysMatch kv₀ hmem₀
    · subst hmk
      exact hr.keysMatch kv₀ hmem₀
  exact ⟨hnext_perm, hupd_perm, by simp [hall_adm, hcl_eq], hkeys'⟩

/-- 19/24: SQL soundness of `TableRef.updateWhereOp` (exact equality, zero `hnoclash`). -/
theorem updateWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of)
    (hvalid : (t.updateWhereOp w sets).sql.valid = true)
    (hadmits : ∀ v, t.table.admits (t.codec.of.toRow (sets.apply v)) = true) :
    (t.updateWhereOp w sets).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hnext_perm, hupd_perm, hok_eq, hkeys'⟩ := updateWhere_core t w sets hadmits hr
  have hexec := sqlOp_exec_of_valid (o := (t.updateWhereOp w sets).sql) (raw := raw)
    (by intro _ _ _; simp [updateWhereOp]) hvalid
    (by simpa [updateWhereOp, SqlOp.table] using hr.holds)
  let sc : RichScan := { table := t.table, conds := [], where_ := w.sql }
  let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
  let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
  by_cases hclash : t.updateWhereClashes (t.getMap s) w sets = true
  · refine ⟨.rows [], raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table, ↓reduceIte]
      change Except.ok (SqlResult.rows (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []),
          raw.setRows t.name (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclash]; rfl
    · simp [updateWhereOp, decodeRowList, decodeRows, hclash, Except.map]
    · simp [updateWhereOp, hclash]
    · simp only [updateWhereOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  · have hclashF : t.updateWhereClashes (t.getMap s) w sets = false := Bool.eq_false_iff.mpr hclash
    obtain ⟨vs, hdec, hvs_perm⟩ := decodeRows_perm_toRow t.codec.of hupd_perm
    have hnd_upd : (((t.getMap s).updateWhere w.eval sets.apply).1.map
        fun v => t.table.keyOf (t.codec.of.toRow v)).Nodup := by
      have hsub : (((t.getMap s).entries.filter fun kv => w.eval kv.2).map Prod.snd).Sublist
          ((t.getMap s).entries.map Prod.snd) := List.filter_sublist.map Prod.snd
      have hnd0 := (keys_nodup_toRow hr).sublist (hsub.map _)
      have heq_map :
          (((t.getMap s).updateWhere w.eval sets.apply).1.map fun v => t.table.keyOf (t.codec.of.toRow v)) =
          (((t.getMap s).entries.filter fun kv => w.eval kv.2).map Prod.snd).map
            fun v => t.table.keyOf (t.codec.of.toRow v) := by
        simp only [TableMap.updateWhere, List.map_map, Function.comp_def, sets.apply_preserves_key]
      rw [heq_map]; exact hnd0
    have hsort_eq : vs.mergeSort (OrderBy.pk (t := t.codec.of)).before =
        ((t.getMap s).updateWhere w.eval sets.apply).1.mergeSort
          (OrderBy.pk (t := t.codec.of)).before :=
      mergeSort_perm_eq (orderBy_before_total _) (orderBy_before_trans _)
        (orderBy_before_antisymm _) hvs_perm ((hvs_perm.map _).nodup_iff.mpr hnd_upd)
    refine ⟨.rows updated, raw.setRows t.name nextRows,
      ((t.getMap s).updateWhere w.eval sets.apply).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table, ↓reduceIte]
      change Except.ok (SqlResult.rows (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []),
          raw.setRows t.name (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclashF]; rfl
    · simp only [updateWhereOp, decodeRowList, hclashF, Bool.false_eq_true, ↓reduceIte]
      change (decodeRows t.codec.of updated).map _ = _
      rw [show decodeRows t.codec.of updated = .ok vs from hdec]
      simp [Except.map, hsort_eq]
    · simp [updateWhereOp, hclashF]
    · simp only [updateWhereOp, hclashF, Bool.false_eq_true, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := by rw [t.get_set]; exact hkeys'
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hnext_perm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 20/24: SQL soundness of `TableRef.updateWhereCountOp` (exact equality, zero `hnoclash`). -/
theorem updateWhereCount_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of)
    (hvalid : (t.updateWhereCountOp w sets).sql.valid = true)
    (hadmits : ∀ v, t.table.admits (t.codec.of.toRow (sets.apply v)) = true) :
    (t.updateWhereCountOp w sets).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hnext_perm, hupd_perm, hok_eq, hkeys'⟩ := updateWhere_core t w sets hadmits hr
  have hexec := sqlOp_exec_of_valid (o := (t.updateWhereCountOp w sets).sql) (raw := raw)
    (by intro _ _ _; simp [updateWhereCountOp]) hvalid
    (by simpa [updateWhereCountOp, SqlOp.table] using hr.holds)
  let sc : RichScan := { table := t.table, conds := [], where_ := w.sql }
  let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
  let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
  by_cases hclash : t.updateWhereClashes (t.getMap s) w sets = true
  · refine ⟨.count 0, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereCountOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
        ↓reduceIte]
      change Except.ok (SqlResult.count (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []).length,
          raw.setRows t.name (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclash]; rfl
    · simp [updateWhereCountOp, decodeCount, hclash]
    · simp [updateWhereCountOp, hclash]
    · simp only [updateWhereCountOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn
  · have hclashF : t.updateWhereClashes (t.getMap s) w sets = false := Bool.eq_false_iff.mpr hclash
    have hlen : updated.length = ((t.getMap s).updateWhere w.eval sets.apply).1.length := by
      have h : updated.length = (((t.getMap s).updateWhere w.eval sets.apply).1.map t.codec.of.toRow).length :=
        hupd_perm.length_eq
      exact h.trans (List.length_map ..)
    refine ⟨.count updated.length, raw.setRows t.name nextRows,
      ((t.getMap s).updateWhere w.eval sets.apply).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereCountOp, SqlOp.toResult, SqlOp.onRows, SqlOp.writes, SqlOp.table,
        ↓reduceIte]
      change Except.ok (SqlResult.count (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []).length,
          raw.setRows t.name (if (updated.all t.table.admits &&
            !(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclashF]; rfl
    · simp [updateWhereCountOp, decodeCount, hclashF, hlen]
    · simp [updateWhereCountOp, hclashF]
    · simp only [updateWhereCountOp, hclashF, Bool.false_eq_true, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := by rw [t.get_set]; exact hkeys'
        rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hnext_perm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

private theorem keysMatch_delete [BEq K] {t : TableRef S K V} {m : TableMap K V}
    (hk : ∀ kv ∈ m.entries, kv.1 = t.codec.key.keyOf kv.2) (k : K) :
    ∀ kv ∈ (m.delete k).entries, kv.1 = t.codec.key.keyOf kv.2 := by
  intro kv hmem
  exact hk kv (List.mem_filter.mp hmem).1

/-- 21/24: SQL soundness of `TableRef.deleteOp`. -/
theorem delete_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.deleteOp k).sql.valid = true) :
    (t.deleteOp k).SqlSoundOn t := by
  intro s raw hr
  let rows' := t.table.without (t.codec.key.encode k) (raw.rows t.name)
  refine ⟨.bool ((raw.rows t.name).any (t.table.hasKey (t.codec.key.encode k))),
    raw.setRows t.name rows', (t.getMap s).delete k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [deleteOp]) hvalid (by simpa [deleteOp, SqlOp.table] using hr.holds)]
    rfl
  · simp [deleteOp, decodeBool, any_hasKey_eq hr k, TableMap.deleteReturning, TableMap.contains]
  · simp [deleteOp, TableMap.deleteReturning]
  · simp only [deleteOp, TableMap.deleteReturning]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact keysMatch_delete hr.keysMatch k
      rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact without_perm_delete hr k
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 22/24: SQL soundness of `TableRef.deleteReturningOp`. -/
theorem deleteReturning_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.deleteReturningOp k).sql.valid = true) :
    (t.deleteReturningOp k).SqlSoundOn t := by
  intro s raw hr
  let rows' := t.table.without (t.codec.key.encode k) (raw.rows t.name)
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.key.encode k))),
    raw.setRows t.name rows', (t.getMap s).delete k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [deleteReturningOp]) hvalid (by simpa [deleteReturningOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [deleteReturningOp, find?_hasKey_eq hr k, TableMap.deleteReturning]
    cases (t.getMap s).get k with
    | none => rfl
    | some v => simp [decodeOptRow, decodeRow, t.codec.of.ofRow_toRow, Except.map]
  · simp [deleteReturningOp, TableMap.deleteReturning]
  · simp only [deleteReturningOp, TableMap.deleteReturning]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact keysMatch_delete hr.keysMatch k
      rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact without_perm_delete hr k
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

private theorem deleteWhere_core (t : TableRef S K V) (w : WhereClause t.codec.of)
    {s : S} {raw : Db} (hr : t.Represents s raw) :
    let sc : RichScan := { table := t.table, conds := [], where_ := w.sql }
    let removed := (raw.rows t.name).filter sc.matches
    let kept := (raw.rows t.name).filter (!sc.matches ·)
    let (rs, m') := (t.getMap s).deleteWhere w.eval
    removed.Perm (rs.map t.codec.of.toRow) ∧
    kept.Perm (m'.entries.map fun kv => t.codec.of.toRow kv.2) ∧
    (∀ kv ∈ m'.entries, kv.1 = t.codec.key.keyOf kv.2) := by
  intro sc removed kept
  have hsc_match : ∀ v, sc.matches (t.codec.of.toRow v) = w.eval v := fun v => by
    simp [sc, RichScan.matches, w.sound]
  have hrem_perm : removed.Perm (((t.getMap s).deleteWhere w.eval).1.map t.codec.of.toRow) := by
    have h1 := hr.rowsPerm.filter sc.matches
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).filter sc.matches) =
        (((t.getMap s).deleteWhere w.eval).1.map t.codec.of.toRow) := by
      simp only [TableMap.deleteWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, List.filter_cons, hsc_match]
        cases w.eval kv.2 <;> simp [ih]
    rw [h2] at h1; exact h1
  have hkept_perm : kept.Perm
      (((t.getMap s).deleteWhere w.eval).2.entries.map fun kv => t.codec.of.toRow kv.2) := by
    have h1 := hr.rowsPerm.filter (!sc.matches ·)
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.of.toRow kv.2).filter (!sc.matches ·)) =
        (((t.getMap s).deleteWhere w.eval).2.entries.map fun kv => t.codec.of.toRow kv.2) := by
      simp only [TableMap.deleteWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, List.filter_cons, hsc_match]
        cases w.eval kv.2 <;> simp [ih]
    rw [h2] at h1; exact h1
  have hkeys' : ∀ kv ∈ ((t.getMap s).deleteWhere w.eval).2.entries,
      kv.1 = t.codec.key.keyOf kv.2 := by
    intro kv hkv
    exact hr.keysMatch kv (List.mem_filter.mp hkv).1
  exact ⟨hrem_perm, hkept_perm, hkeys'⟩

/-- 23/24: SQL soundness of `TableRef.deleteWhereOp`. -/
theorem deleteWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (hvalid : (t.deleteWhereOp w).sql.valid = true) :
    (t.deleteWhereOp w).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hrem_perm, hkept_perm, hkeys'⟩ := deleteWhere_core t w hr
  let sc : RichScan := { table := t.table, conds := [], where_ := w.sql }
  let removed := (raw.rows t.name).filter sc.matches
  let kept := (raw.rows t.name).filter (!sc.matches ·)
  obtain ⟨vs, hdec, hvs_perm⟩ := decodeRows_perm_toRow t.codec.of hrem_perm
  have hnd_rem : (((t.getMap s).deleteWhere w.eval).1.map
      fun v => t.table.keyOf (t.codec.of.toRow v)).Nodup := by
    have hsub : ((t.getMap s).deleteWhere w.eval).1.Sublist
        ((t.getMap s).entries.map Prod.snd) := List.filter_sublist.map Prod.snd
    exact (keys_nodup_toRow hr).sublist (hsub.map _)
  have hsort_eq : vs.mergeSort (OrderBy.pk (t := t.codec.of)).before =
      ((t.getMap s).deleteWhere w.eval).1.mergeSort (OrderBy.pk (t := t.codec.of)).before :=
    mergeSort_perm_eq (orderBy_before_total _) (orderBy_before_trans _)
      (orderBy_before_antisymm _) hvs_perm ((hvs_perm.map _).nodup_iff.mpr hnd_rem)
  refine ⟨.rows removed, raw.setRows t.name kept, ((t.getMap s).deleteWhere w.eval).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [deleteWhereOp]) hvalid (by simpa [deleteWhereOp, SqlOp.table] using hr.holds)]
    rfl
  · simp only [deleteWhereOp, decodeRowList]
    change (decodeRows t.codec.of removed).map _ = _
    rw [show decodeRows t.codec.of removed = .ok vs from hdec]
    simp [Except.map, hsort_eq]
  · simp [deleteWhereOp]
  · simp only [deleteWhereOp]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact hkeys'
      rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hkept_perm
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-- 24/24: SQL soundness of `TableRef.deleteWhereCountOp`. -/
theorem deleteWhereCount_sql_sound (t : TableRef S K V) (w : WhereClause t.codec.of)
    (hvalid : (t.deleteWhereCountOp w).sql.valid = true) :
    (t.deleteWhereCountOp w).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hrem_perm, hkept_perm, hkeys'⟩ := deleteWhere_core t w hr
  let sc : RichScan := { table := t.table, conds := [], where_ := w.sql }
  let removed := (raw.rows t.name).filter sc.matches
  let kept := (raw.rows t.name).filter (!sc.matches ·)
  have hlen : removed.length = ((t.getMap s).deleteWhere w.eval).1.length := by
    have h := hrem_perm.length_eq
    rw [List.length_map] at h
    exact h
  refine ⟨.count removed.length, raw.setRows t.name kept, ((t.getMap s).deleteWhere w.eval).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid (by intro _ _ _; simp [deleteWhereCountOp]) hvalid (by simpa [deleteWhereCountOp, SqlOp.table] using hr.holds)]
    rfl
  · simp [deleteWhereCountOp, decodeCount, hlen]
  · simp [deleteWhereCountOp]
  · simp only [deleteWhereCountOp]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact hkeys'
      rowsPerm := by rw [Db.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hkept_perm
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Db.rows_setRows_other raw t.name _ hn

/-! ### Derived `modify` and `modifyReturning` SQL soundness (composing `get` + `replace`) -/

/-- SQL soundness of derived `TableRef.modify` (`get` followed by `replace`). -/
theorem modify_sql_sound {E : Type} [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (f : V → V)
    (hget : (t.getOp k).sql.valid = true)
    (hrep : ∀ v, (t.replaceOp (f v)).sql.valid = true) :
    (t.modify (E := E) k f).AllSqlSound t.Represents := by
  unfold modify
  refine DbM.allSqlSound_bind ⟨t.get_sql_sound k hget, fun _ => trivial⟩ ?_
  intro r
  cases r with
  | none => trivial
  | some v => exact ⟨(t.replace_sql_sound (f v) (hrep v)).toSqlSound, fun _ => trivial⟩

/-- SQL soundness of derived `TableRef.modifyReturning` (`get` followed by `replaceReturning`). -/
theorem modifyReturning_sql_sound {E : Type} [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (f : V → V)
    (hget : (t.getOp k).sql.valid = true)
    (hrep : ∀ v, (t.replaceReturningOp (f v)).sql.valid = true) :
    (t.modifyReturning (E := E) k f).AllSqlSound t.Represents := by
  unfold modifyReturning
  refine DbM.allSqlSound_bind ⟨t.get_sql_sound k hget, fun _ => trivial⟩ ?_
  intro r
  cases r with
  | none => trivial
  | some v => exact ⟨(t.replaceReturning_sql_sound (f v) (hrep v)).toSqlSound, fun _ => trivial⟩

end Primitives

end TableRef

end Lanes.Db

