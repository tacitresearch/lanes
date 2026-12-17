/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM
public import Lanes.Proof.DbSimp
public meta import Lean.Meta.Tactic.Simp.Simproc

/-!
Soundness proofs and verification toolkit for `DbM`: partial/total/typed-outcome weakest
preconditions (`wp`, `wpTotal`, `wpTotalFresh`, `wpResult`, `commits`), `StepPreserves`, read-congruence lemmas,
`QueryM.preserves_all`, extensible `db_wp` / `db_frame` tactics, and the whole-program SQL simulation
theorem for every `DbM` term (`DbM.refused`, `DbM.runViaSql_eq_run`).

Use `db_wp` with `wp`, `wpTotal` or `wpResult` to prove what a transaction does, and the theorem
that the SQL a `DbM` runs agrees with its semantics (`DbM.runViaSql_eq_run`) to carry it to the
store. Instead of: unfolding `DbM.run` or `bind` in a proof.
-/

@[expose] public section

namespace Lanes.Db

open Lanes.Db.Sql hiding Column

namespace DbM

/-! ### Parameterized weakest precondition (`wpGen`) and standard modes (`wp`, `wpTotal`, `wpResult`, `wpTotalFresh`) -/

/-- Parameterized weakest precondition for `DbM`:
- `fresh id db` is assumed of every drawn `Int64` id at the database `db` of its draw;
- `postOk a db'` is required on `.pure a`;
- `postErr e` is required on `.abort e`.

`wp`, `wpTotal`, `wpResult`, and `wpTotalFresh` are abbreviations of `wpGen`, so every `wpGen_*`
lemma applies uniformly to all four (including under `db_wp`). -/
def wpGen {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop) :
    DbM eff Db E α → (α → Db → Prop) → (E → Prop) → Moment → Db → Prop
  | .pure a, postOk, _, _, db => postOk a db
  | .abort e, _, postErr, _, _ => postErr e
  | .moment k, postOk, postErr, m, db => (k m).wpGen fresh postOk postErr m db
  | .freshIdK _ k, postOk, postErr, m, db =>
    ∀ id : Int64, fresh id db → (k id).wpGen fresh postOk postErr m db
  | .read op k, postOk, postErr, m, db => (k (op.eval db)).wpGen fresh postOk postErr m db
  | .readPure op f, postOk, _, _, db => postOk (f (op.eval db)) db
  | .write _ op k, postOk, postErr, m, db =>
    let (r, db') := op.eval db
    (k r).wpGen fresh postOk postErr m db'
  | .writePure _ op f, postOk, _, _, db =>
    let (r, db') := op.eval db
    postOk (f r) db'
  | .bothK l r k, postOk, postErr, m, db =>
    l.wpGen fresh
      (fun a db₁ => r.wpGen fresh (fun b db₂ => (k (a, b)).wpGen fresh postOk postErr m db₂)
        postErr m db₁)
      postErr m db
  | .bothPure l r f, postOk, postErr, m, db =>
    l.wpGen fresh
      (fun a db₁ => r.wpGen fresh (fun b db₂ => postOk (f (a, b)) db₂)
        postErr m db₁)
      postErr m db

/-- Partial weakest precondition: every committed run of `t` at `m` from `db` (for every fresh-id
stream) satisfies `post a db'`. On `.abort e`, the transaction rolls back and trivially satisfies
partial correctness. -/
abbrev wp {eff : Effect} {Db E α : Type} [DbState Db]
    (t : DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) : Prop :=
  t.wpGen (fun _ _ => True) post (fun _ => True) m db

/-- Total weakest precondition: `t` commits (never aborts) for every fresh-id stream and its
committed answer and post-state satisfy `post a db'`. -/
abbrev wpTotal {eff : Effect} {Db E α : Type} [DbState Db]
    (t : DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) : Prop :=
  t.wpGen (fun _ _ => True) post (fun _ => False) m db

/-- Full typed-outcome weakest precondition: every run either commits with `postOk a db'` or
aborts with `postErr e` (rolling back to the caller's pre-state). -/
abbrev wpResult {eff : Effect} {Db E α : Type} [DbState Db]
    (t : DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) : Prop :=
  t.wpGen (fun _ _ => True) postOk postErr m db

/-- Total weakest precondition under an assumption on the ids drawn: `t` commits (never aborts)
with `post a db'` for every id stream whose every drawn id satisfies `fresh id db` at the database
`db` of its draw. `wpTotal` is its instance at `fun _ _ => True` (`wpTotalFresh_true`); what a
stream must satisfy is `drawsFresh` (`wpTotalFresh_sound`). -/
abbrev wpTotalFresh {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (t : DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) : Prop :=
  t.wpGen fresh post (fun _ => False) m db

/-- Every id the run of `t` at `m` from `db` draws from `ids`, starting at index `i`, satisfies
`fresh` at the database of its draw. Defined along `DbM.run`: a run that aborts is asked nothing
past its abort. -/
def drawsFresh {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop) :
    DbM eff Db E α → Moment → (Nat → Int64) → Nat → Db → Prop
  | .pure _, _, _, _, _ | .abort _, _, _, _, _
  | .readPure .., _, _, _, _ | .writePure .., _, _, _, _ => True
  | .moment k, m, ids, i, db => (k m).drawsFresh fresh m ids i db
  | .freshIdK _ k, m, ids, i, db => fresh (ids i) db ∧ (k (ids i)).drawsFresh fresh m ids (i + 1) db
  | .read op k, m, ids, i, db => (k (op.eval db)).drawsFresh fresh m ids i db
  | .write _ op k, m, ids, i, db =>
    let (r, db') := op.eval db
    (k r).drawsFresh fresh m ids i db'
  | .bothK l r k, m, ids, i, db =>
    l.drawsFresh fresh m ids i db ∧
      match l.run m ids i db with
      | .error _ => True
      | .ok (a, db₁, i₁) =>
        r.drawsFresh fresh m ids i₁ db₁ ∧
          match r.run m ids i₁ db₁ with
          | .error _ => True
          | .ok (b, db₂, i₂) => (k (a, b)).drawsFresh fresh m ids i₂ db₂
  | .bothPure l r _, m, ids, i, db =>
    l.drawsFresh fresh m ids i db ∧
      match l.run m ids i db with
      | .error _ => True
      | .ok (_, db₁, i₁) => r.drawsFresh fresh m ids i₁ db₁

/-- Commit-existence predicate: `t` commits without aborting from `db` at `m` for every id stream. -/
def commits {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α) (m : Moment) (db : Db) : Prop :=
  t.wpTotal (fun _ _ => True) m db

/-- Every id stream satisfies the assumption that assumes nothing. -/
theorem drawsFresh_true {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : Db) :
    t.drawsFresh (fun _ _ => True) m ids i db := by
  induction t generalizing db i with
  | pure _ | abort _ | readPure _ _ | writePure _ _ _ => trivial
  | moment k ih => exact ih m i db
  | freshIdK _ k ih => exact ⟨trivial, ih (ids i) (i + 1) db⟩
  | read op k ih => exact ih (op.eval db) i db
  | write _ op k ih => exact ih (op.eval db).1 i (op.eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [drawsFresh]
    refine ⟨ihl i db, ?_⟩
    split
    · trivial
    · refine ⟨ihr _ _, ?_⟩
      split
      · trivial
      · exact ihk _ _ _
  | bothPure l r _ ihl ihr =>
    simp only [drawsFresh]
    refine ⟨ihl i db, ?_⟩
    split
    · trivial
    · exact ihr _ _

/-- **Soundness of `wpGen`.** Under any id stream satisfying `drawsFresh fresh`, a transaction
meeting `wpGen fresh postOk postErr` either commits with `postOk` or aborts with `postErr`. -/
theorem wpGen_sound {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (fresh : Int64 → Db → Prop) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) (hwp : t.wpGen fresh postOk postErr m db)
    (ids : Nat → Int64) (i : Nat) (hdraws : t.drawsFresh fresh m ids i db) :
    match t.run m ids i db with
    | .ok (a, db', _) => postOk a db'
    | .error e => postErr e := by
  induction t generalizing db i with
  | pure a => exact hwp
  | abort e => exact hwp
  | moment k ih => exact ih m postOk db hwp i hdraws
  | freshIdK _ k ih => exact ih (ids i) postOk db (hwp (ids i) hdraws.1) (i + 1) hdraws.2
  | read op k ih => exact ih (op.eval db) postOk db hwp i hdraws
  | readPure op f => exact hwp
  | write _ op k ih => exact ih (op.eval db).1 postOk (op.eval db).2 hwp i hdraws
  | writePure _ op f => exact hwp
  | bothK l r k ihl ihr ihk =>
    simp only [drawsFresh] at hdraws
    simp only [run]
    have hl := ihl _ db hwp i hdraws.1
    cases hrl : l.run m ids i db with
    | error e => simpa [hrl] using hl
    | ok res₁ =>
      rcases res₁ with ⟨a₁, db₁, i₁⟩
      rw [hrl] at hl
      dsimp only at hl ⊢
      have hrest := hdraws.2
      simp only [hrl] at hrest
      have hr := ihr _ db₁ hl i₁ hrest.1
      cases hrr : r.run m ids i₁ db₁ with
      | error e => simpa [hrr] using hr
      | ok res₂ =>
        rcases res₂ with ⟨b₁, db₂, i₂⟩
        rw [hrr] at hr
        dsimp only at hr ⊢
        have hk := hrest.2
        simp only [hrr] at hk
        exact ihk (a₁, b₁) postOk db₂ hr i₂ hk
  | bothPure l r f ihl ihr =>
    simp only [drawsFresh] at hdraws
    simp only [run]
    have hl := ihl _ db hwp i hdraws.1
    cases hrl : l.run m ids i db with
    | error e => simpa [hrl] using hl
    | ok res₁ =>
      rcases res₁ with ⟨a₁, db₁, i₁⟩
      rw [hrl] at hl
      dsimp only at hl ⊢
      have hrest := hdraws.2
      simp only [hrl] at hrest
      have hr := ihr _ db₁ hl i₁ hrest
      cases hrr : r.run m ids i₁ db₁ with
      | error e => simpa [hrr] using hr
      | ok res₂ =>
        rcases res₂ with ⟨b₁, db₂, i₂⟩
        rw [hrr] at hr
        exact hr

theorem wpGen_mono {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {fresh fresh' : Int64 → Db → Prop} {P Q : α → Db → Prop} {PE QE : E → Prop}
    {m : Moment} {db : Db}
    (h : t.wpGen fresh P PE m db)
    (hfresh : ∀ id db', fresh' id db' → fresh id db')
    (hOk : ∀ a db', P a db' → Q a db')
    (hErr : ∀ e, PE e → QE e) :
    t.wpGen fresh' Q QE m db := by
  induction t generalizing db with
  | pure a => exact hOk a db h
  | abort e => exact hErr e h
  | moment k ih => exact ih m h hOk
  | freshIdK _ k ih => exact fun id hid => ih id (h id (hfresh id db hid)) hOk
  | read op k ih => exact ih (op.eval db) h hOk
  | readPure op f => exact hOk (f (op.eval db)) db h
  | write _ op k ih => exact ih (op.eval db).1 h hOk
  | writePure _ op f => exact hOk (f (op.eval db).1) (op.eval db).2 h
  | bothK l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ => ihr h₁ fun b db₂ h₂ => ihk (a, b) h₂ hOk
  | bothPure l r f ihl ihr =>
    exact ihl h fun a db₁ h₁ => ihr h₁ fun b db₂ h₂ => hOk (f (a, b)) db₂ h₂

theorem wpGen_and {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {fresh : Int64 → Db → Prop} {P Q : α → Db → Prop} {PE QE : E → Prop}
    {m : Moment} {db : Db}
    (hp : t.wpGen fresh P PE m db) (hq : t.wpGen fresh Q QE m db) :
    t.wpGen fresh (fun a db' => P a db' ∧ Q a db') (fun e => PE e ∧ QE e) m db := by
  induction t generalizing db with
  | pure a => exact ⟨hp, hq⟩
  | abort e => exact ⟨hp, hq⟩
  | moment k ih => exact ih m hp hq
  | freshIdK _ k ih => exact fun id hid => ih id (hp id hid) (hq id hid)
  | read op k ih => exact ih (op.eval db) hp hq
  | readPure op f => exact ⟨hp, hq⟩
  | write _ op k ih => exact ih (op.eval db).1 hp hq
  | writePure _ op f => exact ⟨hp, hq⟩
  | bothK l r k ihl ihr ihk =>
    simp only [wpGen] at hp hq ⊢
    exact wpGen_mono (ihl hp hq) (fun _ _ h => h)
      (fun a db₁ ⟨h₁, h₂⟩ =>
        wpGen_mono (ihr h₁ h₂) (fun _ _ h => h) (fun b db₂ ⟨h₃, h₄⟩ => ihk (a, b) h₃ h₄)
          (fun _ h => h))
      (fun _ h => h)
  | bothPure l r f ihl ihr =>
    simp only [wpGen] at hp hq ⊢
    exact wpGen_mono (ihl hp hq) (fun _ _ h => h)
      (fun a db₁ ⟨h₁, h₂⟩ =>
        wpGen_mono (ihr h₁ h₂) (fun _ _ h => h) (fun b db₂ ⟨h₃, h₄⟩ => ⟨h₃, h₄⟩)
          (fun _ h => h))
      (fun _ h => h)

theorem wp_sound {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wp post m db) :
    ∀ ids i a db' i', t.run m ids i db = .ok (a, db', i') → post a db' := by
  intro ids i a db' i' hrun
  have h := wpGen_sound t (fun _ _ => True) post (fun _ => True) m db hwp ids i
    (drawsFresh_true t m ids i db)
  rwa [hrun] at h

theorem wpTotalFresh_sound {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (fresh : Int64 → Db → Prop) (post : α → Db → Prop) (m : Moment) (db : Db)
    (hwp : t.wpTotalFresh fresh post m db) (ids : Nat → Int64) (i : Nat)
    (hdraws : t.drawsFresh fresh m ids i db) :
    ∃ a db' i', t.run m ids i db = .ok (a, db', i') ∧ post a db' := by
  have h := wpGen_sound t fresh post (fun _ => False) m db hwp ids i hdraws
  cases hr : t.run m ids i db with
  | error e => rw [hr] at h; exact False.elim h
  | ok res => rcases res with ⟨a, db', i'⟩; rw [hr] at h; exact ⟨a, db', i', rfl, h⟩

theorem wpTotal_sound {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wpTotal post m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') ∧ post a db' :=
  fun ids i => wpTotalFresh_sound t (fun _ _ => True) post m db hwp ids i (drawsFresh_true t m ids i db)

theorem wpResult_sound {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db)
    (hwp : t.wpResult postOk postErr m db) :
    ∀ ids i,
      match t.run m ids i db with
      | .ok (a, db', _) => postOk a db'
      | .error e => postErr e :=
  fun ids i => wpGen_sound t (fun _ _ => True) postOk postErr m db hwp ids i (drawsFresh_true t m ids i db)

theorem commits_sound {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α) (m : Moment) (db : Db)
    (hc : t.commits m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') := by
  intro ids i
  obtain ⟨a, db', i', hrun, _⟩ := wpTotal_sound t _ m db hc ids i
  exact ⟨a, db', i', hrun⟩

theorem wp_mono {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wp P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wp Q m db :=
  wpGen_mono h (fun _ _ h => h) himpl (fun _ h => h)

theorem wpTotal_mono {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wpTotal P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wpTotal Q m db :=
  wpGen_mono h (fun _ _ h => h) himpl (fun _ h => h)

theorem wpResult_mono {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {P Q : α → Db → Prop} {PE QE : E → Prop} {m : Moment} {db : Db}
    (h : t.wpResult P PE m db) (hOk : ∀ a db', P a db' → Q a db') (hErr : ∀ e, PE e → QE e) :
    t.wpResult Q QE m db :=
  wpGen_mono h (fun _ _ h => h) hOk hErr

theorem wpTotalFresh_mono {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {fresh fresh' : Int64 → Db → Prop} {P Q : α → Db → Prop} {m : Moment} {db : Db}
    (h : t.wpTotalFresh fresh P m db) (hfresh : ∀ id db', fresh' id db' → fresh id db')
    (himpl : ∀ a db', P a db' → Q a db') : t.wpTotalFresh fresh' Q m db :=
  wpGen_mono h hfresh himpl (fun _ h => h)

theorem wp_and {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {P Q : α → Db → Prop} {m : Moment} {db : Db}
    (hp : t.wp P m db) (hq : t.wp Q m db) :
    t.wp (fun a db' => P a db' ∧ Q a db') m db :=
  wpGen_mono (wpGen_and hp hq) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => trivial)

theorem wpTotal_and {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {P Q : α → Db → Prop} {m : Moment} {db : Db}
    (hp : t.wpTotal P m db) (hq : t.wp Q m db) :
    t.wpTotal (fun a db' => P a db' ∧ Q a db') m db :=
  wpGen_mono (wpGen_and hp hq) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h.1)

theorem wpResult_and {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {P Q : α → Db → Prop} {PE : E → Prop} {m : Moment} {db : Db}
    (hp : t.wpResult P PE m db) (hq : t.wp Q m db) :
    t.wpResult (fun a db' => P a db' ∧ Q a db') PE m db :=
  wpGen_mono (wpGen_and hp hq) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h.1)

theorem wpTotal_implies_wp {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {post : α → Db → Prop} {m : Moment} {db : Db} (h : t.wpTotal post m db) : t.wp post m db :=
  wpGen_mono h (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => trivial)

/-- A transaction that commits for every drawn id commits under any assumption on them. -/
theorem wpTotalFresh_of_wpTotal {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {fresh : Int64 → Db → Prop} {post : α → Db → Prop} {m : Moment} {db : Db}
    (h : t.wpTotal post m db) : t.wpTotalFresh fresh post m db :=
  wpGen_mono h (fun _ _ _ => trivial) (fun _ _ h => h) (fun _ h => h)

/-- **`wpTotal` is `wpTotalFresh` with nothing assumed of the ids.** -/
theorem wpTotalFresh_true {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    t.wpTotalFresh (fun _ _ => True) post m db ↔ t.wpTotal post m db := .rfl

/-- A typed-outcome postcondition that asks nothing of an abort is the partial one. -/
theorem wp_of_wpResult {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {post : α → Db → Prop} {m : Moment} {db : Db}
    (h : t.wpResult post (fun _ => True) m db) : t.wp post m db := h

/-- A transaction that commits for every drawn id meets any typed-outcome postcondition. -/
theorem wpResult_of_wpTotal {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {post : α → Db → Prop} {postErr : E → Prop} {m : Moment} {db : Db}
    (h : t.wpTotal post m db) : t.wpResult post postErr m db :=
  wpGen_mono h (fun _ _ h => h) (fun _ _ h => h) (fun _ => False.elim)

/-- A read-only query draws no id, so `wpGen` is independent of its `fresh` assumption. -/
theorem wpGen_query_fresh {Db E α : Type} [DbState Db] (fresh fresh' : Int64 → Db → Prop)
    (q : QueryM Db E α) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    q.wpGen fresh postOk postErr m db ↔ q.wpGen fresh' postOk postErr m db := by
  induction q generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m postOk db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) postOk db
  | readPure _ _ => rfl
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [wpGen]
    constructor
    · intro h
      exact (ihl _ db).mp (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mp h₂)
          (fun _ h => h))) (fun _ h => h))
    · intro h
      exact (ihl _ db).mpr (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mpr h₂)
          (fun _ h => h))) (fun _ h => h))
  | bothPure l r f ihl ihr =>
    simp only [wpGen]
    constructor
    · intro h
      exact (ihl _ db).mp (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mp h₁) (fun _ h => h))
    · intro h
      exact (ihl _ db).mpr (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mpr h₁) (fun _ h => h))

/-- Every read-only `QueryM` leaves `db` completely unchanged. -/
theorem query_run_db_eq {Db E α : Type} [DbState Db] (q : QueryM Db E α) (m : Moment) (ids : Nat → Int64)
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
  | readPure _ _ =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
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
  | bothPure l r f ihl ihr =>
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
        simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
        have hdb1 := ihl i db hl
        have hdb2 := ihr i₁ db₁ hr
        rw [← h.2.1, hdb2, hdb1]

/-- Every `QueryM` preserves every invariant `P : Db → Prop` trivially. -/
theorem query_wp_const {Db E α : Type} [DbState Db] (q : QueryM Db E α) (P : Db → Prop) (m : Moment) (db : Db)
    (hp : P db) : q.wp (fun _ db' => P db') m db := by
  induction q generalizing db with
  | pure _ => exact hp
  | abort _ => trivial
  | moment k ih => exact ih m db hp
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) db hp
  | readPure _ _ => exact hp
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [wp, wpGen]
    exact wp_mono (ihl db hp) fun a db₁ h₁ =>
      wp_mono (ihr db₁ h₁) fun b db₂ h₂ =>
        ihk (a, b) db₂ h₂
  | bothPure l r _ ihl ihr =>
    simp only [wp, wpGen]
    exact wp_mono (ihl db hp) fun _ db₁ h₁ => ihr db₁ h₁

/-! ### `wpGen` rewrite lemmas (shared across `wp`, `wpTotal`, `wpResult`, `wpTotalFresh`) -/

@[simp] theorem wpGen_pure {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (a : α) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.pure (eff := eff) (E := E) a).wpGen fresh postOk postErr m db ↔ postOk a db := .rfl

@[simp] theorem wpGen_abort {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (e : E) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.abort (eff := eff) (α := α) e).wpGen fresh postOk postErr m db ↔ postErr e := .rfl

@[simp] theorem wpGen_moment {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (k : Moment → DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.moment k).wpGen fresh postOk postErr m db ↔ (k m).wpGen fresh postOk postErr m db := .rfl

@[simp] theorem wpGen_freshIdK {eff : Effect} {Db E α : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (hw : eff = .write) (k : Int64 → DbM eff Db E α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wpGen fresh postOk postErr m db ↔
      ∀ id : Int64, fresh id db → (k id).wpGen fresh postOk postErr m db := .rfl

@[simp] theorem wpGen_read {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (op : ReadOp Db β) (k : β → DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.read op k).wpGen fresh postOk postErr m db ↔
      (k (op.eval db)).wpGen fresh postOk postErr m db := .rfl

@[simp] theorem wpGen_readPure {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (op : ReadOp Db β) (f : β → α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.readPure (eff := eff) (E := E) op f).wpGen fresh postOk postErr m db ↔
      postOk (f (op.eval db)) db := .rfl

@[simp] theorem wpGen_write {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (hw : eff = .write) (op : WriteOp Db β) (k : β → DbM eff Db E α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.write hw op k).wpGen fresh postOk postErr m db ↔
      (k (op.eval db).1).wpGen fresh postOk postErr m (op.eval db).2 := .rfl

@[simp] theorem wpGen_writePure {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (hw : eff = .write) (op : WriteOp Db β) (f : β → α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.writePure (E := E) hw op f).wpGen fresh postOk postErr m db ↔
      postOk (f (op.eval db).1) (op.eval db).2 := .rfl

@[simp] theorem wpGen_bothK {eff : Effect} {Db E α β γ : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (l : DbM eff Db E β) (r : DbM eff Db E γ)
    (k : β × γ → DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.bothK l r k).wpGen fresh postOk postErr m db ↔
      l.wpGen fresh
        (fun a db₁ => r.wpGen fresh
          (fun b db₂ => (k (a, b)).wpGen fresh postOk postErr m db₂) postErr m db₁)
        postErr m db := .rfl

@[simp] theorem wpGen_bothPure {eff : Effect} {Db E α β γ : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (l : DbM eff Db E β) (r : DbM eff Db E γ)
    (f : β × γ → α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (DbM.bothPure l r f).wpGen fresh postOk postErr m db ↔
      l.wpGen fresh
        (fun a db₁ => r.wpGen fresh
          (fun b db₂ => postOk (f (a, b)) db₂) postErr m db₁)
        postErr m db := .rfl

theorem wpGen_bind {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (t : DbM eff Db E α) (f : α → DbM eff Db E β) (postOk : β → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.bind f).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh (fun a db' => (f a).wpGen fresh postOk postErr m db') postErr m db := by
  induction t generalizing db with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wpGen]
    exact forall_congr' fun id => imp_congr_right fun _ => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | readPure _ _ => rfl
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | writePure _ _ _ => rfl
  | bothK l r k ihl ihr ihk =>
    simp only [bind, wpGen]
    constructor
    · intro h
      exact wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂) fun _ he => he)
        fun _ he => he
    · intro h
      exact wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂) fun _ he => he)
        fun _ he => he
  | bothPure l r g _ _ => rfl

@[simp, db_wp_simps] theorem wpGen_map {eff : Effect} {Db E α β : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (f : α → β) (t : DbM eff Db E α)
    (postOk : β → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (f <$> t).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh (fun a db' => postOk (f a) db') postErr m db := by
  change (t.map f).wpGen fresh postOk postErr m db ↔ _
  induction t generalizing db with
  | pure _ | abort _ | readPure _ _ | writePure _ _ _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [DbM.map, wpGen]
    exact forall_congr' fun id => imp_congr_right fun _ => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | bothK l r k _ _ ihk =>
    simp only [DbM.map, wpGen]
    constructor
    · intro h
      exact wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂) fun _ he => he)
        fun _ he => he
    · intro h
      exact wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂) fun _ he => he)
        fun _ he => he
  | bothPure l r g _ _ => rfl

@[simp, db_wp_simps] theorem wpGen_seq {eff : Effect} {Db E α β : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (tf : DbM eff Db E (α → β)) (u : Unit → DbM eff Db E α)
    (postOk : β → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (Seq.seq tf u).wpGen fresh postOk postErr m db ↔
      tf.wpGen fresh
        (fun f db' => (u ()).wpGen fresh (fun a db'' => postOk (f a) db'') postErr m db')
        postErr m db := by
  change (tf.bind fun f => f <$> u ()).wpGen fresh postOk postErr m db ↔ _
  simp only [wpGen_bind, wpGen_map]

@[simp, db_wp_simps] theorem wpGen_seqLeft {eff : Effect} {Db E α β : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (t : DbM eff Db E α) (u : Unit → DbM eff Db E β)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh (fun a db' => (u ()).wpGen fresh (fun _ db'' => postOk a db'') postErr m db')
        postErr m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wpGen fresh postOk postErr m db ↔ _
  simp only [wpGen_bind, wpGen_pure]

@[simp, db_wp_simps] theorem wpGen_seqRight {eff : Effect} {Db E α β : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (t : DbM eff Db E α) (u : Unit → DbM eff Db E β)
    (postOk : β → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh (fun _ db' => (u ()).wpGen fresh postOk postErr m db') postErr m db :=
  wpGen_bind fresh t (fun _ => u ()) postOk postErr m db

@[simp, db_wp_simps] theorem wpGen_discard {eff : Effect} {Db E α : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (t : DbM eff Db E α)
    (postOk : Unit → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (discard t : DbM eff Db E Unit).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh (fun _ db' => postOk () db') postErr m db :=
  wpGen_map fresh (fun _ => ()) t postOk postErr m db

theorem wpGen_forM {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (xs : List α) (f : α → DbM eff Db E Unit) (I : Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) (h0 : I db)
    (hstep : ∀ a ∈ xs, ∀ db', I db' → (f a).wpGen fresh (fun _ db'' => I db'') postErr m db') :
    (xs.forM f).wpGen fresh (fun _ db' => I db') postErr m db := by
  induction xs generalizing db with
  | nil => exact h0
  | cons a rest ih =>
    change (DbM.bind (f a) (fun _ => rest.forM f)).wpGen fresh (fun _ db' => I db') postErr m db
    rw [wpGen_bind]
    exact wpGen_mono (hstep a List.mem_cons_self db h0) (fun _ _ h => h)
      (fun _ db' hI => ih db' hI fun b hb => hstep b (List.mem_cons_of_mem a hb))
      (fun _ h => h)

theorem wpGen_ite {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (c : Prop) [Decidable c] (t e : DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (if c then t else e).wpGen fresh postOk postErr m db ↔
      (c → t.wpGen fresh postOk postErr m db) ∧ (¬ c → e.wpGen fresh postOk postErr m db) := by
  by_cases hc : c <;> simp [hc]

theorem wpGen_mapError {eff : Effect} {Db E E' α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (f : E → E') (t : DbM eff Db E α) (postOk : α → Db → Prop) (postErr : E' → Prop)
    (m : Moment) (db : Db) :
    (t.mapError f).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh postOk (fun e => postErr (f e)) m db := by
  induction t generalizing db with
  | pure _ | abort _ | readPure _ _ | writePure _ _ _ => rfl
  | moment k ih => exact ih m postOk db
  | freshIdK _ k ih =>
    simp only [mapError, wpGen]
    exact forall_congr' fun id => imp_congr_right fun _ => ih id postOk db
  | read op k ih => exact ih (op.eval db) postOk db
  | write _ op k ih => exact ih (op.eval db).1 postOk (op.eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [mapError, wpGen]
    constructor
    · intro h
      exact (ihl _ db).mp (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mp h₂)
          fun _ he => he)) fun _ he => he)
    · intro h
      exact (ihl _ db).mpr (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mpr h₂)
          fun _ he => he)) fun _ he => he)
  | bothPure l r g ihl ihr =>
    simp only [mapError, wpGen]
    constructor
    · intro h
      exact (ihl _ db).mp (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mp h₁) fun _ he => he)
    · intro h
      exact (ihl _ db).mpr (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mpr h₁) fun _ he => he)

theorem wpGen_liftQuery {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (q : QueryM Db E α) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (liftQuery q).wpGen fresh postOk postErr m db ↔
      q.wpGen (fun _ _ => True) postOk postErr m db := by
  induction q generalizing db with
  | pure _ | abort _ | readPure _ _ => rfl
  | moment k ih => exact ih m postOk db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) postOk db
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [liftQuery, wpGen]
    constructor
    · intro h
      exact (ihl _ db).mp (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mp h₂)
          fun _ he => he)) fun _ he => he)
    · intro h
      exact (ihl _ db).mpr (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpGen_mono h₁ (fun _ _ h => h) (fun b db₂ h₂ => (ihk (a, b) postOk db₂).mpr h₂)
          fun _ he => he)) fun _ he => he)
  | bothPure l r g ihl ihr =>
    simp only [liftQuery, wpGen]
    constructor
    · intro h
      exact (ihl _ db).mp (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mp h₁) fun _ he => he)
    · intro h
      exact (ihl _ db).mpr (wpGen_mono h (fun _ _ h => h) (fun a db₁ h₁ =>
        (ihr _ db₁).mpr h₁) fun _ he => he)

theorem wpGen_getMoment {eff : Effect} {Db E : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (postOk : Moment → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db) (E := E)).wpGen fresh postOk postErr m db ↔ postOk m db := .rfl

theorem wpGen_nowMs {eff : Effect} {Db E : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (postOk : Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wpGen fresh postOk postErr m db ↔
      postOk (Int64.ofNat m.now_ms) db := .rfl

theorem wpGen_now {eff : Effect} {Db E : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (postOk : Instant → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (now (eff := eff) (Db := Db) (E := E)).wpGen fresh postOk postErr m db ↔
      postOk m.instant db := .rfl

theorem wpGen_freshId {Db E : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (postOk : Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db) (E := E)).wpGen fresh postOk postErr m db ↔
      ∀ id : Int64, fresh id db → postOk id db := .rfl

theorem wpGen_both {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (l : DbM eff Db E α) (r : DbM eff Db E β) (postOk : α × β → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (both l r).wpGen fresh postOk postErr m db ↔
      l.wpGen fresh (fun a db₁ => r.wpGen fresh (fun b db₂ => postOk (a, b) db₂) postErr m db₁)
        postErr m db := .rfl

@[simp, db_wp_simps] theorem wpGen_both3 {eff : Effect} {Db E α β γ : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (a : DbM eff Db E α) (b : DbM eff Db E β) (c : DbM eff Db E γ)
    (postOk : α × β × γ → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (both3 a b c).wpGen fresh postOk postErr m db ↔
      a.wpGen fresh (fun x db₁ => b.wpGen fresh (fun y db₂ =>
        c.wpGen fresh (fun z db₃ => postOk (x, y, z) db₃) postErr m db₂) postErr m db₁)
        postErr m db := .rfl

@[simp, db_wp_simps] theorem wpGen_both4 {eff : Effect} {Db E α β γ δ : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (a : DbM eff Db E α) (b : DbM eff Db E β)
    (c : DbM eff Db E γ) (d : DbM eff Db E δ)
    (postOk : α × β × γ × δ → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (both4 a b c d).wpGen fresh postOk postErr m db ↔
      a.wpGen fresh (fun w db₁ => b.wpGen fresh (fun x db₂ => c.wpGen fresh (fun y db₃ =>
        d.wpGen fresh (fun z db₄ => postOk (w, x, y, z) db₄) postErr m db₃) postErr m db₂)
        postErr m db₁) postErr m db := .rfl

theorem wp_true {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (m : Moment) (db : Db) : t.wp (fun _ _ => True) m db := by
  induction t generalizing db with
  | pure _ | abort _ | readPure _ _ | writePure _ _ _ => trivial
  | moment _ ih => exact ih m db
  | freshIdK _ _ ih => intro id _; exact ih id db
  | read op _ ih => exact ih (op.eval db) db
  | write _ op _ ih => exact ih (op.eval db).1 (op.eval db).2
  | bothK _ _ _ ihl ihr ihk =>
    simp only [wp, wpGen]
    exact wp_mono (ihl db) fun a db₁ _ => wp_mono (ihr db₁) fun b db₂ _ => ihk (a, b) db₂
  | bothPure _ _ _ ihl ihr =>
    simp only [wp, wpGen]
    exact wp_mono (ihl db) fun _ db₁ _ => ihr db₁

theorem run_bind {eff : Effect} {Db E α β : Type} [DbState Db] :
    (t : DbM eff Db E α) → (f : α → DbM eff Db E β) → (m : Moment) → (ids : Nat → Int64) →
    (i : Nat) → (db : Db) →
    (t.bind f).run m ids i db =
      match t.run m ids i db with
      | .error e => .error e
      | .ok (a, db', i') => (f a).run m ids i' db'
  | .pure _, _, _, _, _, _ => rfl
  | .abort _, _, _, _, _, _ => rfl
  | .moment k, f, m, ids, i, db => run_bind (k m) f m ids i db
  | .freshIdK _ k, f, m, ids, i, db => run_bind (k (ids i)) f m ids (i + 1) db
  | .read op k, f, m, ids, i, db => run_bind (k (op.eval db)) f m ids i db
  | .readPure _ _, _, _, _, _, _ => rfl
  | .write _ op k, f, m, ids, i, db => run_bind (k (op.eval db).1) f m ids i (op.eval db).2
  | .writePure _ _ _, _, _, _, _, _ => rfl
  | .bothK l r k, f, m, ids, i, db => by
    simp only [bind, run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact run_bind (k (a, b)) f m ids i₂ db₂
  | .bothPure l r g, f, m, ids, i, db => by
    simp only [bind, run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        rfl

theorem run_map {eff : Effect} {Db E α β : Type} [DbState Db] (f : α → β) (t : DbM eff Db E α)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : Db) :
    (f <$> t).run m ids i db = (t.run m ids i db).map fun (a, db', i') => (f a, db', i') := by
  change (t.map f).run m ids i db = _
  induction t generalizing i db with
  | pure _ | abort _ | readPure _ _ | writePure _ _ _ => rfl
  | moment k ih => exact ih m f i db
  | freshIdK _ k ih => exact ih (ids i) f (i + 1) db
  | read op k ih => exact ih (op.eval db) f i db
  | write _ op k ih => exact ih (op.eval db).1 f i (op.eval db).2
  | bothK l r k _ _ ihk =>
    simp only [DbM.map, run]
    cases l.run m ids i db with
    | error _ => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      dsimp only
      cases r.run m ids i₁ db₁ with
      | error _ => rfl
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact ihk (a, b) f i₂ db₂
  | bothPure l r g _ _ =>
    simp only [DbM.map, run]
    cases l.run m ids i db with
    | error _ => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      dsimp only
      cases r.run m ids i₁ db₁ with
      | error _ => rfl
      | ok resr => rfl

/-! ### Mode-specific specializations (`wp_*`, `wpTotal_*`, `wpTotalFresh_*`, `wpResult_*`) -/

theorem wp_pure {eff : Effect} {Db E α : Type} [DbState Db] (a : α) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.pure (eff := eff) (E := E) a).wp post m db ↔ post a db := .rfl

theorem wp_abort {eff : Effect} {Db E α : Type} [DbState Db] (e : E) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) e).wp post m db ↔ True := .rfl

theorem wp_bind {eff : Effect} {Db E α β : Type} [DbState Db] (t : DbM eff Db E α)
    (f : α → DbM eff Db E β) (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wp post m db ↔ t.wp (fun a db' => (f a).wp post m db') m db :=
  wpGen_bind _ t f post _ m db

theorem wp_discard {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (discard t : DbM eff Db E Unit).wp post m db ↔ t.wp (fun _ db' => post () db') m db :=
  wpGen_discard _ t post _ m db

theorem wp_forM {eff : Effect} {Db E α : Type} [DbState Db] (xs : List α)
    (f : α → DbM eff Db E Unit) (I : Db → Prop) (m : Moment) (db : Db)
    (h0 : I db) (hstep : ∀ a ∈ xs, ∀ db', I db' → (f a).wp (fun _ db'' => I db'') m db') :
    (xs.forM f).wp (fun _ db' => I db') m db :=
  wpGen_forM _ xs f I _ m db h0 hstep

theorem wp_nowMs {eff : Effect} {Db E : Type} [DbState Db] (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wp post m db ↔ post (Int64.ofNat m.now_ms) db := .rfl

theorem wpTotal_pure {eff : Effect} {Db E α : Type} [DbState Db] (a : α) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.pure (eff := eff) (E := E) a).wpTotal post m db ↔ post a db := .rfl

theorem wpTotal_bind {eff : Effect} {Db E α β : Type} [DbState Db] (t : DbM eff Db E α)
    (f : α → DbM eff Db E β) (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wpTotal post m db ↔ t.wpTotal (fun a db' => (f a).wpTotal post m db') m db :=
  wpGen_bind _ t f post _ m db

theorem wpTotal_discard {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (discard t : DbM eff Db E Unit).wpTotal post m db ↔ t.wpTotal (fun _ db' => post () db') m db :=
  wpGen_discard _ t post _ m db

theorem wpTotal_both3 {eff : Effect} {Db E α β γ : Type} [DbState Db]
    (a : DbM eff Db E α) (b : DbM eff Db E β) (c : DbM eff Db E γ)
    (post : α × β × γ → Db → Prop) (m : Moment) (db : Db) :
    (both3 a b c).wpTotal post m db ↔
      a.wpTotal (fun x db₁ => b.wpTotal (fun y db₂ =>
        c.wpTotal (fun z db₃ => post (x, y, z) db₃) m db₂) m db₁) m db := .rfl

theorem wpTotal_both4 {eff : Effect} {Db E α β γ δ : Type} [DbState Db]
    (a : DbM eff Db E α) (b : DbM eff Db E β) (c : DbM eff Db E γ) (d : DbM eff Db E δ)
    (post : α × β × γ × δ → Db → Prop) (m : Moment) (db : Db) :
    (both4 a b c d).wpTotal post m db ↔
      a.wpTotal (fun w db₁ => b.wpTotal (fun x db₂ => c.wpTotal (fun y db₃ =>
        d.wpTotal (fun z db₄ => post (w, x, y, z) db₄) m db₃) m db₂) m db₁) m db := .rfl

theorem wpTotalFresh_pure {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (a : α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.pure (eff := eff) (E := E) a).wpTotalFresh fresh post m db ↔ post a db := .rfl

theorem wpTotalFresh_bind {eff : Effect} {Db E α β : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (t : DbM eff Db E α) (f : α → DbM eff Db E β) (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wpTotalFresh fresh post m db ↔
      t.wpTotalFresh fresh (fun a db' => (f a).wpTotalFresh fresh post m db') m db :=
  wpGen_bind fresh t f post _ m db

theorem wpTotalFresh_mapError {eff : Effect} {Db E E' α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (f : E → E') (t : DbM eff Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (t.mapError f).wpTotalFresh fresh post m db ↔ t.wpTotalFresh fresh post m db :=
  wpGen_mapError fresh f t post _ m db

theorem wpTotalFresh_liftQuery {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (q : QueryM Db E α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (liftQuery q).wpTotalFresh fresh post m db ↔ q.wpTotal post m db :=
  wpGen_liftQuery fresh q post _ m db

theorem wpTotalFresh_nowMs {eff : Effect} {Db E : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wpTotalFresh fresh post m db ↔
      post (Int64.ofNat m.now_ms) db := .rfl

theorem wpResult_pure {eff : Effect} {Db E α : Type} [DbState Db] (a : α) (postOk : α → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.pure (eff := eff) (E := E) a).wpResult postOk postErr m db ↔ postOk a db := .rfl

theorem wpResult_abort {eff : Effect} {Db E α : Type} [DbState Db] (e : E) (postOk : α → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (DbM.abort (eff := eff) (α := α) e).wpResult postOk postErr m db ↔ postErr e := .rfl

theorem wpResult_bind {eff : Effect} {Db E α β : Type} [DbState Db] (t : DbM eff Db E α)
    (f : α → DbM eff Db E β) (postOk : β → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.bind f).wpResult postOk postErr m db ↔
      t.wpResult (fun a db' => (f a).wpResult postOk postErr m db') postErr m db :=
  wpGen_bind _ t f postOk postErr m db

theorem wpResult_nowMs {eff : Effect} {Db E : Type} [DbState Db] (postOk : Int64 → Db → Prop)
    (postErr : E → Prop) (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db) (E := E)).wpResult postOk postErr m db ↔
      postOk (Int64.ofNat m.now_ms) db := .rfl

theorem wpResult_freshId {Db E : Type} [DbState Db] (postOk : Int64 → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (freshId (Db := Db) (E := E)).wpResult postOk postErr m db ↔
      ∀ id : Int64, postOk id db := by
  simp [wpGen_freshId]

/-! ### Invariant preservation & indexed write GADT interface (`Cmd`) -/

/-- A `DbM` preserves `I` when every committed run from an `I`-satisfying `db` ends in one. -/
def Preserves {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db E α) (I : Db → Prop) : Prop :=
  ∀ m db, I db → t.wp (fun _ db' => I db') m db

/-- Soundness of `Preserves` with respect to `DbM.run` over all fresh-id streams. -/
theorem Preserves.run_ok {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α} {I : Db → Prop}
    (hp : t.Preserves I) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hdb : I db) {a : α} {db' : Db} {i' : Nat} (hrun : t.run m ids i db = .ok (a, db', i')) :
    I db' :=
  wp_sound t (fun _ db' => I db') m db (hp m db hdb) ids i a db' i' hrun

/-- **Every read-only `QueryM` preserves every invariant `I` trivially.** -/
theorem QueryM.preserves_all {Db E α : Type} [DbState Db] (q : QueryM Db E α) (I : Db → Prop) : q.Preserves I :=
  fun m db hdb => query_wp_const q I m db hdb

/-- Every write command in an indexed GADT `Cmd : Type → Type` preserves `I`. -/
def CmdPreserves {Db E : Type} [DbState Db] {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db E R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).Preserves I

/-- Two-state transition obligation: from any `I`-satisfying pre-state `db`, every committed run of
`t` ends in a post-state `db'` satisfying `T db db'`. -/
def StepPreserves {eff : Effect} {Db E α : Type} [DbState Db]
    (t : DbM eff Db E α) (I : Db → Prop) (T : Db → Db → Prop) : Prop :=
  ∀ m db, I db → t.wp (fun _ db' => T db db') m db

theorem StepPreserves.run_ok {eff : Effect} {Db E α : Type} [DbState Db]
    {t : DbM eff Db E α} {I : Db → Prop} {T : Db → Db → Prop}
    (hp : t.StepPreserves I T) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hdb : I db) {a : α} {db' : Db} {i' : Nat} (hrun : t.run m ids i db = .ok (a, db', i')) :
    T db db' :=
  wp_sound t (fun _ db' => T db db') m db (hp m db hdb) ids i a db' i' hrun

/-- Every write command in `Cmd` satisfies `StepPreserves I T`. -/
def CmdStepPreserves {Db E : Type} [DbState Db] {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db E R) (I : Db → Prop) (T : Db → Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).StepPreserves I T

/-- A `DbM` preserves `I` on stored states: every committed run from a stored `db` satisfying `I`
ends in a state satisfying `I`. Unlike `Preserves`, the obligation may assume `DbState.Stored db`
(and therefore `TableRef.Keyed` via `TableRef.keyed_of_stored`) without re-proving `Stored` of
the post-state — `Semantics.sqlSpec` maintains `DbState.Stores` on every SQL commit and crash. -/
def PreservesStored {eff : Effect} {Db E α : Type} [DbState Db]
    (t : DbM eff Db E α) (I : Db → Prop) : Prop :=
  ∀ m db, DbState.Stored db → I db → t.wp (fun _ db' => I db') m db

/-- Soundness of `PreservesStored` with respect to `DbM.run` over all fresh-id streams. -/
theorem PreservesStored.run_ok {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {I : Db → Prop} (hp : t.PreservesStored I) {m : Moment} {ids : Nat → Int64} {i : Nat}
    {db : Db} (hs : DbState.Stored db) (hdb : I db) {a : α} {db' : Db} {i' : Nat}
    (hrun : t.run m ids i db = .ok (a, db', i')) : I db' :=
  wp_sound t (fun _ db' => I db') m db (hp m db hs hdb) ids i a db' i' hrun

/-- Unconditional preservation implies stored-state preservation. -/
theorem Preserves.toStored {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {I : Db → Prop} (hp : t.Preserves I) : t.PreservesStored I :=
  fun m db _ hdb => hp m db hdb

/-- Every read-only `QueryM` preserves every invariant `I` on stored states trivially. -/
theorem QueryM.preservesStored_all {Db E α : Type} [DbState Db] (q : QueryM Db E α) (I : Db → Prop) :
    q.PreservesStored I :=
  (QueryM.preserves_all q I).toStored

@[simp] theorem preservesStored_pure {eff : Effect} {Db E α : Type} [DbState Db]
    (a : α) (I : Db → Prop) : (DbM.pure a : DbM eff Db E α).PreservesStored I :=
  fun _ _ _ hI => hI

@[simp] theorem preservesStored_abort {eff : Effect} {Db E α : Type} [DbState Db]
    (e : E) (I : Db → Prop) : (DbM.abort e : DbM eff Db E α).PreservesStored I :=
  fun _ _ _ _ => trivial

theorem PreservesStored.and {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {I J : Db → Prop} (hI : t.PreservesStored I) (hJ : t.PreservesStored J) :
    t.PreservesStored (fun db => I db ∧ J db) :=
  fun m db hs ⟨hi, hj⟩ => wp_and (hI m db hs hi) (hJ m db hs hj)

/-- Every write command in an indexed GADT `Cmd : Type → Type` preserves `I` on stored states. -/
def CmdPreservesStored {Db E : Type} [DbState Db] {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db E R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).PreservesStored I

theorem CmdPreserves.toStored {Db E : Type} [DbState Db] {Cmd : Type → Type}
    {runCmd : ∀ {R}, Cmd R → TxnM Db E R} {I : Db → Prop}
    (h : CmdPreserves runCmd I) : CmdPreservesStored runCmd I :=
  fun c => (h c).toStored

/-- Two-state transition obligation on stored states: from any stored pre-state `db` satisfying
`I`, every committed run of `t` ends in a post-state `db'` satisfying `T db db'`. -/
def StepPreservesStored {eff : Effect} {Db E α : Type} [DbState Db]
    (t : DbM eff Db E α) (I : Db → Prop) (T : Db → Db → Prop) : Prop :=
  ∀ m db, DbState.Stored db → I db → t.wp (fun _ db' => T db db') m db

theorem StepPreservesStored.run_ok {eff : Effect} {Db E α : Type} [DbState Db]
    {t : DbM eff Db E α} {I : Db → Prop} {T : Db → Db → Prop}
    (hp : t.StepPreservesStored I T) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hs : DbState.Stored db) (hdb : I db) {a : α} {db' : Db} {i' : Nat}
    (hrun : t.run m ids i db = .ok (a, db', i')) : T db db' :=
  wp_sound t (fun _ db' => T db db') m db (hp m db hs hdb) ids i a db' i' hrun

/-- Unconditional two-state preservation implies stored-state two-state preservation. -/
theorem StepPreserves.toStored {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {I : Db → Prop} {T : Db → Db → Prop} (hp : t.StepPreserves I T) : t.StepPreservesStored I T :=
  fun m db _ hdb => hp m db hdb

@[simp] theorem stepPreservesStored_abort {eff : Effect} {Db E α : Type} [DbState Db]
    (e : E) (I : Db → Prop) (T : Db → Db → Prop) :
    (DbM.abort e : DbM eff Db E α).StepPreservesStored I T :=
  fun _ _ _ _ => trivial

theorem StepPreservesStored.mono {eff : Effect} {Db E α : Type} [DbState Db] {t : DbM eff Db E α}
    {I I' : Db → Prop} {T T' : Db → Db → Prop} (h : t.StepPreservesStored I T)
    (hI : ∀ db, DbState.Stored db → I' db → I db) (hT : ∀ db db', T db db' → T' db db') :
    t.StepPreservesStored I' T' :=
  fun m db hs hi' => wp_mono (h m db hs (hI db hs hi')) fun _ db' ht => hT db db' ht

/-- Every write command in `Cmd` satisfies `StepPreservesStored I T`. -/
def CmdStepPreservesStored {Db E : Type} [DbState Db] {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db E R) (I : Db → Prop) (T : Db → Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).StepPreservesStored I T

theorem CmdStepPreserves.toStored {Db E : Type} [DbState Db] {Cmd : Type → Type}
    {runCmd : ∀ {R}, Cmd R → TxnM Db E R} {I : Db → Prop} {T : Db → Db → Prop}
    (h : CmdStepPreserves runCmd I T) : CmdStepPreservesStored runCmd I T :=
  fun c => (h c).toStored

/-! ### `QueryM.runQuery` monadic unfolding & congruence -/

theorem query_run_i_eq {Db E α : Type} [DbState Db] (q : QueryM Db E α) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db : Db) {a : α} {db' : Db} {i' : Nat}
    (h : q.run m ids i db = .ok (a, db', i')) : i' = i := by
  induction q generalizing i db db' i' with
  | pure _ =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.2.symm
  | abort _ => cases h
  | moment k ih => exact ih m i db h
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) i db h
  | readPure _ _ =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.2.symm
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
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
        exact (ihk (a₁, b₁) i₂ db₂ h).trans ((ihr i₁ db₁ hr).trans (ihl i db hl))
  | bothPure l r _ ihl ihr =>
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
        simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
        exact h.2.2.symm.trans ((ihr i₁ db₁ hr).trans (ihl i db hl))

@[simp] theorem runQuery_pure {Db E α : Type} [DbState Db] (a : α) (m : Moment) (db : Db) :
    (pure a : QueryM Db E α).runQuery m db = .ok a := rfl

@[simp] theorem runQuery_abort {Db E α : Type} [DbState Db] (e : E) (m : Moment) (db : Db) :
    (DbM.abort e : QueryM Db E α).runQuery m db = .error e := rfl

@[simp] theorem runQuery_nowMs {Db E : Type} [DbState Db] (m : Moment) (db : Db) :
    (nowMs : QueryM Db E Int64).runQuery m db = .ok (Int64.ofNat m.now_ms) := rfl

@[simp] theorem runQuery_now {Db E : Type} [DbState Db] (m : Moment) (db : Db) :
    (now : QueryM Db E Instant).runQuery m db = .ok m.instant := rfl

/-- Mapping the abort maps the run's error and changes no step. -/
theorem run_mapError {eff : Effect} {Db E E' α : Type} [DbState Db] (f : E → E')
    (t : DbM eff Db E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : Db) :
    (t.mapError f).run m ids i db = (t.run m ids i db).mapError f := by
  induction t generalizing i db with
  | pure _ | abort _ | readPure _ _ | writePure _ _ _ => rfl
  | moment k ih => exact ih m i db
  | freshIdK _ k ih => exact ih (ids i) (i + 1) db
  | read op k ih => exact ih (op.eval db) i db
  | write _ op k ih => exact ih (op.eval db).1 i (op.eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [mapError, run, ihl]
    cases l.run m ids i db with
    | error _ => rfl
    | ok res₁ =>
      rcases res₁ with ⟨a, db₁, i₁⟩
      simp only [Except.mapError, ihr]
      cases r.run m ids i₁ db₁ with
      | error _ => rfl
      | ok res₂ => exact ihk _ _ _
  | bothPure l r _ ihl ihr =>
    simp only [mapError, run, ihl]
    cases l.run m ids i db with
    | error _ => rfl
    | ok res₁ =>
      rcases res₁ with ⟨a, db₁, i₁⟩
      simp only [Except.mapError, ihr]
      cases r.run m ids i₁ db₁ with
      | error _ => rfl
      | ok res₂ => rfl

/-- A query whose abort is mapped answers the same rows, or the mapped abort. -/
@[simp] theorem runQuery_mapError {Db E E' α : Type} [DbState Db] (f : E → E') (q : QueryM Db E α)
    (m : Moment) (db : Db) : (q.mapError f).runQuery m db = (q.runQuery m db).mapError f := by
  simp only [runQuery, run_mapError]
  cases q.run m (fun _ => 0) 0 db <;> rfl

theorem runQuery_bind {Db E α β : Type} [DbState Db] (q : QueryM Db E α)
    (k : α → QueryM Db E β) (m : Moment) (db : Db) :
    (q >>= k).runQuery m db =
      match q.runQuery m db with
      | .ok a => (k a).runQuery m db
      | .error e => .error e := by
  unfold runQuery
  rw [bind_eq, run_bind]
  cases hq : q.run m (fun _ => 0) 0 db with
  | error e => rfl
  | ok res =>
    rcases res with ⟨a, db', i'⟩
    have hdb := query_run_db_eq q m (fun _ => 0) 0 db hq
    have hi := query_run_i_eq q m (fun _ => 0) 0 db hq
    subst hdb hi
    rfl

theorem runQuery_map {Db E α β : Type} [DbState Db] (f : α → β) (q : QueryM Db E α)
    (m : Moment) (db : Db) :
    (f <$> q).runQuery m db = (q.runQuery m db).map f := by
  simp only [runQuery, run_map]
  cases q.run m (fun _ => 0) 0 db <;> rfl

theorem bind_runQuery_congr {Db E α β : Type} [DbState Db]
    {q₁ q₂ : QueryM Db E α} {k₁ k₂ : α → QueryM Db E β} {m : Moment} {db₁ db₂ : Db}
    (hq : q₁.runQuery m db₁ = q₂.runQuery m db₂)
    (hk : ∀ a, q₁.runQuery m db₁ = .ok a → (k₁ a).runQuery m db₁ = (k₂ a).runQuery m db₂) :
    (q₁ >>= k₁).runQuery m db₁ = (q₂ >>= k₂).runQuery m db₂ := by
  rw [runQuery_bind, runQuery_bind]
  cases h : q₁.runQuery m db₁ with
  | error e => rw [← hq, h]
  | ok a =>
    rw [← hq, h]
    exact hk a h

theorem both_runQuery {Db E α β : Type} [DbState Db] (l : QueryM Db E α) (r : QueryM Db E β)
    (m : Moment) (db : Db) :
    (both l r).runQuery m db =
      match l.runQuery m db with
      | .error e => .error e
      | .ok a => (r.runQuery m db).map (a, ·) := by
  simp only [both, runQuery, DbM.run]
  cases hl : l.run m (fun _ => 0) 0 db with
  | error e => rfl
  | ok res₁ =>
    rcases res₁ with ⟨a, db₁, i₁⟩
    have hdb₁ := query_run_db_eq l m (fun _ => 0) 0 db hl
    have hi₁ := query_run_i_eq l m (fun _ => 0) 0 db hl
    rw [hdb₁, hi₁]
    cases hr : r.run m (fun _ => 0) 0 db with
    | error e => simp [hr, Except.map]
    | ok res₂ =>
      rcases res₂ with ⟨b, db₂, i₂⟩
      simp [hr, Except.map]


/-- A total `DbM` with `Empty` error type has the same `wpGen` for any error postcondition. -/
theorem wpGen_empty_err {eff : Effect} {Db α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (t : DbM eff Db Empty α) (postOk : α → Db → Prop) (postErr₁ postErr₂ : Empty → Prop)
    (m : Moment) (db : Db) :
    t.wpGen fresh postOk postErr₁ m db ↔ t.wpGen fresh postOk postErr₂ m db := by
  have : postErr₁ = postErr₂ := funext nofun
  rw [this]

/-- **A read that cannot abort, in a transaction, as a weakest precondition**: what the read
gives (`DbM.liftTotal`, the `MonadLift` of a `QueryM Db Empty`). -/
@[simp] theorem wpGen_liftTotal {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (q : QueryM Db Empty α) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (liftTotal (E := E) q).wpGen fresh postOk postErr m db ↔
      q.wpGen (fun _ _ => True) postOk (fun e => nomatch e) m db := by
  rw [liftTotal, wpGen_liftQuery, wpGen_mapError]
  exact wpGen_empty_err _ q postOk _ _ m db

/-- The lift Lean inserts for a read that cannot abort, where a transaction is expected, is
`liftTotal`. -/
@[simp] theorem liftM_liftTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α) :
    (liftM q : TxnM Db E α) = liftTotal q := rfl

/-- The lift Lean inserts for a read that cannot abort, where a read of another error type is
expected, is `mapError` of the empty function. -/
@[simp] theorem liftM_mapError {Db E α : Type} [DbState Db] (q : QueryM Db Empty α) :
    (liftM q : QueryM Db E α) = q.mapError nofun := rfl

theorem wp_liftTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (liftTotal (E := E) q).wp post m db ↔ q.wp post m db :=
  (wpGen_liftTotal _ q post _ m db).trans (wpGen_empty_err _ q post _ _ m db)

theorem wpTotal_liftTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (liftTotal (E := E) q).wpTotal post m db ↔ q.wpTotal post m db :=
  (wpGen_liftTotal _ q post _ m db).trans (wpGen_empty_err _ q post _ _ m db)

theorem wpResult_liftTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (liftTotal q).wpResult postOk postErr m db ↔ q.wpResult postOk (fun e => nomatch e) m db :=
  wpGen_liftTotal _ q postOk postErr m db

/-- Running `DbM.ofTotal q` as a query is running `q` and mapping its empty error type. -/
@[simp] theorem runQuery_ofTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α)
    (m : Moment) (db : Db) :
    (ofTotal (E := E) q).runQuery m db = (q.runQuery m db).mapError nofun := by
  rw [ofTotal, runQuery_mapError]
  cases q.runQuery m db with
  | ok _ => rfl
  | error e => exact nomatch e

/-- `DbM.ofTotal` preserves `wpGen` (a total step never aborts, so no error postcondition is needed). -/
@[simp] theorem wpGen_ofTotal {eff : Effect} {Db E α : Type} [DbState Db] (fresh : Int64 → Db → Prop)
    (t : DbM eff Db Empty α) (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (ofTotal (E := E) t).wpGen fresh postOk postErr m db ↔
      t.wpGen fresh postOk (fun e => nomatch e) m db := by
  rw [ofTotal, wpGen_mapError]
  exact wpGen_empty_err fresh t postOk _ _ m db

theorem wp_ofTotal {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db Empty α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (ofTotal (E := E) t).wp post m db ↔ t.wp post m db :=
  (wpGen_ofTotal _ t post _ m db).trans (wpGen_empty_err _ t post _ _ m db)

theorem wpTotal_ofTotal {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db Empty α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (ofTotal (E := E) t).wpTotal post m db ↔ t.wpTotal post m db :=
  (wpGen_ofTotal _ t post _ m db).trans (wpGen_empty_err _ t post _ _ m db)

theorem wpTotalFresh_ofTotal {eff : Effect} {Db E α : Type} [DbState Db]
    (fresh : Int64 → Db → Prop) (t : DbM eff Db Empty α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (ofTotal (E := E) t).wpTotalFresh fresh post m db ↔ t.wpTotalFresh fresh post m db :=
  (wpGen_ofTotal fresh t post _ m db).trans (wpGen_empty_err fresh t post _ _ m db)

theorem wpResult_ofTotal {eff : Effect} {Db E α : Type} [DbState Db] (t : DbM eff Db Empty α)
    (postOk : α → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (ofTotal t).wpResult postOk postErr m db ↔ t.wpResult postOk (fun e => nomatch e) m db :=
  wpGen_ofTotal _ t postOk postErr m db

end DbM

namespace TableRef

variable {Db K V : Type} [DbState Db]

/-! ### Unified `wpGen` lemmas for `TableRef` operations (covering `wp`, `wpTotal`, `wpTotalFresh`, `wpResult`) -/

@[simp, db_wp_simps] theorem wpGen_get {eff : Effect} {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).get k) db := .rfl

@[simp, db_wp_simps] theorem wpGen_contains {eff : Effect} {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) (E := E) k).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).contains k) db := .rfl

@[simp, db_wp_simps] theorem wpGen_getMany {eff : Effect} {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (ks : List K)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) (E := E) ks).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).getMany ks) db := .rfl

@[simp, db_wp_simps] theorem wpGen_getManyChunked {eff : Effect} {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (ks : List K)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.getManyChunked (eff := eff) (E := E) ks).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).getMany ks) db := by
  cases ks with
  | nil =>
    rw [TableRef.getManyChunked]
    simp only [Pure.pure, DbM.wpGen_pure, TableMap.getMany, List.filterMap_nil]
  | cons k rest =>
    rw [TableRef.getManyChunked]
    simp only [Bind.bind, Pure.pure, DbM.wpGen_bind, wpGen_getMany, DbM.wpGen_pure]
    rw [wpGen_getManyChunked fresh t ((k :: rest).drop Sql.Scan.in_max)]
    have happ : (t.getMap db).getMany ((k :: rest).take Sql.Scan.in_max) ++
        (t.getMap db).getMany ((k :: rest).drop Sql.Scan.in_max) =
        (t.getMap db).getMany (k :: rest) := by
      simp only [TableMap.getMany]
      rw [← List.filterMap_append, List.take_append_drop]
    simp only [happ]
termination_by ks.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hin : 0 < Sql.Scan.in_max := by decide
  omega

@[simp, db_wp_simps] theorem wpGen_countWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (postOk : Nat → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) (E := E) w).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).countWhere w.eval) db := .rfl

@[simp, db_wp_simps] theorem wpGen_existsWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) (E := E) w).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).existsWhere w.eval) db := .rfl

@[simp, db_wp_simps] theorem wpGen_scanWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec) (limit : Nat)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) (E := E) w order limit).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

@[simp, db_wp_simps] theorem wpGen_scanKeyset {eff : Effect} {E C : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : KeysetOrder t.codec C) (page : KeysetPage C) (limit : Nat)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) (E := E) w order page limit).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).scanKeyset w.eval order.toOrderBy.before
        (order.cursorOfPage page) (fun c v => c.eval v) limit) db := .rfl

@[simp, db_wp_simps] theorem wpGen_countFilter {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (f : QueryFilter t)
    (postOk : Nat → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.countFilter (eff := eff) (E := E) f).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).countWhere (f.eval db)) db := .rfl

@[simp, db_wp_simps] theorem wpGen_existsFilter {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (f : QueryFilter t)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.existsFilter (eff := eff) (E := E) f).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).existsWhere (f.eval db)) db := .rfl

@[simp, db_wp_simps] theorem wpGen_scanFilter {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (f : QueryFilter t)
    (order : OrderBy t.codec) (limit : Nat)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.scanFilter (eff := eff) (E := E) f order limit).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).scanInOrder (f.eval db) order.before limit) db := .rfl

@[simp, db_wp_simps] theorem wpGen_scanKeysetFilter {eff : Effect} {E C : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (f : QueryFilter t)
    (order : KeysetOrder t.codec C) (page : KeysetPage C) (limit : Nat)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.scanKeysetFilter (eff := eff) (E := E) f order page limit).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).scanKeyset (f.eval db) order.toOrderBy.before
        (order.cursorOfPage page) (fun c v => c.eval v) limit) db := .rfl

@[simp, db_wp_simps] theorem wpGen_sumWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) (henc : col.encode = ColumnValue.toValue)
    (postOk : Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) (E := E) w col henc).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).sumWhere w.eval col.get) db := .rfl

@[simp, db_wp_simps] theorem wpGen_minWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) (henc : col.encode = ColumnValue.toValue)
    (postOk : Option Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) (E := E) w col henc).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).minWhere w.eval col.get) db := .rfl

@[simp, db_wp_simps] theorem wpGen_maxWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) (henc : col.encode = ColumnValue.toValue)
    (postOk : Option Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) (E := E) w col henc).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).maxWhere w.eval col.get) db := .rfl

@[simp, db_wp_simps] theorem wpGen_avgWhere {eff : Effect} {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) (henc : col.encode = ColumnValue.toValue)
    (postOk : Option (Int64 × Nat) → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) (E := E) w col henc).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).avgWhere w.eval col.get) db := .rfl

@[simp, db_wp_simps] theorem wpGen_countBy {eff : Effect} {E β : Type}
    [ColumnValue β] [BEq β] [LawfulBEq β] (fresh : Int64 → Db → Prop)
    (t : TableRef Db K V) (col : Column t.codec β) (w : WhereClause t.codec)
    (order : Sql.GroupOrder) (limit : Nat) (henc : col.encode = ColumnValue.toValue)
    (postOk : List (β × Nat) → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.countBy (eff := eff) (E := E) col w order limit henc).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).countBy w.eval col.get
        (fun a b => Sql.Value.compare (col.encode a) (col.encode b))
        (order.beforeOn col.encode) limit) db := .rfl

@[simp, db_wp_simps] theorem wpGen_insert {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk ((t.getMap db).insert (t.codec.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.keyOf v) v).2) := by
  simp only [insert, DbM.wpGen_writePure, insertOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_insert_ {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Unit → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.insert_ (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk () db
      else postOk () (t.setMap db ((t.getMap db).insert (t.codec.keyOf v) v).2) := by
  simp only [insert_, DbM.wpGen_writePure, insertOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_upsert {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.upsert (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk true (t.setMap db ((t.getMap db).upsert (t.codec.keyOf v) v)) := by
  simp only [upsert, DbM.wpGen_writePure, upsertOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_upsert_ {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Unit → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.upsert_ (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk () db
      else postOk () (t.setMap db ((t.getMap db).upsert (t.codec.keyOf v) v)) := by
  simp only [upsert_, DbM.wpGen_writePure, upsertOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_replace {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.replace (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).2) := by
  simp only [replace, DbM.wpGen_writePure, replaceOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_replace_ {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Unit → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.replace_ (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk () db
      else postOk () (t.setMap db ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).2) := by
  simp only [replace_, DbM.wpGen_writePure, replaceOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_replaceReturning {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (v : V)
    (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.replaceReturning (E := E) v).wpGen fresh postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk none db
      else postOk ((t.getMap db).updateReturning (t.codec.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).updateReturning (t.codec.keyOf v) (fun _ => v)).2) := by
  simp only [replaceReturning, DbM.wpGen_writePure, replaceReturningOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_patch {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) (postOk : Bool → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.patch (E := E) k sets).wpGen fresh postOk postErr m db ↔
      postOk (t.patchMap (t.getMap db) k sets).1.isSome
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

@[simp, db_wp_simps] theorem wpGen_patchReturning {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) (postOk : Option V → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.patchReturning (E := E) k sets).wpGen fresh postOk postErr m db ↔
      postOk (t.patchMap (t.getMap db) k sets).1
        (t.setMap db (t.patchMap (t.getMap db) k sets).2) := .rfl

@[simp, db_wp_simps] theorem wpGen_updateWhere {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) (postOk : List V → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.updateWhere (E := E) w sets).wpGen fresh postOk postErr m db ↔
      if t.updateWhereClashes (t.getMap db) w sets then postOk [] db
      else postOk (((t.getMap db).updateWhere w.eval sets.apply).1.mergeSort (OrderBy.pk (t := t.codec)).before)
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := by
  simp only [updateWhere, DbM.wpGen_writePure, updateWhereOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_updateWhereCount {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) (postOk : Nat → Db → Prop) (postErr : E → Prop)
    (m : Moment) (db : Db) :
    (t.updateWhereCount (E := E) w sets).wpGen fresh postOk postErr m db ↔
      if t.updateWhereClashes (t.getMap db) w sets then postOk 0 db
      else postOk ((t.getMap db).updateWhere w.eval sets.apply).1.length
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := by
  simp only [updateWhereCount, DbM.wpGen_writePure, updateWhereCountOp]
  split <;> rfl

@[simp, db_wp_simps] theorem wpGen_delete {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.delete (E := E) k).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

@[simp, db_wp_simps] theorem wpGen_delete_ {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (postOk : Unit → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.delete_ (E := E) k).wpGen fresh postOk postErr m db ↔
      postOk () (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

@[simp, db_wp_simps] theorem wpGen_deleteReturning {E : Type} [BEq K] [LawfulBEq K]
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (k : K)
    (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning (E := E) k).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

@[simp, db_wp_simps] theorem wpGen_deleteWhere {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere (E := E) w).wpGen fresh postOk postErr m db ↔
      postOk (((t.getMap db).deleteWhere w.eval).1.mergeSort (OrderBy.pk (t := t.codec)).before)
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

@[simp, db_wp_simps] theorem wpGen_deleteWhereCount {E : Type}
    (fresh : Int64 → Db → Prop) (t : TableRef Db K V) (w : WhereClause t.codec)
    (postOk : Nat → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount (E := E) w).wpGen fresh postOk postErr m db ↔
      postOk ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

/-! ### Mode-specific `TableRef` specializations -/

theorem wp_get {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wp post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wp_scanWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec) (limit : Nat) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) (E := E) w order limit).wp post m db ↔
      post ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

theorem wp_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wp post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).insert (t.codec.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.keyOf v) v).2) :=
  wpGen_insert _ t v post _ m db

theorem wp_replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.replace (E := E) v).wp post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).2) :=
  wpGen_replace _ t v post _ m db

theorem wp_deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount (E := E) w).wp post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpTotal_get {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wpTotal post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wpTotal_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wpTotal post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).insert (t.codec.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.keyOf v) v).2) :=
  wpGen_insert _ t v post _ m db

theorem wpTotal_replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.replace (E := E) v).wpTotal post m db ↔
      if t.clashes (t.getMap db) v then post false db
      else post ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.keyOf v) (fun _ => v)).2) :=
  wpGen_replace _ t v post _ m db

theorem wpTotal_deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount (E := E) w).wpTotal post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpResult_get {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) (E := E) k).wpResult postOk postErr m db ↔
      postOk ((t.getMap db).get k) db := .rfl

theorem wpResult_scanWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec) (limit : Nat)
    (postOk : List V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) (E := E) w order limit).wpResult postOk postErr m db ↔
      postOk ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

theorem wpResult_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.insert (E := E) v).wpResult postOk postErr m db ↔
      if t.clashes (t.getMap db) v then postOk false db
      else postOk ((t.getMap db).insert (t.codec.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.keyOf v) v).2) :=
  wpGen_insert _ t v postOk postErr m db

/-! ### `TableRef` read evaluation & congruence lemmas -/

@[simp] theorem get_runQuery {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (m : Moment) (db : Db) :
    (t.get (eff := .read) (E := E) k).runQuery m db = .ok ((t.getMap db).get k) := rfl

@[simp] theorem contains_runQuery {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (m : Moment) (db : Db) :
    (t.contains (eff := .read) (E := E) k).runQuery m db = .ok ((t.getMap db).contains k) := rfl

@[simp] theorem getMany_runQuery {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (ks : List K)
    (m : Moment) (db : Db) :
    (t.getMany (eff := .read) (E := E) ks).runQuery m db = .ok ((t.getMap db).getMany ks) := rfl

@[simp] theorem countWhere_runQuery {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (m : Moment) (db : Db) :
    (t.countWhere (eff := .read) (E := E) w).runQuery m db =
      .ok ((t.getMap db).countWhere w.eval) := rfl

@[simp] theorem existsWhere_runQuery {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (m : Moment) (db : Db) :
    (t.existsWhere (eff := .read) (E := E) w).runQuery m db =
      .ok ((t.getMap db).existsWhere w.eval) := rfl

@[simp] theorem scanWhere_runQuery {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec) (limit : Nat) (m : Moment) (db : Db) :
    (t.scanWhere (eff := .read) (E := E) w order limit).runQuery m db =
      .ok ((t.getMap db).scanInOrder w.eval order.before limit) := rfl

@[simp] theorem scanKeyset_runQuery {E C : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : KeysetOrder t.codec C) (page : KeysetPage C) (limit : Nat)
    (m : Moment) (db : Db) :
    (t.scanKeyset (eff := .read) (E := E) w order page limit).runQuery m db =
      .ok ((t.getMap db).scanKeyset w.eval order.toOrderBy.before
        (order.cursorOfPage page) (fun c v => c.eval v) limit) := rfl

@[simp] theorem countFilter_runQuery {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (m : Moment) (db : Db) :
    (t.countFilter (eff := .read) (E := E) f).runQuery m db =
      .ok ((t.getMap db).countWhere (f.eval db)) := rfl

@[simp] theorem existsFilter_runQuery {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (m : Moment) (db : Db) :
    (t.existsFilter (eff := .read) (E := E) f).runQuery m db =
      .ok ((t.getMap db).existsWhere (f.eval db)) := rfl

@[simp] theorem scanFilter_runQuery {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : OrderBy t.codec) (limit : Nat) (m : Moment) (db : Db) :
    (t.scanFilter (eff := .read) (E := E) f order limit).runQuery m db =
      .ok ((t.getMap db).scanInOrder (f.eval db) order.before limit) := rfl

@[simp] theorem scanKeysetFilter_runQuery {E C : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : KeysetOrder t.codec C) (page : KeysetPage C) (limit : Nat)
    (m : Moment) (db : Db) :
    (t.scanKeysetFilter (eff := .read) (E := E) f order page limit).runQuery m db =
      .ok ((t.getMap db).scanKeyset (f.eval db) order.toOrderBy.before
        (order.cursorOfPage page) (fun c v => c.eval v) limit) := rfl

@[simp] theorem countBy_runQuery {E β : Type} [ColumnValue β] [BEq β] [LawfulBEq β]
    (t : TableRef Db K V) (col : Column t.codec β) (w : WhereClause t.codec)
    (order : Sql.GroupOrder) (limit : Nat) (henc : col.encode = ColumnValue.toValue)
    (m : Moment) (db : Db) :
    (t.countBy (eff := .read) (E := E) col w order limit henc).runQuery m db =
      .ok ((t.getMap db).countBy w.eval col.get
        (fun a b => Sql.Value.compare (col.encode a) (col.encode b))
        (order.beforeOn col.encode) limit) := rfl

theorem get_congr {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (m : Moment) {db₁ db₂ : Db} (h : (t.getMap db₁).get k = (t.getMap db₂).get k) :
    (t.get (eff := .read) (E := E) k).runQuery m db₁ =
      (t.get (eff := .read) (E := E) k).runQuery m db₂ := by
  simp [h]

theorem getMany_congr {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (ks : List K)
    (m : Moment) {db₁ db₂ : Db}
    (h : ∀ k ∈ ks, (t.getMap db₁).get k = (t.getMap db₂).get k) :
    (t.getMany (eff := .read) (E := E) ks).runQuery m db₁ =
      (t.getMany (eff := .read) (E := E) ks).runQuery m db₂ := by
  simp [TableMap.getMany_eq_of_get_eq h]

theorem countWhere_congr {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (m : Moment) {db₁ db₂ : Db}
    (h : (t.getMap db₁).filter w.eval = (t.getMap db₂).filter w.eval) :
    (t.countWhere (eff := .read) (E := E) w).runQuery m db₁ =
      (t.countWhere (eff := .read) (E := E) w).runQuery m db₂ := by
  simp [TableMap.countWhere_eq_of_filter_eq h]

theorem existsWhere_congr {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (m : Moment) {db₁ db₂ : Db}
    (h : (t.getMap db₁).filter w.eval = (t.getMap db₂).filter w.eval) :
    (t.existsWhere (eff := .read) (E := E) w).runQuery m db₁ =
      (t.existsWhere (eff := .read) (E := E) w).runQuery m db₂ := by
  simp [TableMap.existsWhere_eq_of_filter_eq h]

theorem scanWhere_congr {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec) (limit : Nat) (m : Moment) {db₁ db₂ : Db}
    (h : (t.getMap db₁).filter w.eval = (t.getMap db₂).filter w.eval) :
    (t.scanWhere (eff := .read) (E := E) w order limit).runQuery m db₁ =
      (t.scanWhere (eff := .read) (E := E) w order limit).runQuery m db₂ := by
  simp [TableMap.scanInOrder_eq_of_filter_eq _ _ h]

theorem countBy_congr {E β : Type} [ColumnValue β] [BEq β] [LawfulBEq β]
    (t : TableRef Db K V) (col : Column t.codec β) (w : WhereClause t.codec)
    (order : Sql.GroupOrder) (limit : Nat) (henc : col.encode = ColumnValue.toValue)
    (m : Moment) {db₁ db₂ : Db}
    (h : (t.getMap db₁).filter w.eval = (t.getMap db₂).filter w.eval) :
    (t.countBy (eff := .read) (E := E) col w order limit henc).runQuery m db₁ =
      (t.countBy (eff := .read) (E := E) col w order limit henc).runQuery m db₂ := by
  simp [TableMap.countBy, h]

theorem countFilter_congr {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (m : Moment) {db₁ db₂ : Db}
    (hf : ∀ v, f.eval db₁ v = f.eval db₂ v)
    (h : (t.getMap db₁).filter (f.eval db₁) = (t.getMap db₂).filter (f.eval db₂)) :
    (t.countFilter (eff := .read) (E := E) f).runQuery m db₁ =
      (t.countFilter (eff := .read) (E := E) f).runQuery m db₂ := by
  have heq : f.eval db₁ = f.eval db₂ := funext hf
  rw [← heq] at h
  simp [← heq, TableMap.countWhere_eq_of_filter_eq h]

theorem existsFilter_congr {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (m : Moment) {db₁ db₂ : Db}
    (hf : ∀ v, f.eval db₁ v = f.eval db₂ v)
    (h : (t.getMap db₁).filter (f.eval db₁) = (t.getMap db₂).filter (f.eval db₂)) :
    (t.existsFilter (eff := .read) (E := E) f).runQuery m db₁ =
      (t.existsFilter (eff := .read) (E := E) f).runQuery m db₂ := by
  have heq : f.eval db₁ = f.eval db₂ := funext hf
  rw [← heq] at h
  simp [← heq, TableMap.existsWhere_eq_of_filter_eq h]

theorem scanFilter_congr {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : OrderBy t.codec) (limit : Nat) (m : Moment) {db₁ db₂ : Db}
    (hf : ∀ v, f.eval db₁ v = f.eval db₂ v)
    (h : (t.getMap db₁).filter (f.eval db₁) = (t.getMap db₂).filter (f.eval db₂)) :
    (t.scanFilter (eff := .read) (E := E) f order limit).runQuery m db₁ =
      (t.scanFilter (eff := .read) (E := E) f order limit).runQuery m db₂ := by
  have heq : f.eval db₁ = f.eval db₂ := funext hf
  rw [← heq] at h
  simp [← heq, TableMap.scanInOrder_eq_of_filter_eq _ _ h]

theorem scanKeysetFilter_congr {E C : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : KeysetOrder t.codec C) (page : KeysetPage C) (limit : Nat)
    (m : Moment) {db₁ db₂ : Db}
    (hf : ∀ v, f.eval db₁ v = f.eval db₂ v)
    (h : (t.getMap db₁).filter (f.eval db₁) = (t.getMap db₂).filter (f.eval db₂)) :
    (t.scanKeysetFilter (eff := .read) (E := E) f order page limit).runQuery m db₁ =
      (t.scanKeysetFilter (eff := .read) (E := E) f order page limit).runQuery m db₂ := by
  have heq : f.eval db₁ = f.eval db₂ := funext hf
  rw [← heq] at h
  simp only [scanKeysetFilter_runQuery, ← heq]
  refine congrArg Except.ok (TableMap.scanKeyset_eq_of_filter_eq _ _ _ _ ?_)
  rw [TableMap.filter_and, TableMap.filter_and, h]

/-- **`modify` as a weakest precondition**: with no row at `k`, `false` and the database as
it was; with row `v`, `true` and `f v` stored at `k` when `f v` keeps its key and clashes with no
`UNIQUE` index, else `false` and the database as it was. -/
theorem wpGen_modify {E : Type} [BEq K] [LawfulBEq K] (fresh : Int64 → Db → Prop)
    (t : TableRef Db K V) (k : K) (f : V → V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.modify (E := E) k f).wpGen fresh postOk postErr m db ↔
      match (t.getMap db).get k with
      | none => postOk false db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          postOk true (t.setMap db ((t.getMap db).upsert k (f v)))
        else postOk false db := by
  simp only [modify, DbM.bind_eq, DbM.wpGen_bind, wpGen_get, DbM.pure_eq]
  cases hg : (t.getMap db).get k with
  | none => simp
  | some v =>
    by_cases hk : (t.codec.keyOf (f v) == k) = true
    · have hk' := beq_iff_eq.mp hk
      cases hc : t.clashes (t.getMap db) (f v) <;>
        simp [hc, wpGen_replace, hk', TableMap.update, TableMap.updateReturning, hg]
    · simp [hk]

/-- **`modifyReturning` as a weakest precondition**: as `wpGen_modify`, answering the row stored
(`some (f v)`) where that answers `true`, and `none` where it answers `false`. -/
theorem wpGen_modifyReturning {E : Type} [BEq K] [LawfulBEq K] (fresh : Int64 → Db → Prop)
    (t : TableRef Db K V) (k : K) (f : V → V)
    (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.modifyReturning (E := E) k f).wpGen fresh postOk postErr m db ↔
      match (t.getMap db).get k with
      | none => postOk none db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          postOk (some (f v)) (t.setMap db ((t.getMap db).upsert k (f v)))
        else postOk none db := by
  simp only [modifyReturning, DbM.bind_eq, DbM.wpGen_bind, wpGen_get, DbM.pure_eq]
  cases hg : (t.getMap db).get k with
  | none => simp
  | some v =>
    by_cases hk : (t.codec.keyOf (f v) == k) = true
    · have hk' := beq_iff_eq.mp hk
      cases hc : t.clashes (t.getMap db) (f v) <;>
        simp [hc, wpGen_replaceReturning, hk', TableMap.updateReturning, hg]
    · simp [hk]

/-- **`insertFresh` as a weakest precondition**: draws an `id` satisfying `fresh id db` and inserts
`mkRow id` into `t`, returning `some id` if inserted or `none` (leaving `db` unchanged) on a PK or
unique-index clash. -/
theorem wpGen_insertFresh {E : Type} [BEq K] [LawfulBEq K] (fresh : Int64 → Db → Prop)
    (t : TableRef Db K V) (mkRow : Int64 → V)
    (postOk : Option Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.insertFresh (E := E) mkRow).wpGen fresh postOk postErr m db ↔
      ∀ id : Int64, fresh id db →
        if t.clashes (t.getMap db) (mkRow id) then postOk none db
        else
          let ins := (t.getMap db).insert (t.codec.keyOf (mkRow id)) (mkRow id)
          postOk (if ins.1 then some id else none) (t.setMap db ins.2) := by
  simp only [insertFresh, DbM.wpGen_freshIdK, DbM.wpGen_writePure, insertOp]
  constructor <;> intro h id hf <;> (have hi := h id hf; by_cases hc : t.clashes (t.getMap db) (mkRow id) = true <;> simpa [hc] using hi)

theorem wp_modify {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.modify (E := E) k f).wp post m db ↔
      match (t.getMap db).get k with
      | none => post false db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          post true (t.setMap db ((t.getMap db).upsert k (f v)))
        else post false db :=
  wpGen_modify _ t k f post _ m db

theorem wp_modifyReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (f : V → V) (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.modifyReturning (E := E) k f).wp post m db ↔
      match (t.getMap db).get k with
      | none => post none db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          post (some (f v)) (t.setMap db ((t.getMap db).upsert k (f v)))
        else post none db :=
  wpGen_modifyReturning _ t k f post _ m db

theorem wpTotal_modify {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.modify (E := E) k f).wpTotal post m db ↔
      match (t.getMap db).get k with
      | none => post false db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          post true (t.setMap db ((t.getMap db).upsert k (f v)))
        else post false db :=
  wpGen_modify _ t k f post _ m db

theorem wpTotal_modifyReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (f : V → V) (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.modifyReturning (E := E) k f).wpTotal post m db ↔
      match (t.getMap db).get k with
      | none => post none db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          post (some (f v)) (t.setMap db ((t.getMap db).upsert k (f v)))
        else post none db :=
  wpGen_modifyReturning _ t k f post _ m db

theorem wpResult_modify {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (postOk : Bool → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.modify (E := E) k f).wpResult postOk postErr m db ↔
      match (t.getMap db).get k with
      | none => postOk false db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          postOk true (t.setMap db ((t.getMap db).upsert k (f v)))
        else postOk false db :=
  wpGen_modify _ t k f postOk postErr m db

theorem wpResult_modifyReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (f : V → V) (postOk : Option V → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.modifyReturning (E := E) k f).wpResult postOk postErr m db ↔
      match (t.getMap db).get k with
      | none => postOk none db
      | some v =>
        if t.codec.keyOf (f v) == k && !t.clashes (t.getMap db) (f v) then
          postOk (some (f v)) (t.setMap db ((t.getMap db).upsert k (f v)))
        else postOk none db :=
  wpGen_modifyReturning _ t k f postOk postErr m db

theorem wp_insertFresh {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (mkRow : Int64 → V)
    (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.insertFresh (E := E) mkRow).wp post m db ↔
      ∀ id : Int64,
        if t.clashes (t.getMap db) (mkRow id) then post none db
        else
          let ins := (t.getMap db).insert (t.codec.keyOf (mkRow id)) (mkRow id)
          post (if ins.1 then some id else none) (t.setMap db ins.2) := by
  simp [wpGen_insertFresh]

theorem wpTotal_insertFresh {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (mkRow : Int64 → V) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.insertFresh (E := E) mkRow).wpTotal post m db ↔
      ∀ id : Int64,
        if t.clashes (t.getMap db) (mkRow id) then post none db
        else
          let ins := (t.getMap db).insert (t.codec.keyOf (mkRow id)) (mkRow id)
          post (if ins.1 then some id else none) (t.setMap db ins.2) := by
  simp [wpGen_insertFresh]

theorem wpResult_insertFresh {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (mkRow : Int64 → V) (postOk : Option Int64 → Db → Prop) (postErr : E → Prop) (m : Moment) (db : Db) :
    (t.insertFresh (E := E) mkRow).wpResult postOk postErr m db ↔
      ∀ id : Int64,
        if t.clashes (t.getMap db) (mkRow id) then postOk none db
        else
          let ins := (t.getMap db).insert (t.codec.keyOf (mkRow id)) (mkRow id)
          postOk (if ins.1 then some id else none) (t.setMap db ins.2) := by
  simp [wpGen_insertFresh]

theorem wpTotalFresh_insertFresh {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (mkRow : Int64 → V) (fresh : Int64 → Db → Prop) (post : Option Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (t.insertFresh (E := E) mkRow).wpTotalFresh fresh post m db ↔
      ∀ id : Int64, fresh id db →
        if t.clashes (t.getMap db) (mkRow id) then post none db
        else
          let ins := (t.getMap db).insert (t.codec.keyOf (mkRow id)) (mkRow id)
          post (if ins.1 then some id else none) (t.setMap db ins.2) :=
  wpGen_insertFresh fresh t mkRow post _ m db

/-- **`insertFresh` on a table with no `UNIQUE` secondary index when `fresh` guarantees an unused
key**: unconditionally stores `mkRow id` at `t.codec.keyOf (mkRow id)` and returns `some id` with
no collision branch. -/
theorem wpTotalFresh_insertFresh_of_free {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (mkRow : Int64 → V) (fresh : Int64 → Db → Prop) (post : Option Int64 → Db → Prop)
    (m : Moment) (db : Db)
    (hno : t.table.indexes.filter (·.unique) = [])
    (hfree : ∀ id : Int64, fresh id db → (t.getMap db).get (t.codec.keyOf (mkRow id)) = none) :
    (t.insertFresh (E := E) mkRow).wpTotalFresh fresh post m db ↔
      ∀ id : Int64, fresh id db →
        post (some id) (t.setMap db ((t.getMap db).upsert (t.codec.keyOf (mkRow id)) (mkRow id))) := by
  rw [wpTotalFresh_insertFresh]
  constructor
  · intro h id hf
    have hi := h id hf
    simp only [clashes_eq_false_of_no_unique hno, Bool.false_eq_true, ↓reduceIte,
      TableMap.insert_of_get_none (hfree id hf)] at hi
    exact hi
  · intro h id hf
    simp only [clashes_eq_false_of_no_unique hno, Bool.false_eq_true, ↓reduceIte,
      TableMap.insert_of_get_none (hfree id hf)]
    exact h id hf

/-- **`TableRef.insertFresh` never collides with an existing key**: when `t` has no `UNIQUE`
secondary index, every stored key of `t` has its sequence id in `issued` (`t.KeysIn keyId issued db`),
`keyId (t.codec.keyOf (mkRow id)) = id`, and the drawn id `ids i` is outside `issued`
(`¬ issued (ids i)`), `insertFresh` commits `some (ids i)` and inserts `mkRow (ids i)` at its key
without collision, advancing `KeysIn` to include `ids i`. -/
theorem insertFresh_never_collides {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (keyId : K → Int64) (mkRow : Int64 → V) (issued : Int64 → Prop)
    (hno : t.table.indexes.filter (·.unique) = [])
    (hkey : ∀ id, keyId (t.codec.keyOf (mkRow id)) = id)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : Db}
    (hkeys : t.KeysIn keyId issued db) (hfresh : ¬ issued (ids i)) :
    let id := ids i
    let db' := t.setMap db ((t.getMap db).upsert (t.codec.keyOf (mkRow id)) (mkRow id))
    (t.insertFresh (E := E) mkRow).run m ids i db = .ok (some id, db', i + 1) ∧
      (t.getMap db').get (t.codec.keyOf (mkRow id)) = some (mkRow id) ∧
      t.KeysIn keyId (fun x => issued x ∨ x = id) db' := by
  have hnone : (t.getMap db).get (t.codec.keyOf (mkRow (ids i))) = none :=
    hkeys.get_none hfresh (hkey (ids i))
  refine ⟨?_, ?_, ?_⟩
  · simp [insertFresh, DbM.run, insertOp, clashes_eq_false_of_no_unique hno,
      TableMap.insert_of_get_none hnone]
  · simp [TableMap.get_upsert]
  · exact hkeys.of_upsert (fun _ hx => .inl hx) (.inr (hkey (ids i))) (mkRow (ids i))

end TableRef

/-! ## Table-handle write sets and frame lemmas (`TableHandle`, `DbM.WritesOnly`, `DbM.wp_frame`) -/

/-- An existentially packed `TableRef` into `Db`, so a list of tables with different key/row types
can be named as a write set (`DbM.WritesOnly`). -/
structure TableHandle (Db : Type) [DbState Db] where
  {K V : Type}
  ref : TableRef Db K V

namespace TableHandle

/-- A predicate `P : Db → Prop` reads none of the tables in `ws`: replacing any table in `ws`
preserves `P`. Any predicate depending only on tables disjoint from every handle in `ws` satisfies
this (`preserves_of_disjoint`). -/
def Preserves {Db : Type} [DbState Db] (ws : List (TableHandle Db)) (P : Db → Prop) : Prop :=
  ∀ h ∈ ws, ∀ db m, P db → P (h.ref.setMap db m)

/-- A predicate depending only on table `r` is preserved by writing any table disjoint from `r`. -/
theorem preserves_of_disjoint {Db K V : Type} [DbState Db]
    {ws : List (TableHandle Db)} (r : TableRef Db K V) (Q : TableMap K V → Prop)
    (hd : ∀ h ∈ ws, TableRef.Disjoint r h.ref) :
    TableHandle.Preserves ws (fun db => Q (r.getMap db)) := by
  intro h hh db m hQ
  haveI := hd h hh
  simpa [TableRef.get_set_other] using hQ

end TableHandle

/-- Every transition performed by `op` either leaves `db` unchanged or replaces the map of some
table handle in `ws`. -/
def WriteOp.WritesIn {Db β : Type} [DbState Db] (ws : List (TableHandle Db))
    (op : WriteOp Db β) : Prop :=
  ∀ db, (op.eval db).2 = db ∨ ∃ h ∈ ws, ∃ m, (op.eval db).2 = h.ref.setMap db m

namespace DbM

/-- `t.WritesOnly ws` states that every `.write` step reachable in `t` either leaves the typed
database state unchanged or updates only the map of a table handle in `ws` (`WriteOp.WritesIn`).
Combined with `DbM.wp_frame`, this proves that `t` preserves every predicate reading none of `ws`
(and leaves every disjoint table's map unchanged, `wp_preserves_disjoint`). -/
def WritesOnly {eff : Effect} {Db E α : Type} [DbState Db]
    (ws : List (TableHandle Db)) : DbM eff Db E α → Prop
  | .pure _ | .abort _ | .readPure _ _ => True
  | .moment k => ∀ m, (k m).WritesOnly ws
  | .freshIdK _ k => ∀ id, (k id).WritesOnly ws
  | .read _ k => ∀ r, (k r).WritesOnly ws
  | .write _ op k => op.WritesIn ws ∧ ∀ r, (k r).WritesOnly ws
  | .writePure _ op _ => op.WritesIn ws
  | .bothK l r k => l.WritesOnly ws ∧ r.WritesOnly ws ∧ ∀ ab, (k ab).WritesOnly ws
  | .bothPure l r _ => l.WritesOnly ws ∧ r.WritesOnly ws

/-- **Frame lemma on `DbM.wp`.** A transaction that writes only through table handles in `ws`
preserves every predicate `P` that reads none of them (`TableHandle.Preserves ws P`). -/
theorem wp_frame {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} {P : Db → Prop}
    (hw : t.WritesOnly ws) (hP : TableHandle.Preserves ws P)
    {m : Moment} {db : Db} (hdb : P db) :
    t.wp (fun _ db' => P db') m db := by
  induction t generalizing db with
  | pure _ | readPure _ _ => exact hdb
  | abort _ => trivial
  | moment k ih => exact ih m (hw m) hdb
  | freshIdK _ k ih => intro id _; exact ih id (hw id) hdb
  | read op k ih => exact ih (op.eval db) (hw (op.eval db)) hdb
  | write _ op k ih =>
    rcases hw with ⟨hop, hk⟩
    have hdb' : P (op.eval db).2 := by
      rcases hop db with heq | ⟨h, hh, m', heq⟩
      · rw [heq]; exact hdb
      · rw [heq]; exact hP h hh db m' hdb
    exact ih (op.eval db).1 (hk (op.eval db).1) hdb'
  | writePure _ op _ =>
    rcases hw db with heq | ⟨h, hh, m', heq⟩
    · simp only [wp, wpGen]; rw [heq]; exact hdb
    · simp only [wp, wpGen]; rw [heq]; exact hP h hh db m' hdb
  | bothK l r k ihl ihr ihk =>
    rcases hw with ⟨hl, hr, hk⟩
    simp only [wp, wpGen]
    exact wp_mono (ihl hl hdb) fun a db₁ h₁ =>
      wp_mono (ihr hr h₁) fun b db₂ h₂ => ihk (a, b) (hk (a, b)) h₂
  | bothPure l r _ ihl ihr =>
    rcases hw with ⟨hl, hr⟩
    simp only [wp, wpGen]
    exact wp_mono (ihl hl hdb) fun _ db₁ h₁ => ihr hr h₁

/-- Conjoin a framed predicate `P` onto an existing `wp` postcondition. -/
theorem wp_frame_and {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} {P : Db → Prop} {post : α → Db → Prop}
    (hw : t.WritesOnly ws) (hP : TableHandle.Preserves ws P)
    {m : Moment} {db : Db} (hdb : P db) (hwp : t.wp post m db) :
    t.wp (fun a db' => post a db' ∧ P db') m db :=
  wp_and hwp (wp_frame hw hP hdb)

/-- Conjoin a framed predicate `P` onto an existing `wpTotal` postcondition. -/
theorem wpTotal_frame_and {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} {P : Db → Prop} {post : α → Db → Prop}
    (hw : t.WritesOnly ws) (hP : TableHandle.Preserves ws P)
    {m : Moment} {db : Db} (hdb : P db) (hwp : t.wpTotal post m db) :
    t.wpTotal (fun a db' => post a db' ∧ P db') m db :=
  wpTotal_and hwp (wp_frame hw hP hdb)

/-- Conjoin a framed predicate `P` onto an existing `wpResult` postcondition. -/
theorem wpResult_frame_and {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} {P : Db → Prop}
    {postOk : α → Db → Prop} {postErr : E → Prop}
    (hw : t.WritesOnly ws) (hP : TableHandle.Preserves ws P)
    {m : Moment} {db : Db} (hdb : P db) (hwp : t.wpResult postOk postErr m db) :
    t.wpResult (fun a db' => postOk a db' ∧ P db') postErr m db :=
  wpResult_and hwp (wp_frame hw hP hdb)

/-- A transaction that writes only through `ws` preserves every invariant `P` independent of `ws`. -/
theorem preserves_of_writesOnly {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} {P : Db → Prop}
    (hw : t.WritesOnly ws) (hP : TableHandle.Preserves ws P) :
    t.Preserves P :=
  fun _ _ hdb => wp_frame hw hP hdb

/-- A transaction that writes only through `ws` leaves the map of any table `r` disjoint from every
handle in `ws` completely unchanged. -/
theorem wp_preserves_disjoint {eff : Effect} {Db E α K V : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} (r : TableRef Db K V)
    (hw : t.WritesOnly ws) (hd : ∀ h ∈ ws, TableRef.Disjoint r h.ref)
    (m : Moment) (db : Db) :
    t.wp (fun _ db' => r.getMap db' = r.getMap db) m db :=
  wp_frame hw (TableHandle.preserves_of_disjoint r (fun map => map = r.getMap db) hd) rfl

/-- Single-table frame lemma: a transaction writing only through `t` preserves any predicate `P`
invariant under `t.setMap`. -/
theorem wp_frame_one {eff : Effect} {Db E α K V : Type} [DbState Db]
    {t : TableRef Db K V} {tx : DbM eff Db E α} {P : Db → Prop}
    (hw : tx.WritesOnly [⟨t⟩]) (hP : ∀ db m, P db → P (t.setMap db m))
    {m : Moment} {db : Db} (hdb : P db) :
    tx.wp (fun _ db' => P db') m db :=
  wp_frame hw (fun h hh => by simp only [List.mem_singleton] at hh; subst hh; exact hP) hdb

/-- Single-table preservation: a transaction writing only through `t` preserves any invariant `P`
invariant under `t.setMap`. -/
theorem preserves_of_writesOnly_one {eff : Effect} {Db E α K V : Type} [DbState Db]
    {t : TableRef Db K V} {tx : DbM eff Db E α} {P : Db → Prop}
    (hw : tx.WritesOnly [⟨t⟩]) (hP : ∀ db m, P db → P (t.setMap db m)) :
    tx.Preserves P :=
  fun _ _ hdb => wp_frame_one hw hP hdb

/-- Single-table disjointness: a transaction writing only through `t` leaves any disjoint table
`other` (`[TableRef.Disjoint other t]`) completely unchanged. -/
theorem wp_preserves_disjoint_one {eff : Effect} {Db E α K₁ V₁ K₂ V₂ : Type} [DbState Db]
    {t : TableRef Db K₁ V₁} (other : TableRef Db K₂ V₂) [hd : TableRef.Disjoint other t]
    {tx : DbM eff Db E α} (hw : tx.WritesOnly [⟨t⟩]) (m : Moment) (db : Db) :
    tx.wp (fun _ db' => other.getMap db' = other.getMap db) m db :=
  wp_preserves_disjoint other hw (fun h hh => by
    simp only [List.mem_singleton] at hh; subst hh; exact hd) m db

/-! ### Compositional `DbM.WritesOnly` lemmas -/

theorem writesOnly_mono {eff : Effect} {Db E α : Type} [DbState Db]
    {ws₁ ws₂ : List (TableHandle Db)} {t : DbM eff Db E α}
    (hsub : ∀ h ∈ ws₁, h ∈ ws₂) (hw : t.WritesOnly ws₁) : t.WritesOnly ws₂ := by
  induction t with
  | pure _ | abort _ | readPure _ _ => trivial
  | moment k ih => exact fun m => ih m (hw m)
  | freshIdK _ k ih => exact fun id => ih id (hw id)
  | read _ k ih => exact fun r => ih r (hw r)
  | write _ op k ih =>
    refine ⟨fun db => ?_, fun r => ih r (hw.2 r)⟩
    rcases hw.1 db with heq | ⟨h, hh, m, heq⟩
    · exact .inl heq
    · exact .inr ⟨h, hsub h hh, m, heq⟩
  | writePure _ op _ =>
    intro db
    rcases hw db with heq | ⟨h, hh, m, heq⟩
    · exact .inl heq
    · exact .inr ⟨h, hsub h hh, m, heq⟩
  | bothK l r k ihl ihr ihk =>
    exact ⟨ihl hw.1, ihr hw.2.1, fun ab => ihk ab (hw.2.2 ab)⟩
  | bothPure l r _ ihl ihr =>
    exact ⟨ihl hw.1, ihr hw.2⟩

theorem writesOnly_pure {eff : Effect} {Db E α : Type} [DbState Db]
    (ws : List (TableHandle Db)) (a : α) : (Pure.pure a : DbM eff Db E α).WritesOnly ws := trivial

theorem writesOnly_abort {eff : Effect} {Db E α : Type} [DbState Db]
    (ws : List (TableHandle Db)) (e : E) : (DbM.abort e : DbM eff Db E α).WritesOnly ws := trivial

theorem writesOnly_getMoment {eff : Effect} {Db E : Type} [DbState Db]
    (ws : List (TableHandle Db)) : (DbM.getMoment : DbM eff Db E Moment).WritesOnly ws :=
  fun _ => trivial

theorem writesOnly_nowMs {eff : Effect} {Db E : Type} [DbState Db]
    (ws : List (TableHandle Db)) : (DbM.nowMs : DbM eff Db E Int64).WritesOnly ws :=
  fun _ => trivial

theorem writesOnly_now {eff : Effect} {Db E : Type} [DbState Db]
    (ws : List (TableHandle Db)) : (DbM.now : DbM eff Db E Instant).WritesOnly ws :=
  fun _ => trivial

theorem writesOnly_freshId {Db E : Type} [DbState Db]
    (ws : List (TableHandle Db)) : (DbM.freshId : TxnM Db E Int64).WritesOnly ws :=
  fun _ => trivial

theorem writesOnly_bind {eff : Effect} {Db E α β : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db E α} {f : α → DbM eff Db E β}
    (ht : t.WritesOnly ws) (hf : ∀ a, (f a).WritesOnly ws) : (t >>= f).WritesOnly ws := by
  change (t.bind f).WritesOnly ws
  induction t with
  | pure a => exact hf a
  | abort _ => trivial
  | moment k ih => exact fun m => ih m (ht m) hf
  | freshIdK _ k ih => exact fun id => ih id (ht id) hf
  | read _ k ih => exact fun r => ih r (ht r) hf
  | readPure _ g => exact fun r => hf (g r)
  | write _ _ k ih => exact ⟨ht.1, fun r => ih r (ht.2 r) hf⟩
  | writePure _ _ g => exact ⟨ht, fun r => hf (g r)⟩
  | bothK l r k _ _ ihk => exact ⟨ht.1, ht.2.1, fun ab => ihk ab (ht.2.2 ab) hf⟩
  | bothPure l r g _ _ => exact ⟨ht.1, ht.2, fun ab => hf (g ab)⟩

theorem writesOnly_map {eff : Effect} {Db E α β : Type} [DbState Db]
    {ws : List (TableHandle Db)} (f : α → β) {t : DbM eff Db E α}
    (ht : t.WritesOnly ws) : (f <$> t).WritesOnly ws := by
  change (t.map f).WritesOnly ws
  induction t with
  | pure _ | abort _ | readPure _ _ => trivial
  | moment k ih => exact fun m => ih m f (ht m)
  | freshIdK _ k ih => exact fun id => ih id f (ht id)
  | read _ k ih => exact fun r => ih r f (ht r)
  | write _ _ k ih => exact ⟨ht.1, fun r => ih r f (ht.2 r)⟩
  | writePure _ _ _ => exact ht
  | bothK _ _ _ _ _ ihk => exact ⟨ht.1, ht.2.1, fun ab => ihk ab f (ht.2.2 ab)⟩
  | bothPure _ _ _ => exact ht

theorem writesOnly_both {eff : Effect} {Db E α β : Type} [DbState Db]
    {ws : List (TableHandle Db)} {l : DbM eff Db E α} {r : DbM eff Db E β}
    (hl : l.WritesOnly ws) (hr : r.WritesOnly ws) : (DbM.both l r).WritesOnly ws :=
  ⟨hl, hr⟩

theorem writesOnly_both3 {eff : Effect} {Db E α β γ : Type} [DbState Db]
    {ws : List (TableHandle Db)} {a : DbM eff Db E α} {b : DbM eff Db E β} {c : DbM eff Db E γ}
    (ha : a.WritesOnly ws) (hb : b.WritesOnly ws) (hc : c.WritesOnly ws) :
    (DbM.both3 a b c).WritesOnly ws :=
  ⟨ha, hb, hc⟩

theorem writesOnly_both4 {eff : Effect} {Db E α β γ δ : Type} [DbState Db]
    {ws : List (TableHandle Db)} {a : DbM eff Db E α} {b : DbM eff Db E β}
    {c : DbM eff Db E γ} {d : DbM eff Db E δ}
    (ha : a.WritesOnly ws) (hb : b.WritesOnly ws) (hc : c.WritesOnly ws) (hd : d.WritesOnly ws) :
    (DbM.both4 a b c d).WritesOnly ws :=
  ⟨ha, hb, hc, hd⟩

theorem writesOnly_query {Db E α : Type} [DbState Db]
    (ws : List (TableHandle Db)) (q : QueryM Db E α) : q.WritesOnly ws := by
  induction q with
  | pure _ | abort _ | readPure _ _ => trivial
  | moment k ih => exact fun m => ih m
  | freshIdK hw _ => cases hw
  | read _ k ih => exact fun r => ih r
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK _ _ _ ihl ihr ihk => exact ⟨ihl, ihr, fun ab => ihk ab⟩
  | bothPure _ _ _ ihl ihr => exact ⟨ihl, ihr⟩

theorem writesOnly_mapError {eff : Effect} {Db E E' α : Type} [DbState Db]
    {ws : List (TableHandle Db)} (f : E → E') {t : DbM eff Db E α}
    (ht : t.WritesOnly ws) : (t.mapError f).WritesOnly ws := by
  induction t with
  | pure _ | abort _ | readPure _ _ => trivial
  | moment k ih => exact fun m => ih m (ht m)
  | freshIdK _ k ih => exact fun id => ih id (ht id)
  | read _ k ih => exact fun r => ih r (ht r)
  | write _ _ k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | writePure _ _ _ => exact ht
  | bothK _ _ _ ihl ihr ihk => exact ⟨ihl ht.1, ihr ht.2.1, fun ab => ihk ab (ht.2.2 ab)⟩
  | bothPure _ _ _ ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

theorem writesOnly_liftQuery {Db E α : Type} [DbState Db]
    (ws : List (TableHandle Db)) (q : QueryM Db E α) : (DbM.liftQuery q).WritesOnly ws := by
  induction q with
  | pure _ | abort _ | readPure _ _ => trivial
  | moment k ih => exact fun m => ih m
  | freshIdK hw _ => cases hw
  | read _ k ih => exact fun r => ih r
  | write hw _ _ => cases hw
  | writePure hw _ _ => cases hw
  | bothK _ _ _ ihl ihr ihk => exact ⟨ihl, ihr, fun ab => ihk ab⟩
  | bothPure _ _ _ ihl ihr => exact ⟨ihl, ihr⟩

theorem writesOnly_liftTotal {Db E α : Type} [DbState Db]
    (ws : List (TableHandle Db)) (q : QueryM Db Empty α) :
    (DbM.liftTotal (E := E) q).WritesOnly ws :=
  writesOnly_liftQuery ws (q.mapError (nofun : Empty → E))

theorem writesOnly_ofTotal {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} {t : DbM eff Db Empty α}
    (ht : t.WritesOnly ws) : (t.ofTotal (E := E)).WritesOnly ws :=
  writesOnly_mapError (nofun : Empty → E) ht

theorem writesOnly_ite {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} (c : Prop) [Decidable c] {t₁ t₂ : DbM eff Db E α}
    (h₁ : c → t₁.WritesOnly ws) (h₂ : ¬c → t₂.WritesOnly ws) :
    (if c then t₁ else t₂).WritesOnly ws := by
  by_cases hc : c <;> simp [hc, h₁, h₂]

theorem writesOnly_forM {eff : Effect} {Db E α : Type} [DbState Db]
    {ws : List (TableHandle Db)} (xs : List α) (f : α → DbM eff Db E PUnit)
    (hf : ∀ x ∈ xs, (f x).WritesOnly ws) : (xs.forM f).WritesOnly ws := by
  induction xs with
  | nil => exact writesOnly_pure ws PUnit.unit
  | cons x rest ih =>
    exact writesOnly_bind (hf x List.mem_cons_self) fun _ =>
      ih fun y hy => hf y (List.mem_cons_of_mem _ hy)

end DbM

namespace TableRef

variable {Db K V : Type} [DbState Db]

theorem writesOnly_read {eff : Effect} {E β : Type} (ws : List (TableHandle Db))
    (op : ReadOp Db β) : (DbM.read (eff := eff) (E := E) op DbM.pure).WritesOnly ws :=
  fun _ => trivial

theorem writesOnly_readPure {eff : Effect} {E α β : Type} (ws : List (TableHandle Db))
    (op : ReadOp Db β) (f : β → α) : (DbM.readPure (eff := eff) (E := E) op f).WritesOnly ws :=
  trivial

theorem writesOnly_insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.insert (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [insertOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_insert_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.insert_ (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [insertOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_insertFresh {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (mkRow : Int64 → V) {ws : List (TableHandle Db)}
    (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.insertFresh (E := E) mkRow).WritesOnly ws :=
  fun id db => by
    simp only [insertOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_upsert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.upsert (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [upsertOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_upsert_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.upsert_ (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [upsertOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.replace (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [replaceOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_replace_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.replace_ (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [replaceOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_replaceReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.replaceReturning (E := E) v).WritesOnly ws :=
  fun db => by
    simp only [replaceReturningOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_patch {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.patch (E := E) k sets).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_patchReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.patchReturning (E := E) k sets).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_updateWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.updateWhere (E := E) w sets).WritesOnly ws :=
  fun db => by
    simp only [updateWhereOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_updateWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.updateWhereCount (E := E) w sets).WritesOnly ws :=
  fun db => by
    simp only [updateWhereCountOp]
    split
    · exact .inl rfl
    · exact .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_delete {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.delete (E := E) k).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_delete_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.delete_ (E := E) k).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_deleteReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.deleteReturning (E := E) k).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_deleteWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.deleteWhere (E := E) w).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.deleteWhereCount (E := E) w).WritesOnly ws :=
  fun _ => .inr ⟨⟨t⟩, hm, _, rfl⟩

theorem writesOnly_modify {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (f : V → V) {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.modify (E := E) k f).WritesOnly ws := by
  unfold modify
  refine DbM.writesOnly_bind (writesOnly_readPure ws _ _) fun r => ?_
  cases r with
  | none => exact DbM.writesOnly_pure ws false
  | some v =>
    dsimp only
    split
    · exact writesOnly_replace t (f v) hm
    · exact DbM.writesOnly_pure ws false

theorem writesOnly_modifyReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (f : V → V) {ws : List (TableHandle Db)} (hm : ⟨t⟩ ∈ ws := by first | exact List.mem_cons_self | simp) :
    (t.modifyReturning (E := E) k f).WritesOnly ws := by
  unfold modifyReturning
  refine DbM.writesOnly_bind (writesOnly_readPure ws _ _) fun r => ?_
  cases r with
  | none => exact DbM.writesOnly_pure ws none
  | some v =>
    dsimp only
    split
    · exact writesOnly_replaceReturning t (f v) hm
    · exact DbM.writesOnly_pure ws none

end TableRef

/-! ## Extensible `db_wp` and `db_frame` tactics -/

attribute [db_wp_simps]
  DbM.commits DbM.bind_eq DbM.pure_eq
  DbM.wpGen_pure DbM.wpGen_abort DbM.wpGen_moment DbM.wpGen_freshIdK
  DbM.wpGen_read DbM.wpGen_readPure DbM.wpGen_write DbM.wpGen_writePure
  DbM.wpGen_bothK DbM.wpGen_bothPure DbM.wpGen_bind DbM.wpGen_ite DbM.wpGen_mapError
  DbM.wpGen_liftQuery DbM.wpGen_getMoment DbM.wpGen_nowMs DbM.wpGen_now
  DbM.wpGen_freshId DbM.wpGen_both DbM.wpGen_liftTotal DbM.wpGen_ofTotal
  TableRef.wpGen_modify TableRef.wpGen_modifyReturning TableRef.wpGen_insertFresh
  TableRef.get_set TableRef.set_get TableRef.set_set
  TableRef.get_set_other TableRef.get_set_other_symm
  TableMap.isSome_deleteReturning_fst

attribute [db_frame_simps]
  TableRef.get_set TableRef.set_get TableRef.set_set
  TableRef.get_set_other TableRef.get_set_other_symm
  TableMap.get_empty TableMap.contains_empty TableMap.countWhere_empty
  TableMap.existsWhere_empty TableMap.size_empty
  TableMap.get_delete TableMap.contains_delete
  TableMap.get_deleteReturning_fst TableMap.get_deleteReturning_snd TableMap.contains_deleteReturning_snd
  TableMap.get_upsert TableMap.contains_upsert
  TableMap.get_insert_snd TableMap.contains_insert_snd
  TableMap.get_updateReturning_snd TableMap.contains_updateReturning_snd
  TableMap.get_update_snd TableMap.contains_update_snd
  TableMap.get_deleteWhere_snd TableMap.get_updateWhere_snd TableMap.contains_updateWhere_snd

open Lean Meta in
/-- A projection of a `TableRef` that is a structure once unfolded as an implicit argument would
be (`abbrev`, `@[reducible]`, `@[implicit_reducible]`), applied: the field's value at those
arguments. `lanes_data schema` writes such `TableRef`s; one behind a plain `def`, or a variable,
is left as it is. -/
meta def TableRef.lensStep (e : Expr) : Simp.SimpM Simp.DStep := do
  let .const fn _ := e.getAppFn | return .continue
  let some info := (← getEnv).getProjectionFnInfo? fn | return .continue
  let args := e.getAppArgs
  unless args.size > info.numParams do return .continue
  let t ← withTransparency .implicit (whnf args[info.numParams]!)
  let .const ctor _ := t.getAppFn | return .continue
  let some (.ctorInfo _) := (← getEnv).find? ctor | return .continue
  let fields := t.getAppArgs
  unless fields.size > info.numParams + info.i do return .continue
  return .visit (mkAppN fields[info.numParams + info.i]!
    (args.extract (info.numParams + 1) args.size)).headBeta

/-- `db_wp` reads a table through its lens: `(S.fRef).getMap db` is `db.f`, with no lemma named. -/
dsimproc_decl tableRefGetMap (TableRef.getMap _ _) := TableRef.lensStep

/-- `db_wp` writes a table through its lens: `(S.fRef).setMap db m` is `{ db with f := m }`. -/
dsimproc_decl tableRefSetMap (TableRef.setMap _ _ _) := TableRef.lensStep

open Lean Meta in
/-- The key of a row under a table's codec, as the codec's own `keyOf_eq` (which `lanes_data`
writes for every table) states it: `(S.fRef).codec.keyOf r` is the row's key columns. Only a
`keyOf_eq` of the shape `c.keyOf r = _` that holds by unfolding is used. A codec with none is
unfolded as far as an implicit argument is, for a lemma about it, such as
`Auth.Rows.Sessions.keyOf_tableCodec`, to match. -/
meta def TableCodec.keyOfStep (e : Expr) : Simp.SimpM Simp.DStep := do
  let args := e.getAppArgs
  unless args.size == 4 do return .continue
  let c ← withTransparency .implicit (whnf args[2]!)
  let unfolded : Simp.DStep :=
    if c == args[2]! then .continue else .visit (mkAppN e.getAppFn (args.set! 2 c))
  let .const name lvls := c.getAppFn | return unfolded
  unless c.getAppArgs.isEmpty do return unfolded
  let thm := name ++ `keyOf_eq
  unless (← getEnv).contains thm do return unfolded
  let some rhs ← (try
      let ty ← whnfR (← inferType (mkApp (mkConst thm lvls) args[3]!))
      let some (_, lhs, rhs) := ty.eq? | pure none
      -- Only a lemma of the shape `c.keyOf r = _` that holds by unfolding is a definitional rewrite.
      if (← withTransparency .default <|
          isDefEq lhs (mkAppN e.getAppFn (args.set! 2 c)) <&&> isDefEq lhs rhs) then
        pure (some rhs)
      else pure none
    catch _ => pure none) | return unfolded
  return .visit rhs

/-- `db_wp` reads the key of a row of a `lanes_data` table as its key columns
(`TableCodec.keyOfStep`), with no lemma named. -/
dsimproc_decl tableCodecKeyOf (TableCodec.keyOf _ _) := TableCodec.keyOfStep

/-- Unfold a transaction to its weakest precondition (`@[db_wp_simps]`), reading and writing each
table of a `lanes_data schema`, and of any other reducible `TableRef`, as its lens says: a field of
the database (`tableRefGetMap`, `tableRefSetMap`). -/
syntax (name := dbWp) "db_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| db_wp [$defs,*]) => `(tactic|
      (simp only [$defs,*, db_wp_simps, tableRefGetMap, tableRefSetMap, tableCodecKeyOf,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift,
        implies_true, true_implies, and_true, true_and, ite_self];
       try simp (discharger := decide) only [TableRef.clashes_eq_false_of_no_unique,
         TableRef.updateWhereClashes_eq_false_of_no_unique, TableRef.patchMap_of_no_unique,
         Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.not_false, Bool.and_true]))
  | `(tactic| db_wp) => `(tactic| db_wp [DbM.bind_eq])

/-- Simplify `TableRef` and `TableMap` lookup/frame expressions (`@[db_frame_simps]`) together with
decidable key comparisons (`beq_iff_eq`, `bne_iff_ne`). -/
syntax (name := dbFrame) "db_frame" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| db_frame [$defs,*]) => `(tactic|
      simp only [$defs,*, db_frame_simps, tableRefGetMap, tableRefSetMap, tableCodecKeyOf,
        beq_self_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none,
        Option.bind_some, Option.bind_none])
  | `(tactic| db_frame) => `(tactic|
      simp only [db_frame_simps, tableRefGetMap, tableRefSetMap, tableCodecKeyOf,
        beq_self_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none,
        Option.bind_some, Option.bind_none])

/-! ## Running as SQL agrees with running in Lean (`DbM.runViaSql_eq_run`) -/

theorem Sql.Op.exec_error_of_not_valid {o : Sql.Op} (raw : Sql.State) (h : o.valid = false) :
    ∃ e, o.exec raw = .error e := by
  cases o <;> simp_all [Sql.Op.exec, Sql.Op.apply, Except.map]

namespace DbM

/-- Whether the store refuses `t` run from `db`: a step it reaches sends SQL the schema does not
admit (`Sql.Op.valid`), which every backend checks before sending, or a read the database refuses
on the state it reads (`ReadSpec.fails`). -/
def refused {eff : Effect} {S E α : Type} [DbState S] :
    DbM eff S E α → Moment → (Nat → Int64) → Nat → S → Bool
  | .pure _, _, _, _, _ => false
  | .abort _, _, _, _, _ => false
  | .moment k, m, ids, i, db => (k m).refused m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).refused m ids (i + 1) db
  | .read op k, m, ids, i, db =>
    !op.sql.valid || op.fails db || (k (op.eval db)).refused m ids i db
  | .readPure op _, _, _, _, db =>
    !op.sql.valid || op.fails db
  | .write _ op k, m, ids, i, db =>
    !op.sql.valid || (k (op.eval db).1).refused m ids i (op.eval db).2
  | .writePure _ op _, _, _, _, _ =>
    !op.sql.valid
  | .bothK l r k, m, ids, i, db =>
    l.refused m ids i db ||
      match l.run m ids i db with
      | .error _ => false
      | .ok (a, db₁, i₁) =>
        r.refused m ids i₁ db₁ ||
          match r.run m ids i₁ db₁ with
          | .error _ => false
          | .ok (b, db₂, i₂) => (k (a, b)).refused m ids i₂ db₂
  | .bothPure l r _, m, ids, i, db =>
    l.refused m ids i db ||
      match l.run m ids i db with
      | .error _ => false
      | .ok (_, db₁, i₁) => r.refused m ids i₁ db₁

/-- Running any `DbM` as SQL on a raw database storing `s` is refused exactly when `refused`
says so, and otherwise gives the answer, id index, typed abort and stored state of `DbM.run`. -/
theorem runViaSql_eq_run {eff : Effect} {S E α : Type} [DbState S] (t : DbM eff S E α)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (s : S) (raw : Sql.State) (hr : DbState.Stores raw s) :
    if t.refused m ids i s then ∃ msg, t.runViaSql m ids i raw = .error (.sql msg)
    else match t.run m ids i s with
      | .error e => t.runViaSql m ids i raw = .error (.aborted e)
      | .ok (a, s', i') =>
        ∃ raw', t.runViaSql m ids i raw = .ok (a, raw', i') ∧ DbState.Stores raw' s' := by
  induction t generalizing i s raw with
  | pure a => exact ⟨raw, rfl, hr⟩
  | abort e => rfl
  | moment k ih => exact ih m i s raw hr
  | freshIdK hw k ih => exact ih (ids i) (i + 1) s raw hr
  | read op k ih =>
    cases hv : op.sql.valid with
    | false =>
      obtain ⟨e, he⟩ := Sql.Op.exec_error_of_not_valid raw hv
      simp [refused, hv, runViaSql, he]
    | true =>
      obtain ⟨hfails, hok⟩ := op.sound raw s hr hv
      cases hf : op.fails s with
      | true =>
        obtain ⟨e, he⟩ := hfails hf
        simp [refused, hv, hf, runViaSql, he]
      | false =>
        obtain ⟨res, hsql, hdec⟩ := hok hf
        simp only [refused, hv, hf, run, runViaSql, hsql, hdec, Bool.not_true, Bool.false_or]
        exact ih (op.eval s) i s raw hr
  | readPure op f =>
    cases hv : op.sql.valid with
    | false =>
      obtain ⟨e, he⟩ := Sql.Op.exec_error_of_not_valid raw hv
      simp [refused, hv, runViaSql, he]
    | true =>
      obtain ⟨hfails, hok⟩ := op.sound raw s hr hv
      cases hf : op.fails s with
      | true =>
        obtain ⟨e, he⟩ := hfails hf
        simp [refused, hv, hf, runViaSql, he]
      | false =>
        obtain ⟨res, hsql, hdec⟩ := hok hf
        simp only [refused, hv, hf, run, runViaSql, hsql, hdec, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨raw, rfl, hr⟩
  | write hw op k ih =>
    cases hv : op.sql.valid with
    | false =>
      obtain ⟨e, he⟩ := Sql.Op.exec_error_of_not_valid raw hv
      simp [refused, hv, runViaSql, he]
    | true =>
      obtain ⟨res, raw', hsql, hdec, hr'⟩ := op.sound raw s hr hv
      simp only [refused, hv, run, runViaSql, hsql, hdec, Bool.not_true, Bool.false_or]
      exact ih (op.eval s).1 i (op.eval s).2 raw' hr'
  | writePure hw op f =>
    cases hv : op.sql.valid with
    | false =>
      obtain ⟨e, he⟩ := Sql.Op.exec_error_of_not_valid raw hv
      simp [refused, hv, runViaSql, he]
    | true =>
      obtain ⟨res, raw', hsql, hdec, hr'⟩ := op.sound raw s hr hv
      simp only [refused, hv, run, runViaSql, hsql, hdec, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨raw', rfl, hr'⟩
  | bothK l r k ihl ihr ihk =>
    have hl := ihl i s raw hr
    simp only [refused, run, runViaSql]
    cases hlr : l.refused m ids i s with
    | true =>
      rw [hlr] at hl
      obtain ⟨msg, hmsg⟩ := hl
      simp [hmsg]
    | false =>
      rw [hlr] at hl
      cases hl_run : l.run m ids i s with
      | error e =>
        rw [hl_run] at hl
        simp at hl
        simp [hl]
      | ok res1 =>
        rcases res1 with ⟨a, s₁, i₁⟩
        rw [hl_run] at hl
        obtain ⟨raw₁, hl_sql, hr₁⟩ := by simpa using hl
        have hrr := ihr i₁ s₁ raw₁ hr₁
        simp only [hl_sql, Bool.false_or]
        cases hrf : r.refused m ids i₁ s₁ with
        | true =>
          rw [hrf] at hrr
          obtain ⟨msg, hmsg⟩ := hrr
          simp [hmsg]
        | false =>
          rw [hrf] at hrr
          cases hr_run : r.run m ids i₁ s₁ with
          | error e =>
            rw [hr_run] at hrr
            simp at hrr
            simp [hrr]
          | ok res2 =>
            rcases res2 with ⟨b, s₂, i₂⟩
            rw [hr_run] at hrr
            obtain ⟨raw₂, hr_sql, hr₂⟩ := by simpa using hrr
            simp only [hr_sql, Bool.false_or]
            exact ihk (a, b) i₂ s₂ raw₂ hr₂
  | bothPure l r f ihl ihr =>
    have hl := ihl i s raw hr
    simp only [refused, run, runViaSql]
    by_cases hlr : l.refused m ids i s = true
    · rw [hlr] at hl
      obtain ⟨msg, hmsg⟩ := hl
      simp [hlr, hmsg]
    · have hlrf : l.refused m ids i s = false := Bool.eq_false_iff.mpr hlr
      rw [hlrf] at hl
      simp only [hlrf, Bool.false_or]
      cases hl_run : l.run m ids i s with
      | error e =>
        rw [hl_run] at hl
        simp at hl
        simp [hl]
      | ok res1 =>
        rcases res1 with ⟨a, s₁, i₁⟩
        rw [hl_run] at hl
        obtain ⟨raw₁, hl_sql, hr₁⟩ := by simpa using hl
        have hrr := ihr i₁ s₁ raw₁ hr₁
        simp only [hl_sql]
        by_cases hrf : r.refused m ids i₁ s₁ = true
        · rw [hrf] at hrr
          obtain ⟨msg, hmsg⟩ := hrr
          simp [hrf, hmsg]
        · have hrff : r.refused m ids i₁ s₁ = false := Bool.eq_false_iff.mpr hrf
          rw [hrff] at hrr
          simp only [hrff, Bool.false_eq_true, ↓reduceIte]
          cases hr_run : r.run m ids i₁ s₁ with
          | error e =>
            rw [hr_run] at hrr
            simp at hrr
            simp [hrr]
          | ok res2 =>
            rcases res2 with ⟨b, s₂, i₂⟩
            rw [hr_run] at hrr
            obtain ⟨raw₂, hr_sql, hr₂⟩ := by simpa using hrr
            simp only [hr_sql]
            exact ⟨raw₂, rfl, hr₂⟩

/-- What SQL commits, `DbM.run` commits, to a state the raw database stores. -/
theorem run_of_runViaSql_ok {eff : Effect} {S E α : Type} [DbState S] {t : DbM eff S E α}
    {m : Moment} {ids : Nat → Int64} {i i' : Nat} {s : S} {raw raw' : Sql.State} {a : α}
    (hr : DbState.Stores raw s) (h : t.runViaSql m ids i raw = .ok (a, raw', i')) :
    ∃ s', t.run m ids i s = .ok (a, s', i') ∧ DbState.Stores raw' s' := by
  have hsim := runViaSql_eq_run t m ids i s raw hr
  cases hf : t.refused m ids i s with
  | true => rw [hf] at hsim; obtain ⟨msg, hmsg⟩ := hsim; rw [h] at hmsg; cases hmsg
  | false =>
    rw [hf] at hsim
    cases hrun : t.run m ids i s with
    | error e => rw [hrun] at hsim; simp at hsim; rw [h] at hsim; cases hsim
    | ok res =>
      rcases res with ⟨a₀, s', i₀⟩
      rw [hrun] at hsim
      obtain ⟨raw₀, hsql, hr'⟩ := by simpa using hsim
      rw [h] at hsql
      cases hsql
      exact ⟨s', rfl, hr'⟩

/-- A typed abort of the SQL run is the typed abort of `DbM.run`. -/
theorem run_of_runViaSql_aborted {eff : Effect} {S E α : Type} [DbState S] {t : DbM eff S E α}
    {m : Moment} {ids : Nat → Int64} {i : Nat} {s : S} {raw : Sql.State} {e : E}
    (hr : DbState.Stores raw s) (h : t.runViaSql m ids i raw = .error (.aborted e)) :
    t.run m ids i s = .error e := by
  have hsim := runViaSql_eq_run t m ids i s raw hr
  cases hf : t.refused m ids i s with
  | true => rw [hf] at hsim; obtain ⟨msg, hmsg⟩ := hsim; rw [h] at hmsg; cases hmsg
  | false =>
    rw [hf] at hsim
    cases hrun : t.run m ids i s with
    | error e₀ => rw [hrun] at hsim; simp at hsim; rw [h] at hsim; cases hsim; rfl
    | ok res =>
      rcases res with ⟨a₀, s', i₀⟩
      rw [hrun] at hsim
      obtain ⟨raw₀, hsql, _⟩ := by simpa using hsim
      rw [h] at hsql
      cases hsql

/-- A read-only query run as SQL is refused or answers as `runQuery` does. -/
theorem runQueryViaSql_eq_runQuery {S E α : Type} [DbState S]
    (q : QueryM S E α) (m : Moment) (s : S) (raw : Sql.State) (hr : DbState.Stores raw s) :
    if q.refused m (fun _ => 0) 0 s then ∃ msg, q.runQueryViaSql m raw = .error (.sql msg)
    else q.runQueryViaSql m raw =
      match q.runQuery m s with
      | .ok a => .ok a
      | .error e => .error (.aborted e) := by
  have h := runViaSql_eq_run q m (fun _ => 0) 0 s raw hr
  simp only [runQuery, runQueryViaSql]
  cases hf : q.refused m (fun _ => 0) 0 s with
  | true => rw [hf] at h; obtain ⟨msg, hmsg⟩ := h; simp [hmsg, Except.map]
  | false =>
    rw [hf] at h
    cases hrun : q.run m (fun _ => 0) 0 s with
    | error e => rw [hrun] at h; simp at h; simp [h, Except.map]
    | ok res =>
      rcases res with ⟨a, s', i'⟩
      rw [hrun] at h
      obtain ⟨raw', hsql, _⟩ := by simpa using h
      simp [hsql, Except.map]

end DbM

/-- **SQL-level `TableRef.insertFresh` collision-freedom**: on any raw SQL database `raw` storing
`db` whose keys in `t` all lie in `issued` (`t.KeysIn keyId issued db`), when `t` has no `UNIQUE`
secondary index, `ids i` is outside `issued`, and the encoded row is schema-valid, running
`t.insertFresh mkRow` via `DbM.runViaSql` commits `ids i` and leaves a raw database `raw'` storing
the updated typed state with `mkRow (ids i)` inserted and `KeysIn` advanced to include `ids i`. -/
theorem TableRef.insertFresh_never_collides_sql {Db K V E : Type} [DbState Db] [BEq K] [LawfulBEq K]
    (t : TableRef Db K V) (keyId : K → Int64) (mkRow : Int64 → V) (issued : Int64 → Prop)
    (hno : t.table.indexes.filter (·.unique) = [])
    (hkey : ∀ id, keyId (t.codec.keyOf (mkRow id)) = id)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {raw : Sql.State} {db : Db}
    (hstores : DbState.Stores raw db)
    (hkeys : t.KeysIn keyId issued db) (hfresh : ¬ issued (ids i))
    (hvalid : (t.insertOp (mkRow (ids i))).sql.valid = true) :
    let id := ids i
    let db' := t.setMap db ((t.getMap db).upsert (t.codec.keyOf (mkRow id)) (mkRow id))
    ∃ raw', (t.insertFresh (E := E) mkRow).runViaSql m ids i raw = .ok (some id, raw', i + 1) ∧
      DbState.Stores raw' db' ∧
      (t.getMap db').get (t.codec.keyOf (mkRow id)) = some (mkRow id) ∧
      t.KeysIn keyId (fun x => issued x ∨ x = id) db' := by
  have ⟨hrun, hget, hkeys'⟩ :=
    t.insertFresh_never_collides (E := E) keyId mkRow issued hno hkey m ids i hkeys hfresh
  have href : (t.insertFresh (E := E) mkRow).refused m ids i db = false := by
    simp [TableRef.insertFresh, DbM.refused, hvalid]
  have hsim := DbM.runViaSql_eq_run (t.insertFresh (E := E) mkRow) m ids i db raw hstores
  rw [href, hrun] at hsim
  simp only [Bool.false_eq_true, ↓reduceIte] at hsim
  obtain ⟨raw', hsql, hstores'⟩ := hsim
  exact ⟨raw', hsql, hstores', hget, hkeys'⟩

/-! ### `TableRef.keysFromChanges` soundness -/

private theorem range_mapM_eq_some_take (row : Sql.Row) :
    ∀ (k : Nat), k ≤ row.length →
      (List.range k).mapM (fun idx => some (row.getD idx .null)) = some (row.take k)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.range_succ, List.mapM_append, range_mapM_eq_some_take row k (by omega)]
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_some, Pure.pure,
      List.take_add_one, List.getElem?_eq_getElem (by omega : k < row.length), Option.toList_some,
      List.getD_eq_getElem?_getD, Option.getD_some]

private theorem ofRow_cell_lt (t : Sql.Table) (row : Sql.Row) {idx : Nat}
    (hidx : idx < t.key) (hlen : idx < row.length) :
    (Change.ofRow t row).cell idx = some (row.getD idx .null) := by
  have hnamed : t.named idx = true := by simp [Sql.Table.named, hidx]
  simp [Change.ofRow, Change.cell, List.getD_eq_getElem?_getD, hlen, hnamed]

private theorem ofKey_cell_lt (t : Sql.Table) (key : Sql.Row) {idx : Nat}
    (hlen : idx < key.length) :
    (Change.ofKey t key).cell idx = some (key.getD idx .null) := by
  simp [Change.ofKey, Change.cell, List.getD_eq_getElem?_getD, hlen]

private theorem range_mapM_congr {α : Type} {f g : Nat → Option α} :
    ∀ (n : Nat), (∀ i < n, f i = g i) → (List.range n).mapM f = (List.range n).mapM g
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append, List.mapM_append,
      range_mapM_congr n (fun i hi => h i (by omega))]
    simp [h n (by omega)]

@[simp] theorem TableRef.keysFromChanges_nil {Db K V : Type} [DbState Db]
    (t : TableRef Db K V) :
    t.keysFromChanges [] = some [] := rfl

theorem TableRef.keysFromChanges_other {Db K V : Type} [DbState Db]
    (t : TableRef Db K V) (c : Change) (cs : List Change) (hne : c.table ≠ t.table.name) :
    t.keysFromChanges (c :: cs) = t.keysFromChanges cs := by
  have hbeq : (c.table == t.table.name) = false := beq_eq_false_iff_ne.mpr hne
  simp [TableRef.keysFromChanges, hbeq]

theorem TableRef.keysFromChanges_ofRow {Db K V : Type} [DbState Db]
    (t : TableRef Db K V) (v : V) (hlen : t.table.key ≤ (t.codec.toRow v).length) :
    t.keysFromChanges [Change.ofRow t.table (t.codec.toRow v)] = some [t.codec.keyOf v] := by
  have hmap : (List.range t.table.key).mapM (fun idx => (Change.ofRow t.table (t.codec.toRow v)).cell idx) =
      some ((t.codec.toRow v).take t.table.key) := by
    rw [range_mapM_congr t.table.key (fun idx hidx => ofRow_cell_lt t.table (t.codec.toRow v) hidx (by omega))]
    exact range_mapM_eq_some_take (t.codec.toRow v) t.table.key hlen
  have hkey : (t.codec.toRow v).take t.table.key = t.codec.encodeKey (t.codec.keyOf v) :=
    (t.codec.encodeKey_keyOf v).symm
  simp only [TableRef.keysFromChanges, Change.ofRow, List.filter_cons, beq_self_eq_true, ↓reduceIte,
    List.filter_nil, List.mapM_cons, List.mapM_nil]
  change (do let keyRow ← (List.range t.table.key).mapM fun idx => (Change.ofRow t.table (t.codec.toRow v)).cell idx
             t.codec.decodeKey keyRow) >>= (fun a => some [a]) = some [t.codec.keyOf v]
  rw [hmap]
  simp [hkey, t.codec.decodeKey_encodeKey]

theorem TableRef.keysFromChanges_ofKey {Db K V : Type} [DbState Db]
    (t : TableRef Db K V) (k : K) (hlen : (t.codec.encodeKey k).length = t.table.key) :
    t.keysFromChanges [Change.ofKey t.table (t.codec.encodeKey k)] = some [k] := by
  have hmap : (List.range t.table.key).mapM (fun idx => (Change.ofKey t.table (t.codec.encodeKey k)).cell idx) =
      some ((t.codec.encodeKey k).take t.table.key) := by
    rw [range_mapM_congr t.table.key (fun idx hidx => ofKey_cell_lt t.table (t.codec.encodeKey k) (by omega))]
    exact range_mapM_eq_some_take (t.codec.encodeKey k) t.table.key (by omega)
  have htake : (t.codec.encodeKey k).take t.table.key = t.codec.encodeKey k :=
    List.take_of_length_le (by omega)
  simp only [TableRef.keysFromChanges, Change.ofKey, List.filter_cons, beq_self_eq_true, ↓reduceIte,
    List.filter_nil, List.mapM_cons, List.mapM_nil]
  change (do let keyRow ← (List.range t.table.key).mapM fun idx => (Change.ofKey t.table (t.codec.encodeKey k)).cell idx
             t.codec.decodeKey keyRow) >>= (fun a => some [a]) = some [k]
  rw [hmap, htake]
  simp [t.codec.decodeKey_encodeKey]

theorem TableRef.keysFromChanges_coarsened {Db K V : Type} [DbState Db]
    (t : TableRef Db K V) (c : Change) (cs : List Change)
    (htbl : c.table = t.table.name) (hcells : c.cells = []) (hkey : 0 < t.table.key) :
    t.keysFromChanges (c :: cs) = none := by
  have hrange : ∃ rest, List.range t.table.key = 0 :: rest := by
    cases hk : t.table.key with
    | zero => omega
    | succ n =>
      exact ⟨_, List.range_succ_eq_map⟩
  obtain ⟨rest, hrest⟩ := hrange
  have hcell0 : c.cell 0 = none := by simp [Change.cell, hcells]
  simp [TableRef.keysFromChanges, htbl, hrest, hcell0]

end Lanes.Db
