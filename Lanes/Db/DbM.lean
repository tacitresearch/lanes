/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Data.Moment
public import Lanes.Db.Contract
public import Lanes.Db.TableMap

/-!
Production single effect-indexed database monad `DbM (.read | .write) Db α` (`QueryM`, `TxnM`)
with `Moment`/`now`, lazy retry-memoized `freshId`, applicative `both` pipelining, indexed write
interface (`CmdHandler`, `TypedStore`, `TypedRunner`), partial and total weakest preconditions
(`DbM.wp`, `DbM.wpTotal`, `DbM.commits`), `QueryM.preserves_all`, `CmdPreserves`, and the
`db_wp` tactic.
-/

@[expose] public section

namespace Lanes.Db

/-! ## SQL plan metadata (for SQL lowering, pipelining, and live footprints) -/

/-- Declarative SQL descriptor carried by primitive `DbM` steps; ignored by `wp`. -/
inductive SqlPlan where
  | selectByKey (table : String)
  | selectMany (table : String)
  | selectWhere (table : String) (tag : String) (limit : Option Nat) (skipLocked : Bool := false)
  | selectKeyset (table : String) (tag : String) (limit : Nat)
  | countWhere (table : String) (tag : String)
  | existsWhere (table : String) (tag : String)
  | aggregate (table : String) (fn : String) (tag : String)
  | insert (table : String)
  | upsert (table : String)
  | updateByKey (table : String) (returning : Bool)
  | updateWhere (table : String) (tag : String) (returning : Bool)
  | deleteByKey (table : String) (returning : Bool)
  | deleteWhere (table : String) (tag : String) (returning : Bool)
  deriving DecidableEq, Repr

/-! ## Single effect-indexed database monad `DbM (.read | .write) Db α` -/

inductive Effect where
  | read
  | write
  deriving DecidableEq, Repr

/-- Single effect-indexed monad for both read-only `QueryM` (`Effect.read`) and
`SERIALIZABLE` `TxnM` (`Effect.write`). `freshIdK` and `write` carry `eff = .write` so they are
statically excluded from `QueryM`, while `eff` and `Db` stay parameters for effortless structural
induction. -/
inductive DbM (eff : Effect) (Db : Type) : Type → Type 1 where
  | pure {α} : α → DbM eff Db α
  | abort {α} : String → DbM eff Db α
  | moment {α} : (Moment → DbM eff Db α) → DbM eff Db α
  | freshIdK {α} (hw : eff = .write) : (Int64 → DbM eff Db α) → DbM eff Db α
  | read {α β} (plan : SqlPlan) (eval : Db → β) (k : β → DbM eff Db α) : DbM eff Db α
  | write {α β} (hw : eff = .write) (plan : SqlPlan) (eval : Db → β × Db)
      (k : β → DbM eff Db α) : DbM eff Db α
  | bothK {α β γ} (left : DbM eff Db β) (right : DbM eff Db γ)
      (k : β × γ → DbM eff Db α) : DbM eff Db α

abbrev QueryM (Db α : Type) := DbM .read Db α
abbrev TxnM (Db α : Type) := DbM .write Db α

namespace DbM

def bind {eff : Effect} {Db α β : Type} : DbM eff Db α → (α → DbM eff Db β) → DbM eff Db β
  | .pure a, f => f a
  | .abort why, _ => .abort why
  | .moment k, f => .moment fun m => bind (k m) f
  | .freshIdK hw k, f => .freshIdK hw fun id => bind (k id) f
  | .read plan eval k, f => .read plan eval fun r => bind (k r) f
  | .write hw plan eval k, f => .write hw plan eval fun r => bind (k r) f
  | .bothK l r k, f => .bothK l r fun ab => bind (k ab) f

instance {eff : Effect} {Db : Type} : Monad (DbM eff Db) where
  pure := DbM.pure
  bind := DbM.bind

theorem bind_pure {eff : Effect} {Db α : Type} (t : DbM eff Db α) : t.bind DbM.pure = t := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id
  | read plan eval k ih => simp only [bind]; congr; funext r; exact ih r
  | write hw plan eval k ih => simp only [bind]; congr; funext r; exact ih r
  | bothK l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab

theorem bind_assoc {eff : Effect} {Db α β γ : Type} (t : DbM eff Db α)
    (f : α → DbM eff Db β) (g : β → DbM eff Db γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m f
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id f
  | read plan eval k ih => simp only [bind]; congr; funext r; exact ih r f
  | write hw plan eval k ih => simp only [bind]; congr; funext r; exact ih r f
  | bothK l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab f

instance {eff : Effect} {Db : Type} : LawfulMonad (DbM eff Db) := LawfulMonad.mk'
  (id_map := fun t => bind_pure t)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

theorem bind_eq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β) :
    (t >>= f) = t.bind f := rfl

theorem pure_eq {eff : Effect} {Db α : Type} (a : α) :
    (Pure.pure a : DbM eff Db α) = DbM.pure a := rfl

/-- Embed a read-only `QueryM` into a read-write `TxnM`. -/
def liftQuery {Db α : Type} : QueryM Db α → TxnM Db α
  | .pure a => .pure a
  | .abort why => .abort why
  | .moment k => .moment fun m => liftQuery (k m)
  | .freshIdK hw _ => nomatch hw
  | .read plan eval k => .read plan eval fun r => liftQuery (k r)
  | .write hw _ _ _ => nomatch hw
  | .bothK l r k => .bothK (liftQuery l) (liftQuery r) fun ab => liftQuery (k ab)

/-- Read the current `Moment` (wall time and trace seed) in either `QueryM` or `TxnM`. -/
def getMoment {eff : Effect} {Db : Type} : DbM eff Db Moment :=
  .moment .pure

/-- Wall time in Unix seconds as `Int64`, available in both `QueryM` and `TxnM`. -/
def now {eff : Effect} {Db : Type} : DbM eff Db Int64 :=
  .moment fun m => .pure (Int64.ofNat (m.now_ms / 1000))

/-- Wall time in Unix milliseconds, available in both `QueryM` and `TxnM`. -/
def nowMs {eff : Effect} {Db : Type} : DbM eff Db Nat :=
  .moment fun m => .pure m.now_ms

/-- Allocate a fresh `Int64` identifier inside a write transaction (lazy and retry-memoized at
runtime; universally quantified in `wp` and `wpTotal`). -/
def freshId {Db : Type} : TxnM Db Int64 :=
  .freshIdK rfl .pure

/-- Applicative pipelining: runs `left` and `right` sequentially in Lean semantics, and compiles to
1-RTT heterogeneous extended-query pipelining on PostgreSQL. -/
def both {eff : Effect} {Db α β : Type} (left : DbM eff Db α) (right : DbM eff Db β) :
    DbM eff Db (α × β) :=
  .bothK left right .pure

/-! ### Deterministic semantics (`run`) & lazy retry-memoized `freshId` (`IdMemo`, `runMemo`) -/

/-- Run a `DbM` deterministically given a `Moment`, an `Int64` id stream `ids`, and an initial `db`.
Returns `(result, nextDb, nextIdIndex)` on commit. -/
def run {eff : Effect} {Db α : Type} :
    DbM eff Db α → Moment → (Nat → Int64) → Nat → Db → Except String (α × Db × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort why, _, _, _, _ => .error why
  | .moment k, m, ids, i, db => (k m).run m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).run m ids (i + 1) db
  | .read _ eval k, m, ids, i, db => (k (eval db)).run m ids i db
  | .write _ _ eval k, m, ids, i, db =>
    let (r, db') := eval db
    (k r).run m ids i db'
  | .bothK l r k, m, ids, i, db =>
    match l.run m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.run m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).run m ids i₂ db₂

/-- Run a read-only `QueryM` (needs no id stream and returns only the answer). -/
def runQuery {Db α : Type} (q : QueryM Db α) (m : Moment) (db : Db) : Except String α :=
  (q.run m (fun _ => 0) 0 db).map (·.1)

/-- Pure retry-memoization buffer for `freshId`: allocates lazily on first demand and replays the
exact same IDs at index `0, 1, …` if a transaction retries after a serialization conflict. -/
structure IdMemo where
  /-- Next fresh id to draw from the underlying sequence when a new slot is needed. -/
  next : Int64 := 1
  /-- IDs already drawn by earlier attempts of this call, in call order. -/
  memo : List Int64 := []
  deriving DecidableEq, Repr

namespace IdMemo

/-- Look up or lazily allocate the `i`-th fresh id of this call. -/
def take (s : IdMemo) (i : Nat) : Int64 × IdMemo :=
  match s.memo[i]? with
  | some id => (id, s)
  | none => (s.next, { next := s.next + 1, memo := s.memo ++ [s.next] })

/-- The infinite id stream represented by `s` starting at slot `i`: reuses memoized entries
first, then yields `s.next, s.next + 1, …`. -/
def stream (s : IdMemo) (idx : Nat) : Int64 :=
  match s.memo[idx]? with
  | some id => id
  | none => s.next + Int64.ofNat (idx - s.memo.length)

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

/-- Execute a `DbM` with lazy, retry-memoized `freshId` allocation. Pass the returned `IdMemo` into
any retry attempt (starting again at slot `0`) so the retry observes the exact same IDs. -/
def runMemo {eff : Effect} {Db α : Type} :
    DbM eff Db α → Moment → IdMemo → Nat → Db → Except String (α × Db × Nat) × IdMemo
  | .pure a, _, memo, i, db => (.ok (a, db, i), memo)
  | .abort why, _, memo, _, _ => (.error why, memo)
  | .moment k, m, memo, i, db => (k m).runMemo m memo i db
  | .freshIdK _ k, m, memo, i, db =>
    let (id, memo') := memo.take i
    (k id).runMemo m memo' (i + 1) db
  | .read _ eval k, m, memo, i, db => (k (eval db)).runMemo m memo i db
  | .write _ _ eval k, m, memo, i, db =>
    let (r, db') := eval db
    (k r).runMemo m memo i db'
  | .bothK l r k, m, memo, i, db =>
    match l.runMemo m memo i db with
    | (.error e, memo₁) => (.error e, memo₁)
    | (.ok (a, db₁, i₁), memo₁) =>
      match r.runMemo m memo₁ i₁ db₁ with
      | (.error e, memo₂) => (.error e, memo₂)
      | (.ok (b, db₂, i₂), memo₂) => (k (a, b)).runMemo m memo₂ i₂ db₂

/-- Lazy retry-memoized execution (`runMemo`) agrees identically with `run` on `memo.stream`,
and preserves the stream invariant across steps and retries. -/
theorem runMemo_eq_run {eff : Effect} {Db α : Type} (t : DbM eff Db α) (m : Moment)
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
  | abort why =>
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
  | read _ eval k ih =>
    exact ih (eval db) memo i db hle
  | write _ _ eval k ih =>
    exact ih (eval db).1 memo i (eval db).2 hle
  | bothK l r k ihl ihr ihk =>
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

/-! ### Weakest precondition (`wp`) & total/commit-existence (`wpTotal`, `commits`) -/

/-- Partial weakest precondition: every committed run of `t` at `m` from `db` (for every fresh-id
stream) satisfies `post a db'`. -/
def wp {eff : Effect} {Db α : Type} :
    DbM eff Db α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => True
  | .moment k, post, m, db => (k m).wp post m db
  | .freshIdK _ k, post, m, db => ∀ id : Int64, (k id).wp post m db
  | .read _ eval k, post, m, db => (k (eval db)).wp post m db
  | .write _ _ eval k, post, m, db =>
    let (r, db') := eval db
    (k r).wp post m db'
  | .bothK l r k, post, m, db =>
    l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db

/-- Total weakest precondition: `t` commits (never aborts) for every fresh-id stream and its
committed answer and post-state satisfy `post a db'`. -/
def wpTotal {eff : Effect} {Db α : Type} :
    DbM eff Db α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => False
  | .moment k, post, m, db => (k m).wpTotal post m db
  | .freshIdK _ k, post, m, db => ∀ id : Int64, (k id).wpTotal post m db
  | .read _ eval k, post, m, db => (k (eval db)).wpTotal post m db
  | .write _ _ eval k, post, m, db =>
    let (r, db') := eval db
    (k r).wpTotal post m db'
  | .bothK l r k, post, m, db =>
    l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => (k (a, b)).wpTotal post m db₂) m db₁) m db

/-- Commit-existence predicate: `t` commits without aborting from `db` at `m` for every id stream. -/
def commits {eff : Effect} {Db α : Type} (t : DbM eff Db α) (m : Moment) (db : Db) : Prop :=
  t.wpTotal (fun _ _ => True) m db

theorem wp_sound {eff : Effect} {Db α : Type} (t : DbM eff Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wp post m db) :
    ∀ ids i a db' i', t.run m ids i db = .ok (a, db', i') → post a db' := by
  induction t generalizing db with
  | pure a =>
    intro ids i a' db' i' hrun
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, _⟩
    exact hwp
  | abort why =>
    intro ids i a' db' i' hrun; cases hrun
  | moment k ih =>
    intro ids i a' db' i' hrun
    exact ih m post db hwp ids i a' db' i' hrun
  | freshIdK _ k ih =>
    intro ids i a' db' i' hrun
    exact ih (ids i) post db (hwp (ids i)) ids (i + 1) a' db' i' hrun
  | read _ eval k ih =>
    intro ids i a' db' i' hrun
    exact ih (eval db) post db hwp ids i a' db' i' hrun
  | write _ _ eval k ih =>
    intro ids i a' db' i' hrun
    exact ih (eval db).1 post (eval db).2 hwp ids i a' db' i' hrun
  | bothK l r k ihl ihr ihk =>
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

theorem wpTotal_sound {eff : Effect} {Db α : Type} (t : DbM eff Db α) (post : α → Db → Prop)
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
  | read _ eval k ih =>
    intro ids i
    exact ih (eval db) post db hwp ids i
  | write _ _ eval k ih =>
    intro ids i
    exact ih (eval db).1 post (eval db).2 hwp ids i
  | bothK l r k ihl ihr ihk =>
    intro ids i
    obtain ⟨a₁, db₁, i₁, hl, hp₁⟩ := ihl _ db hwp ids i
    obtain ⟨b₁, db₂, i₂, hr, hp₂⟩ := ihr _ db₁ hp₁ ids i₁
    obtain ⟨a', db', i', hk, hp'⟩ := ihk (a₁, b₁) post db₂ hp₂ ids i₂
    exact ⟨a', db', i', by simp [run, hl, hr, hk], hp'⟩

theorem commits_sound {eff : Effect} {Db α : Type} (t : DbM eff Db α) (m : Moment) (db : Db)
    (hc : t.commits m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') := by
  intro ids i
  obtain ⟨a, db', i', hrun, _⟩ := wpTotal_sound t _ m db hc ids i
  exact ⟨a, db', i', hrun⟩

theorem wp_mono {eff : Effect} {Db α : Type} {t : DbM eff Db α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wp P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wp Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => trivial
  | moment k ih => exact ih m h himpl
  | freshIdK _ k ih => intro id; exact ih id (h id) himpl
  | read _ eval k ih => exact ih (eval db) h himpl
  | write _ _ eval k ih => exact ih (eval db).1 h himpl
  | bothK l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

theorem wpTotal_implies_wp {eff : Effect} {Db α : Type} {t : DbM eff Db α} {post : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wpTotal post m db) : t.wp post m db := by
  induction t generalizing db with
  | pure _ => exact h
  | abort _ => exact False.elim h
  | moment k ih => exact ih m h
  | freshIdK _ k ih => intro id; exact ih id (h id)
  | read _ eval k ih => exact ih (eval db) h
  | write _ _ eval k ih => exact ih (eval db).1 h
  | bothK l r k ihl ihr ihk =>
    simp only [wpTotal, wp] at h ⊢
    exact wp_mono (ihl h) fun a db₁ h₁ =>
      wp_mono (ihr h₁) fun b db₂ h₂ => ihk (a, b) h₂

/-- Every read-only `QueryM` leaves `db` completely unchanged. -/
theorem query_run_db_eq {Db α : Type} (q : QueryM Db α) (m : Moment) (ids : Nat → Int64)
    (i : Nat) (db : Db) {a : α} {db' : Db} {i' : Nat}
    (h : q.run m ids i db = .ok (a, db', i')) : db' = db := by
  induction q generalizing i db db' i' with
  | pure x =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | abort _ => cases h
  | moment k ih => exact ih m i db h
  | freshIdK hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) i db h
  | write hw _ _ _ => cases hw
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

theorem wpTotal_mono {eff : Effect} {Db α : Type} {t : DbM eff Db α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wpTotal P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wpTotal Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => exact False.elim h
  | moment k ih => exact ih m h himpl
  | freshIdK _ k ih => intro id; exact ih id (h id) himpl
  | read _ eval k ih => exact ih (eval db) h himpl
  | write _ _ eval k ih => exact ih (eval db).1 h himpl
  | bothK l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

/-- Every `QueryM` preserves every invariant `P : Db → Prop` trivially. -/
theorem query_wp_const {Db α : Type} (q : QueryM Db α) (P : Db → Prop) (m : Moment) (db : Db)
    (hp : P db) : q.wp (fun _ db' => P db') m db := by
  induction q generalizing db with
  | pure _ => exact hp
  | abort _ => trivial
  | moment k ih => exact ih m db hp
  | freshIdK hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) db hp
  | write hw _ _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [wp]
    exact wp_mono (ihl db hp) fun a db₁ h₁ =>
      wp_mono (ihr db₁ h₁) fun b db₂ h₂ =>
        ihk (a, b) db₂ h₂

/-! ### `wp` and `wpTotal` rewrite lemmas -/

@[simp] theorem wp_pure {eff : Effect} {Db α : Type} (a : α) (post : α → Db → Prop) (m : Moment)
    (db : Db) : (DbM.pure (eff := eff) a).wp post m db ↔ post a db := .rfl

@[simp] theorem wp_abort {eff : Effect} {Db α : Type} (why : String) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) why).wp post m db ↔ True := .rfl

@[simp] theorem wp_moment {eff : Effect} {Db α : Type} (k : Moment → DbM eff Db α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wp post m db ↔ (k m).wp post m db := .rfl

@[simp] theorem wp_freshIdK {eff : Effect} {Db α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wp post m db ↔ ∀ id : Int64, (k id).wp post m db := .rfl

@[simp] theorem wp_read {eff : Effect} {Db α β : Type} (plan : SqlPlan) (eval : Db → β)
    (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read plan eval k).wp post m db ↔ (k (eval db)).wp post m db := .rfl

@[simp] theorem wp_write {eff : Effect} {Db α β : Type} (hw : eff = .write) (plan : SqlPlan)
    (eval : Db → β × Db) (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw plan eval k).wp post m db ↔ (k (eval db).1).wp post m (eval db).2 := .rfl

@[simp] theorem wp_bothK {eff : Effect} {Db α β γ : Type} (l : DbM eff Db β) (r : DbM eff Db γ)
    (k : β × γ → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.bothK l r k).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db := .rfl

theorem wp_bind {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wp post m db ↔ t.wp (fun a db' => (f a).wp post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wp]
    exact forall_congr' fun id => ih id f db
  | read _ eval k ih => exact ih (eval db) f db
  | write _ _ eval k ih => exact ih (eval db).1 f (eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [bind, wp]
    constructor
    · intro h
      exact wp_mono h fun a db₁ h₁ =>
        wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂
    · intro h
      exact wp_mono h fun a db₁ h₁ =>
        wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂

theorem wp_map {eff : Effect} {Db α β : Type} (f : α → β) (t : DbM eff Db α)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (f <$> t).wp post m db ↔ t.wp (fun a db' => post (f a) db') m db :=
  wp_bind t (fun a => DbM.pure (f a)) post m db

theorem wp_seq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wp post m db ↔ t.wp (fun _ db' => (u ()).wp post m db') m db :=
  wp_bind t (fun _ => u ()) post m db

theorem wp_seqLeft {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wp post m db ↔
      t.wp (fun a db' => (u ()).wp (fun _ db'' => post a db'') m db') m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wp post m db ↔ _
  simp only [wp_bind, wp_pure]

theorem wp_ite {eff : Effect} {Db α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (if c then t else e).wp post m db ↔ (c → t.wp post m db) ∧ (¬ c → e.wp post m db) := by
  by_cases hc : c <;> simp [hc]

theorem wp_liftQuery {Db α : Type} (q : QueryM Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wp post m db ↔ q.wp post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) post db
  | write hw _ _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [liftQuery, wp]
    constructor
    · intro h
      exact (ihl _ db).mp (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wp_getMoment {eff : Effect} {Db : Type} (post : Moment → Db → Prop)
    (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db)).wp post m db ↔ post m db := .rfl

theorem wp_now {eff : Effect} {Db : Type} (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (now (eff := eff) (Db := Db)).wp post m db ↔ post (Int64.ofNat (m.now_ms / 1000)) db := .rfl

theorem wp_nowMs {eff : Effect} {Db : Type} (post : Nat → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db)).wp post m db ↔ post m.now_ms db := .rfl

theorem wp_freshId {Db : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db)).wp post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wp_both {eff : Effect} {Db α β : Type} (l : DbM eff Db α) (r : DbM eff Db β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both l r).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

@[simp] theorem wpTotal_pure {eff : Effect} {Db α : Type} (a : α) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.pure (eff := eff) a).wpTotal post m db ↔ post a db := .rfl

@[simp] theorem wpTotal_abort {eff : Effect} {Db α : Type} (why : String) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) why).wpTotal post m db ↔ False := .rfl

@[simp] theorem wpTotal_moment {eff : Effect} {Db α : Type} (k : Moment → DbM eff Db α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wpTotal post m db ↔ (k m).wpTotal post m db := .rfl

@[simp] theorem wpTotal_freshIdK {eff : Effect} {Db α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wpTotal post m db ↔ ∀ id : Int64, (k id).wpTotal post m db := .rfl

@[simp] theorem wpTotal_read {eff : Effect} {Db α β : Type} (plan : SqlPlan) (eval : Db → β)
    (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read plan eval k).wpTotal post m db ↔ (k (eval db)).wpTotal post m db := .rfl

@[simp] theorem wpTotal_write {eff : Effect} {Db α β : Type} (hw : eff = .write) (plan : SqlPlan)
    (eval : Db → β × Db) (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw plan eval k).wpTotal post m db ↔ (k (eval db).1).wpTotal post m (eval db).2 := .rfl

@[simp] theorem wpTotal_bothK {eff : Effect} {Db α β γ : Type} (l : DbM eff Db β)
    (r : DbM eff Db γ) (k : β × γ → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.bothK l r k).wpTotal post m db ↔
      l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => (k (a, b)).wpTotal post m db₂) m db₁) m db := .rfl

theorem wpTotal_bind {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wpTotal post m db ↔ t.wpTotal (fun a db' => (f a).wpTotal post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wpTotal]
    exact forall_congr' fun id => ih id f db
  | read _ eval k ih => exact ih (eval db) f db
  | write _ _ eval k ih => exact ih (eval db).1 f (eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [bind, wpTotal]
    constructor
    · intro h
      exact wpTotal_mono h fun a db₁ h₁ =>
        wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂
    · intro h
      exact wpTotal_mono h fun a db₁ h₁ =>
        wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂

theorem wpTotal_map {eff : Effect} {Db α β : Type} (f : α → β) (t : DbM eff Db α)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (f <$> t).wpTotal post m db ↔ t.wpTotal (fun a db' => post (f a) db') m db :=
  wpTotal_bind t (fun a => DbM.pure (f a)) post m db

theorem wpTotal_seq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wpTotal post m db ↔ t.wpTotal (fun _ db' => (u ()).wpTotal post m db') m db :=
  wpTotal_bind t (fun _ => u ()) post m db

theorem wpTotal_seqLeft {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wpTotal post m db ↔
      t.wpTotal (fun a db' => (u ()).wpTotal (fun _ db'' => post a db'') m db') m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wpTotal post m db ↔ _
  simp only [wpTotal_bind, wpTotal_pure]

theorem wpTotal_ite {eff : Effect} {Db α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (if c then t else e).wpTotal post m db ↔
      (c → t.wpTotal post m db) ∧ (¬ c → e.wpTotal post m db) := by
  by_cases hc : c <;> simp [hc]

theorem wpTotal_liftQuery {Db α : Type} (q : QueryM Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wpTotal post m db ↔ q.wpTotal post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) post db
  | write hw _ _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [liftQuery, wpTotal]
    constructor
    · intro h
      exact (ihl _ db).mp (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wpTotal_getMoment {eff : Effect} {Db : Type} (post : Moment → Db → Prop)
    (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db)).wpTotal post m db ↔ post m db := .rfl

theorem wpTotal_now {eff : Effect} {Db : Type} (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (now (eff := eff) (Db := Db)).wpTotal post m db ↔ post (Int64.ofNat (m.now_ms / 1000)) db := .rfl

theorem wpTotal_nowMs {eff : Effect} {Db : Type} (post : Nat → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db)).wpTotal post m db ↔ post m.now_ms db := .rfl

theorem wpTotal_freshId {Db : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db)).wpTotal post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wpTotal_both {eff : Effect} {Db α β : Type} (l : DbM eff Db α) (r : DbM eff Db β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both l r).wpTotal post m db ↔
      l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

/-! ### Invariant preservation & indexed write GADT interface (`Cmd`, `TypedStore`, `TypedRunner`) -/

/-- A `DbM` preserves `I` when every committed run from an `I`-satisfying `db` ends in one. -/
def Preserves {eff : Effect} {Db α : Type} (t : DbM eff Db α) (I : Db → Prop) : Prop :=
  ∀ m db, I db → t.wp (fun _ db' => I db') m db

/-- Soundness of `Preserves` with respect to `DbM.run` over all fresh-id streams. -/
theorem Preserves.run_ok {eff : Effect} {Db α : Type} {t : DbM eff Db α} {I : Db → Prop}
    (hp : t.Preserves I) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hdb : I db) {a : α} {db' : Db} {i' : Nat} (hrun : t.run m ids i db = .ok (a, db', i')) :
    I db' :=
  wp_sound t (fun _ db' => I db') m db (hp m db hdb) ids i a db' i' hrun

/-- **Every read-only `QueryM` preserves every invariant `I` trivially.** -/
theorem QueryM.preserves_all {Db α : Type} (q : QueryM Db α) (I : Db → Prop) : q.Preserves I :=
  fun m db hdb => query_wp_const q I m db hdb

/-- Every write command in an indexed GADT `Cmd : Type → Type` preserves `I`. -/
def CmdPreserves {Db : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).Preserves I

/-- Every write command in `Cmd` commits without aborting from any `I`-satisfying `db`. -/
def CmdCommits {Db : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R) (m : Moment) (db : Db), I db → (runCmd c).commits m db

end DbM

/-- An indexed write-command interpreter over concrete database `Db` and GADT `Cmd : Type → Type`. -/
structure CmdHandler (Db : Type) (Cmd : Type → Type) where
  run : ∀ {R : Type}, Cmd R → TxnM Db R

/-- A live typed store over concrete database `Db` and indexed write GADT `Cmd : Type → Type`:
reads are free-standing `QueryM Db α`, writes execute typed `Cmd R` with exact return type `R`. -/
structure TypedStore (Db : Type) (Cmd : Type → Type) where
  lifetime : Lifetime := .process
  query : ∀ {α : Type}, QueryM Db α → Std.Async.Async (Result α)
  exec : ∀ {R : Type}, Cmd R → Std.Async.Async (Result R)

/-- Pure deterministic state of a typed store (for tests, loopback, and model checking). -/
structure TypedRunner (Db : Type) (Cmd : Type → Type) where
  handler : CmdHandler Db Cmd
  db : Db
  nextId : Int64 := 1

namespace TypedRunner

/-- Execute a read-only `QueryM` against `r.db` at `m`. -/
def runQuery {Db : Type} {Cmd : Type → Type} {α : Type} (r : TypedRunner Db Cmd) (m : Moment)
    (q : QueryM Db α) : Except String α :=
  q.runQuery m r.db

/-- Execute a write `Cmd R` against `r.db` at `m` using lazy `IdMemo` allocation, updating `r.db`
and `r.nextId` on commit and leaving `r.db` untouched on abort. -/
def exec {Db : Type} {Cmd : Type → Type} {R : Type} (r : TypedRunner Db Cmd) (m : Moment)
    (cmd : Cmd R) : Except String R × TypedRunner Db Cmd :=
  let (res, memo) := (r.handler.run cmd).runMemo m { next := r.nextId } 0 r.db
  match res with
  | .ok (a, db', _) => (.ok a, { r with db := db', nextId := memo.next })
  | .error e => (.error e, { r with nextId := memo.next })

end TypedRunner

/-! ## Typed `TableRef` operations in `DbM` -/

namespace TableRef

variable {Db K V : Type}

def get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K) : DbM eff Db (Option V) :=
  .read (.selectByKey t.name) (fun db => (t.getMap db).get k) .pure

def contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K) : DbM eff Db Bool :=
  .read (.selectByKey t.name) (fun db => (t.getMap db).contains k) .pure

def getMany {eff : Effect} [BEq K] (t : TableRef Db K V) (ks : List K) : DbM eff Db (List V) :=
  .read (.selectMany t.name) (fun db => (t.getMap db).getMany ks) .pure

def countWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    DbM eff Db Nat :=
  .read (.countWhere t.name tag) (fun db => (t.getMap db).countWhere p) .pure

def existsWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    DbM eff Db Bool :=
  .read (.existsWhere t.name tag) (fun db => (t.getMap db).existsWhere p) .pure

def filter {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    DbM eff Db (List V) :=
  .read (.selectWhere t.name tag none) (fun db => (t.getMap db).filter p) .pure

def whereIn {eff : Effect} {A : Type} [BEq A] (t : TableRef Db K V) (proj : V → A)
    (vals : List A) (tag : String := "any") : DbM eff Db (List V) :=
  .read (.selectWhere t.name tag none) (fun db => (t.getMap db).whereIn proj vals) .pure

def scanInOrder {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String := "order") : DbM eff Db (List V) :=
  .read (.selectWhere t.name tag (some limit)) (fun db => (t.getMap db).scanInOrder p cmp limit) .pure

def scanKeyset {eff : Effect} {C : Type} (t : TableRef Db K V) (p : V → Bool)
    (cmp : V → V → Bool) (after? : Option C) (past : C → V → Bool) (limit : Nat)
    (tag : String := "keyset") : DbM eff Db (List V) :=
  .read (.selectKeyset t.name tag limit)
    (fun db => (t.getMap db).scanKeyset p cmp after? past limit) .pure

def forUpdateSkipLocked (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String := "skip_locked") : TxnM Db (List V) :=
  .read (.selectWhere t.name tag (some limit) true)
    (fun db => (t.getMap db).forUpdateSkipLocked p cmp limit) .pure

def sumWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "sum") : DbM eff Db Int64 :=
  .read (.aggregate t.name "SUM" tag) (fun db => (t.getMap db).sumWhere p f) .pure

def minWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "min") : DbM eff Db (Option Int64) :=
  .read (.aggregate t.name "MIN" tag) (fun db => (t.getMap db).minWhere p f) .pure

def maxWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "max") : DbM eff Db (Option Int64) :=
  .read (.aggregate t.name "MAX" tag) (fun db => (t.getMap db).maxWhere p f) .pure

def avgWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "avg") : DbM eff Db (Option (Int64 × Nat)) :=
  .read (.aggregate t.name "AVG" tag) (fun db => (t.getMap db).avgWhere p f) .pure

def insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V) : TxnM Db Bool :=
  .write rfl (.insert t.name)
    (fun db =>
      let (ok, m') := (t.getMap db).insert k v
      (ok, t.setMap db m')) .pure

def upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V) : TxnM Db Unit :=
  .write rfl (.upsert t.name)
    (fun db => ((), t.setMap db ((t.getMap db).upsert k v))) .pure

def update [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) : TxnM Db Bool :=
  .write rfl (.updateByKey t.name false)
    (fun db =>
      let (ok, m') := (t.getMap db).update k f
      (ok, t.setMap db m')) .pure

def updateReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    TxnM Db (Option V) :=
  .write rfl (.updateByKey t.name true)
    (fun db =>
      let (r, m') := (t.getMap db).updateReturning k f
      (r, t.setMap db m')) .pure

def updateWhere (t : TableRef Db K V) (p : V → Bool) (f : V → V) (tag : String := "where") :
    TxnM Db (List V) :=
  .write rfl (.updateWhere t.name tag true)
    (fun db =>
      let (rs, m') := (t.getMap db).updateWhere p f
      (rs, t.setMap db m')) .pure

def delete [BEq K] (t : TableRef Db K V) (k : K) : TxnM Db Bool :=
  .write rfl (.deleteByKey t.name false)
    (fun db =>
      let (old, m') := (t.getMap db).deleteReturning k
      (old.isSome, t.setMap db m')) .pure

def deleteReturning [BEq K] (t : TableRef Db K V) (k : K) : TxnM Db (Option V) :=
  .write rfl (.deleteByKey t.name true)
    (fun db =>
      let (old, m') := (t.getMap db).deleteReturning k
      (old, t.setMap db m')) .pure

def deleteWhere (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    TxnM Db (List V) :=
  .write rfl (.deleteWhere t.name tag true)
    (fun db =>
      let (rs, m') := (t.getMap db).deleteWhere p
      (rs, t.setMap db m')) .pure

/-! ### `wp` and `wpTotal` lemmas for `TableRef` operations -/

theorem wp_get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) k).wp post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wp_contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) k).wp post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wp_getMany {eff : Effect} [BEq K] (t : TableRef Db K V) (ks : List K)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) ks).wp post m db ↔ post ((t.getMap db).getMany ks) db := .rfl

theorem wp_countWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) p tag).wp post m db ↔ post ((t.getMap db).countWhere p) db := .rfl

theorem wp_existsWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) p tag).wp post m db ↔ post ((t.getMap db).existsWhere p) db := .rfl

theorem wp_filter {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.filter (eff := eff) p tag).wp post m db ↔ post ((t.getMap db).filter p) db := .rfl

theorem wp_whereIn {eff : Effect} {A : Type} [BEq A] (t : TableRef Db K V) (proj : V → A)
    (vals : List A) (tag : String) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.whereIn (eff := eff) proj vals tag).wp post m db ↔
      post ((t.getMap db).whereIn proj vals) db := .rfl

theorem wp_scanInOrder {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanInOrder (eff := eff) p cmp limit tag).wp post m db ↔
      post ((t.getMap db).scanInOrder p cmp limit) db := .rfl

theorem wp_scanKeyset {eff : Effect} {C : Type} (t : TableRef Db K V) (p : V → Bool)
    (cmp : V → V → Bool) (after? : Option C) (past : C → V → Bool) (limit : Nat) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) p cmp after? past limit tag).wp post m db ↔
      post ((t.getMap db).scanKeyset p cmp after? past limit) db := .rfl

theorem wp_forUpdateSkipLocked (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.forUpdateSkipLocked p cmp limit tag).wp post m db ↔
      post ((t.getMap db).forUpdateSkipLocked p cmp limit) db := .rfl

theorem wp_sumWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) p f tag).wp post m db ↔ post ((t.getMap db).sumWhere p f) db := .rfl

theorem wp_minWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) p f tag).wp post m db ↔ post ((t.getMap db).minWhere p f) db := .rfl

theorem wp_maxWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) p f tag).wp post m db ↔ post ((t.getMap db).maxWhere p f) db := .rfl

theorem wp_avgWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Option (Int64 × Nat) → Db → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) p f tag).wp post m db ↔ post ((t.getMap db).avgWhere p f) db := .rfl

theorem wp_insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert k v).wp post m db ↔
      post ((t.getMap db).insert k v).1 (t.setMap db ((t.getMap db).insert k v).2) := .rfl

theorem wp_upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert k v).wp post m db ↔ post () (t.setMap db ((t.getMap db).upsert k v)) := .rfl

theorem wp_update [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.update k f).wp post m db ↔
      post ((t.getMap db).update k f).1 (t.setMap db ((t.getMap db).update k f).2) := .rfl

theorem wp_updateReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateReturning k f).wp post m db ↔
      post ((t.getMap db).updateReturning k f).1
        (t.setMap db ((t.getMap db).updateReturning k f).2) := .rfl

theorem wp_updateWhere (t : TableRef Db K V) (p : V → Bool) (f : V → V) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere p f tag).wp post m db ↔
      post ((t.getMap db).updateWhere p f).1
        (t.setMap db ((t.getMap db).updateWhere p f).2) := .rfl

theorem wp_delete [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.delete k).wp post m db ↔
      post ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wp_deleteReturning [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning k).wp post m db ↔
      post ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wp_deleteWhere (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere p tag).wp post m db ↔
      post ((t.getMap db).deleteWhere p).1
        (t.setMap db ((t.getMap db).deleteWhere p).2) := .rfl

theorem wpTotal_get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) k).wpTotal post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wpTotal_contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) k).wpTotal post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wpTotal_getMany {eff : Effect} [BEq K] (t : TableRef Db K V) (ks : List K)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) ks).wpTotal post m db ↔ post ((t.getMap db).getMany ks) db := .rfl

theorem wpTotal_countWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) p tag).wpTotal post m db ↔ post ((t.getMap db).countWhere p) db := .rfl

theorem wpTotal_existsWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) p tag).wpTotal post m db ↔ post ((t.getMap db).existsWhere p) db := .rfl

theorem wpTotal_filter {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.filter (eff := eff) p tag).wpTotal post m db ↔ post ((t.getMap db).filter p) db := .rfl

theorem wpTotal_whereIn {eff : Effect} {A : Type} [BEq A] (t : TableRef Db K V) (proj : V → A)
    (vals : List A) (tag : String) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.whereIn (eff := eff) proj vals tag).wpTotal post m db ↔
      post ((t.getMap db).whereIn proj vals) db := .rfl

theorem wpTotal_scanInOrder {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanInOrder (eff := eff) p cmp limit tag).wpTotal post m db ↔
      post ((t.getMap db).scanInOrder p cmp limit) db := .rfl

theorem wpTotal_scanKeyset {eff : Effect} {C : Type} (t : TableRef Db K V) (p : V → Bool)
    (cmp : V → V → Bool) (after? : Option C) (past : C → V → Bool) (limit : Nat) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) p cmp after? past limit tag).wpTotal post m db ↔
      post ((t.getMap db).scanKeyset p cmp after? past limit) db := .rfl

theorem wpTotal_forUpdateSkipLocked (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.forUpdateSkipLocked p cmp limit tag).wpTotal post m db ↔
      post ((t.getMap db).forUpdateSkipLocked p cmp limit) db := .rfl

theorem wpTotal_sumWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) p f tag).wpTotal post m db ↔ post ((t.getMap db).sumWhere p f) db := .rfl

theorem wpTotal_minWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) p f tag).wpTotal post m db ↔ post ((t.getMap db).minWhere p f) db := .rfl

theorem wpTotal_maxWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) p f tag).wpTotal post m db ↔ post ((t.getMap db).maxWhere p f) db := .rfl

theorem wpTotal_avgWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String) (post : Option (Int64 × Nat) → Db → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) p f tag).wpTotal post m db ↔ post ((t.getMap db).avgWhere p f) db := .rfl

theorem wpTotal_insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert k v).wpTotal post m db ↔
      post ((t.getMap db).insert k v).1 (t.setMap db ((t.getMap db).insert k v).2) := .rfl

theorem wpTotal_upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert k v).wpTotal post m db ↔ post () (t.setMap db ((t.getMap db).upsert k v)) := .rfl

theorem wpTotal_update [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.update k f).wpTotal post m db ↔
      post ((t.getMap db).update k f).1 (t.setMap db ((t.getMap db).update k f).2) := .rfl

theorem wpTotal_updateReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateReturning k f).wpTotal post m db ↔
      post ((t.getMap db).updateReturning k f).1
        (t.setMap db ((t.getMap db).updateReturning k f).2) := .rfl

theorem wpTotal_updateWhere (t : TableRef Db K V) (p : V → Bool) (f : V → V) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere p f tag).wpTotal post m db ↔
      post ((t.getMap db).updateWhere p f).1
        (t.setMap db ((t.getMap db).updateWhere p f).2) := .rfl

theorem wpTotal_delete [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.delete k).wpTotal post m db ↔
      post ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wpTotal_deleteReturning [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning k).wpTotal post m db ↔
      post ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wpTotal_deleteWhere (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere p tag).wpTotal post m db ↔
      post ((t.getMap db).deleteWhere p).1
        (t.setMap db ((t.getMap db).deleteWhere p).2) := .rfl

end TableRef

/-! ## `db_wp` tactic: collapses `DbM.wp`, `DbM.wpTotal`, and `DbM.commits` directly to `TableMap` goals -/

syntax (name := dbWp) "db_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| db_wp [$defs,*]) => `(tactic|
      simp only [$defs,*, DbM.commits, DbM.bind_eq, DbM.pure_eq,
        DbM.wp_pure, DbM.wp_abort, DbM.wp_moment, DbM.wp_freshIdK, DbM.wp_read, DbM.wp_write,
        DbM.wp_bothK, DbM.wp_bind, DbM.wp_map, DbM.wp_seq, DbM.wp_seqLeft, DbM.wp_ite,
        DbM.wp_liftQuery, DbM.wp_getMoment, DbM.wp_now, DbM.wp_nowMs, DbM.wp_freshId, DbM.wp_both,
        DbM.wpTotal_pure, DbM.wpTotal_abort, DbM.wpTotal_moment, DbM.wpTotal_freshIdK,
        DbM.wpTotal_read, DbM.wpTotal_write, DbM.wpTotal_bothK, DbM.wpTotal_bind, DbM.wpTotal_map,
        DbM.wpTotal_seq, DbM.wpTotal_seqLeft, DbM.wpTotal_ite, DbM.wpTotal_liftQuery,
        DbM.wpTotal_getMoment, DbM.wpTotal_now, DbM.wpTotal_nowMs, DbM.wpTotal_freshId,
        DbM.wpTotal_both,
        TableRef.wp_get, TableRef.wp_contains, TableRef.wp_getMany, TableRef.wp_countWhere,
        TableRef.wp_existsWhere, TableRef.wp_filter, TableRef.wp_whereIn, TableRef.wp_scanInOrder,
        TableRef.wp_scanKeyset, TableRef.wp_forUpdateSkipLocked, TableRef.wp_sumWhere,
        TableRef.wp_minWhere, TableRef.wp_maxWhere, TableRef.wp_avgWhere,
        TableRef.wp_insert, TableRef.wp_upsert, TableRef.wp_update, TableRef.wp_updateReturning,
        TableRef.wp_updateWhere, TableRef.wp_delete, TableRef.wp_deleteReturning,
        TableRef.wp_deleteWhere,
        TableRef.wpTotal_get, TableRef.wpTotal_contains, TableRef.wpTotal_getMany,
        TableRef.wpTotal_countWhere, TableRef.wpTotal_existsWhere, TableRef.wpTotal_filter,
        TableRef.wpTotal_whereIn, TableRef.wpTotal_scanInOrder, TableRef.wpTotal_scanKeyset,
        TableRef.wpTotal_forUpdateSkipLocked, TableRef.wpTotal_sumWhere, TableRef.wpTotal_minWhere,
        TableRef.wpTotal_maxWhere, TableRef.wpTotal_avgWhere,
        TableRef.wpTotal_insert, TableRef.wpTotal_upsert, TableRef.wpTotal_update,
        TableRef.wpTotal_updateReturning, TableRef.wpTotal_updateWhere, TableRef.wpTotal_delete,
        TableRef.wpTotal_deleteReturning, TableRef.wpTotal_deleteWhere,
        implies_true, and_true, true_and])
  | `(tactic| db_wp) => `(tactic| db_wp [DbM.bind_eq])

end Lanes.Db
