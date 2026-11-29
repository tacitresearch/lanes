/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsSound
public import Lanes.Db.OnceSound
public import Lanes.Db.Wp
public import Lanes.Web.Auth.Rows

/-!
What the rows of `Lanes/Web/Auth/Rows.lean` keep, for every database:

- **Failed log-ins stay within their limit.** Every transaction of `Failures` keeps each user's
  row `Auth.Attempts.Bounded` (`Failures.bounded`): at most `limit` failures, and an account with
  that many is locked. With `Db.invariant`, so is every database the store may hold, across
  restarts, lost `COMMIT`s and retries.
- **A failure is counted in the row.** `failed` leaves the count `Auth.Attempts.fail` gives
  (`Failures.failed_run`), so an unlocked account locks at its limit of failures in a row
  (`Failures.locked_unlock_failed`), and stays locked (`Failures.locked_stays`).
- **A session is let in exactly while its row is live.** `accepts` answers the user of the row
  that is live at the time judged, and keeps the row (`Sessions.accepts_run`).
- **A session closed or over stays so.** In the database a `close` or a refusing `accepts`
  leaves when it commits, `accepts` lets nobody in with its id, at any time, until a later
  `open` (`Sessions.closed_refused`, `Sessions.over_stays`).
- **A use close to the last one writes nothing.** Within `touch_s` of the use last written,
  an `accepts` that lets the session in leaves the database as it was
  (`Sessions.accepts_reads`).
-/

@[expose] public section

namespace Lanes.Auth.Rows

open Lanes.Db

namespace Failures

variable (cfg : Config)

/-- Every user's row is within the limit. -/
def Bounded (db : Db) : Prop := (table cfg).Every (fun r => Auth.Attempts.Bounded cfg.limit r.attempts) db

theorem attempts_of {user : String} {a : Auth.Attempts} (h : a.failures < 2 ^ 63) :
    (AttemptsRow.of user a).attempts = a := by
  simp [AttemptsRow.of, AttemptsRow.attempts, Int64.toInt_ofNat_of_lt h]

/-- An operation of these transactions: on the table, writing only rows within the limit. -/
def Good (o : Op) : Prop :=
  (o.table.name = (table cfg).table.name → o.table = (table cfg).table) ∧
    ∀ r, o.written = some r → ∀ a, (table cfg).ofRow r = some a → Auth.Attempts.Bounded cfg.limit a.attempts

theorem read_good (user : String) : (read cfg user).All (Good cfg) :=
  Txn.All.bind (Txn.All.bind (Txn.All.single ⟨fun _ => rfl, fun _ h => by cases h⟩) fun r => by
    cases r with
    | some x =>
      refine Txn.All.bind ?_ fun _ => .pure _
      unfold TableOf.decode; split
      · exact .pure _
      · exact .abort _
    | none => exact .pure _) fun _ => .pure _

theorem write_good (user : String) {a : Auth.Attempts}
    (ha : Auth.Attempts.Bounded cfg.limit a) : (write cfg user a).All (Good cfg) := by
  refine Txn.All.map _ (Txn.All.single ⟨fun _ => rfl, fun r hr b hb => ?_⟩)
  simp only [Op.written, Option.some.injEq] at hr
  subst hr
  rw [(table cfg).ofRow_toRow] at hb
  obtain rfl := Option.some.inj hb
  rw [attempts_of (by have := ha.1; have := cfg.limit_lt; omega)]
  exact ha

theorem good_bounded {α : Type} {t : Txn α} (ht : t.All (Good cfg)) :
    ∀ db a db', Bounded cfg db → t.run db = .ok (a, db') → Bounded cfg db' :=
  ht.keeps fun o ho _ _ _ hP h => (table cfg).every_apply o ho.1 ho.2 h hP

/-- **Failed log-ins stay within their limit.** Every transaction of `Failures` keeps every
user's row within it. -/
theorem bounded (user : String) :
    (∀ db a db', Bounded cfg db → (failed cfg user).run db = .ok (a, db') → Bounded cfg db') ∧
    (∀ db a db', Bounded cfg db → (succeeded cfg user).run db = .ok (a, db') → Bounded cfg db') ∧
    (∀ db a db', Bounded cfg db → (unlock cfg user).run db = .ok (a, db') → Bounded cfg db') ∧
    (∀ db a db', Bounded cfg db → (locked cfg user).run db = .ok (a, db') → Bounded cfg db') := by
  refine ⟨good_bounded cfg ?_, good_bounded cfg ?_, good_bounded cfg ?_, good_bounded cfg ?_⟩
  · exact Txn.All.bind (read_good cfg user) fun x =>
      Txn.All.bind (write_good cfg user (Auth.Attempts.bounded_fail _ _)) fun _ => .pure _
  · exact Txn.All.bind (read_good cfg user) fun x => write_good cfg user (Auth.Attempts.bounded_succeed _ _)
  · exact write_good cfg user (by simp [Auth.Attempts.Bounded, Auth.Attempts.unlock]; omega)
  · exact Txn.All.bind (read_good cfg user) fun _ => .pure _

/-- A user's failed log-ins in `db`: what `read` answers. -/
def attemptsOf (db : Db) (user : String) : Auth.Attempts :=
  ((((db.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.text user])).bind
    (table cfg).ofRow).map (·.attempts)).getD {}

variable {cfg} {db db' : Db} {user : String}

theorem read_wp : (read cfg user).wp (fun a db' => db' = db ∧ a = attemptsOf cfg db user) db := by
  txn_wp [read]
  intro _
  constructor <;> intros <;> simp [attemptsOf, *]

theorem write_wp {a : Auth.Attempts} (ha : a.failures ≤ cfg.limit) :
    (write cfg user a).wp (fun _ db' => attemptsOf cfg db' user = a) db := by
  txn_wp [write]
  intro b db' h
  change attemptsOf cfg db' user = a
  have hkey : (table cfg).table.keyOf ((table cfg).toRow (AttemptsRow.of user a)) = [.text user] := rfl
  have hclash : (table cfg).table.clashes (db.rows (table cfg).table.name)
      ((table cfg).toRow (AttemptsRow.of user a)) = false := rfl
  have hrows := Op.rows_apply _ h (table cfg).table.name
  simp only [Op.writes, Op.table, true_and, ↓reduceIte, Op.onRows, hclash, hkey,
    Bool.false_eq_true] at hrows
  have hfind : (db'.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.text user])
      = some ((table cfg).toRow (AttemptsRow.of user a)) := by
    rw [hrows]
    refine Keys.find_only ((Table.mem_insertSorted ..).mpr (.inl rfl)) (by simp [Table.hasKey, hkey])
      fun x hx hp => ((Table.mem_insertSorted ..).mp hx).resolve_right fun hx => ?_
    simp [Table.without, hp] at hx
  simp [attemptsOf, hfind, (table cfg).ofRow_toRow,
    attempts_of (user := user) (a := a) (by have := cfg.limit_lt; omega)]

/-- **A failure is counted in the row.** `failed` answers the count before it, failed once
more, and leaves it in the row. -/
theorem failed_run {a : Auth.Attempts} (h : (failed cfg user).run db = .ok (a, db')) :
    a = (attemptsOf cfg db user).fail cfg.limit ∧ attemptsOf cfg db' user = a := by
  refine (Txn.wp_iff _ (fun a db' => a = (attemptsOf cfg db user).fail cfg.limit ∧
    attemptsOf cfg db' user = a) db).mp ?_ _ _ h
  simp only [failed, Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, Txn.wp_pure]
  refine Txn.wp_mono read_wp ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact Txn.wp_mono (write_wp (Auth.Attempts.bounded_fail _ _).1) fun _ _ h => ⟨rfl, h⟩

theorem succeeded_run {u : Unit} (h : (succeeded cfg user).run db = .ok (u, db')) :
    attemptsOf cfg db' user = (attemptsOf cfg db user).succeed := by
  refine (Txn.wp_iff _ (fun _ db' => attemptsOf cfg db' user = (attemptsOf cfg db user).succeed)
    db).mp ?_ _ _ h
  simp only [succeeded, Txn.bind_eq, Txn.wp_bind]
  refine Txn.wp_mono read_wp ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact write_wp (Nat.zero_le _)

theorem unlock_run {u : Unit} (h : (unlock cfg user).run db = .ok (u, db')) :
    attemptsOf cfg db' user = Auth.Attempts.unlock :=
  (Txn.wp_iff _ _ db).mp (write_wp (Nat.zero_le _)) _ _ h

/-- **Only `unlock` unlocks a row.** A locked account is locked after a failure and after a
success. -/
theorem locked_stays (hlocked : (attemptsOf cfg db user).locked) :
    (∀ a, (failed cfg user).run db = .ok (a, db') → (attemptsOf cfg db' user).locked) ∧
    (∀ u, (succeeded cfg user).run db = .ok (u, db') → (attemptsOf cfg db' user).locked) := by
  have := Auth.Attempts.locked_stays hlocked cfg.limit
  refine ⟨fun a h => ?_, fun u h => ?_⟩
  · obtain ⟨rfl, h⟩ := failed_run h
    exact h ▸ this.1
  · exact succeeded_run h ▸ this.2

/-- `n` failures in a row, each on the database the last left, count as `n` of
`Auth.Attempts.fail`. -/
theorem failed_repeat (dbs : Nat → Db) (n : Nat)
    (h : ∀ i < n, ∃ a, (failed cfg user).run (dbs i) = .ok (a, dbs (i + 1))) :
    attemptsOf cfg (dbs n) user = Nat.repeat (·.fail cfg.limit) n (attemptsOf cfg (dbs 0) user) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, ha⟩ := h n (Nat.lt_succ_self n)
    obtain ⟨rfl, ha⟩ := failed_run ha
    rw [ha, ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
    rfl

/-- **An account kept as a row locks at its limit.** After `unlock`, and `n` failures in a row,
each on the database the last left, the account is locked exactly when `n` is its limit or
more, and at least one. -/
theorem locked_unlock_failed {db : Db} {u : Unit} (dbs : Nat → Db) (n : Nat)
    (hunlock : (unlock cfg user).run db = .ok (u, dbs 0))
    (h : ∀ i < n, ∃ a, (failed cfg user).run (dbs i) = .ok (a, dbs (i + 1))) :
    (attemptsOf cfg (dbs n) user).locked = (decide (0 < n) && decide (cfg.limit ≤ n)) := by
  rw [failed_repeat dbs n h, unlock_run hunlock, Auth.Attempts.locked_unlock_repeat]

end Failures

namespace Sessions

variable (cfg : Config)

theorem delete_absent {id : Int64} {db db' : Db} {b : Bool}
    (h : (Op.delete (table cfg).table [.int id]).apply db = .ok (b, db')) :
    (Op.get (table cfg).table [.int id]).valid = true ∧
      (db'.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.int id]) = none := by
  have hrows := Op.rows_apply _ h (table cfg).table.name
  simp only [Op.writes, Op.table, true_and, ↓reduceIte] at hrows
  refine ⟨by simpa [Op.valid] using (Op.apply_ok _ h).1, ?_⟩
  rw [hrows, Op.delete_rows]
  exact List.find?_eq_none.mpr fun x hx => by simpa using (List.mem_filter.mp hx).2

theorem absent_refused {id : Int64} {db : Db}
    (h : (Op.get (table cfg).table [.int id]).valid = true ∧
      (db.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.int id]) = none)
    (now_s : Int64) : (accepts cfg id now_s).run db = .ok (none, db) := by
  have hget : (Op.get (table cfg).table [.int id]).apply db = .ok (none, db) := by
    unfold Op.apply
    simp only [h.1, ↓reduceIte, Op.writes, Op.onRows, Op.table]
    rw [h.2]
    rfl
  simp only [accepts, TableOf.get, Txn.bind_eq, Txn.get]
  rw [Txn.run_bind, Txn.run_bind]
  erw [Txn.run_op_ok _ hget]
  rfl

/-- **A closed session stays closed.** Once `close id` has committed, `accepts id` lets nobody
in, at any time, and changes nothing. -/
theorem closed_refused (id now_s : Int64) {db : Db} {u : Unit} {db' : Db}
    (h : (close cfg id).run db = .ok (u, db')) : (accepts cfg id now_s).run db' = .ok (none, db') := by
  obtain ⟨b, hb, -⟩ := Lanes.Db.Jobs.Queue.run_map _ _ h
  exact absent_refused cfg (delete_absent cfg (Txn.run_single hb)) now_s

/-- **A session that is over stays over.** Once `accepts id` has refused, it lets nobody in at
any time, an earlier one too, and changes nothing more. -/
theorem over_stays (id now_s : Int64) {db db' : Db}
    (h : (accepts cfg id now_s).run db = .ok (none, db')) (later_s : Int64) :
    (accepts cfg id later_s).run db' = .ok (none, db') := by
  refine absent_refused cfg ?_ later_s
  refine (Txn.wp_iff _ (fun a db' => a = none → (Op.get (table cfg).table [.int id]).valid = true ∧
      (db'.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.int id]) = none) db).mp
    ?_ _ _ h rfl
  simp only [accepts, Txn.bind_eq, Txn.wp_bind, TableOf.wp_get]
  refine fun hv => ⟨fun hnone _ => ⟨hv, hnone⟩, fun r _ a _ => ?_⟩
  split
  · split
    · rw [Txn.wp_bind]
      exact (Txn.wp_iff _ _ _).mpr fun _ _ _ h => by cases h
    · exact fun h => by cases h
  · simp only [close, Txn.wp_bind, Txn.wp_pure, Txn.pure_eq]
    exact fun b db' h _ => delete_absent cfg h

/-- The session of an id in `db`: what `accepts` reads. -/
def rowOf (db : Db) (id : Int64) : Option SessionRow :=
  ((db.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.int id])).bind (table cfg).ofRow

/-- **A session is let in exactly while its row is live.** `accepts` answers the user of the
row that is live at the later of `now_s` and its last use, and leaves that row, marked used
when `now_s` is more than `touch_s` past the use last written. -/
theorem accepts_run (id now_s : Int64) {db db' : Db} {a : Option String}
    (h : (accepts cfg id now_s).run db = .ok (a, db')) :
    a = (((rowOf cfg db id).filter fun r => SessionRow.live cfg r (max now_s r.used_s)).map (·.user)) ∧
    ∀ r, rowOf cfg db id = some r → SessionRow.live cfg r (max now_s r.used_s) →
      rowOf cfg db' id = some (if r.used_s + cfg.touch_s < now_s
        then { r with used_s := max now_s r.used_s } else r) := by
  refine (Txn.wp_iff _ (fun a db' =>
    a = (((rowOf cfg db id).filter fun r => SessionRow.live cfg r (max now_s r.used_s)).map (·.user)) ∧
    ∀ r, rowOf cfg db id = some r → SessionRow.live cfg r (max now_s r.used_s) →
      rowOf cfg db' id = some (if r.used_s + cfg.touch_s < now_s
        then { r with used_s := max now_s r.used_s } else r)) db).mp ?_ _ _ h
  simp only [accepts, Txn.bind_eq, Txn.wp_bind, TableOf.wp_get]
  refine fun hv => ⟨fun hnone => by simp [rowOf, hnone, Txn.wp], fun r₀ hfind r hr => ?_⟩
  have hrow : rowOf cfg db id = some r := by simp [rowOf, hfind, hr]
  split
  · next hlive =>
    split
    · next htouch =>
      refine fun b db₁ hap => ?_
      change _ ∧ _
      have hid : r₀ = (table cfg).toRow r := by
        simp only [table] at hr ⊢
        split at hr <;> cases hr
        rfl
      have hk : r.id = id := by
        simpa [hid, Table.hasKey, Table.keyOf, table] using List.find?_some hfind
      subst hk
      have hkey : (table cfg).table.keyOf ((table cfg).toRow { r with used_s := max now_s r.used_s }) = [.int r.id] := rfl
      have hany : (db.rows (table cfg).table.name).any ((table cfg).table.hasKey [.int r.id]) = true :=
        List.any_eq_true.mpr ⟨r₀, List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
      have hclash : (table cfg).table.clashes (db.rows (table cfg).table.name)
          ((table cfg).toRow { r with used_s := max now_s r.used_s }) = false := by
        simp [Table.clashes, table, byUser]
      have hrows := Op.rows_apply _ hap (table cfg).table.name
      simp only [Op.writes, Op.table, true_and, ↓reduceIte, Op.onRows, hkey, hany, hclash,
        Bool.not_true, Bool.or_self, Bool.false_eq_true] at hrows
      have hsame : (((table cfg).table.hasKey [.int r.id]) ∘ fun x => if (table cfg).table.hasKey [.int r.id] x then
          ((table cfg).toRow { r with used_s := max now_s r.used_s }) else x) = ((table cfg).table.hasKey [.int r.id]) := by
        funext x
        cases hx : (table cfg).table.hasKey [.int r.id] x
        · simp [hx]
        · simp only [Function.comp, hx, ↓reduceIte]
          simpa [Table.hasKey] using hkey
      have hfind' : (db₁.rows (table cfg).table.name).find? ((table cfg).table.hasKey [.int r.id])
          = some ((table cfg).toRow { r with used_s := max now_s r.used_s }) := by
        rw [hrows, List.find?_map, hsame, hfind]
        simp [List.find?_some hfind]
      have hrow' : rowOf cfg db₁ r.id = some { r with used_s := max now_s r.used_s } := by
        simp [rowOf, hfind', (table cfg).ofRow_toRow]
      simp [hrow, hrow', hlive, htouch, Option.filter]
    · next htouch =>
      change _ ∧ _
      simp [hrow, hlive, htouch, Option.filter]
  · next hlive =>
    refine fun b db₁ hap => ?_
    change _ ∧ _
    simp [hrow, hlive, Option.filter]

/-- **A use close to the last one writes nothing.** When the session `accepts` lets in was last
written as used at most `touch_s` before `now_s`, `accepts` leaves the database as it was, so
that requests of one session at once do not conflict. -/
theorem accepts_reads (id now_s : Int64) {db : Db} {u : String} {db' : Db}
    (hnear : ∀ r db₁, ((table cfg).get [.int id]).run db = .ok (some r, db₁) →
      now_s ≤ r.used_s + cfg.touch_s)
    (h : (accepts cfg id now_s).run db = .ok (some u, db')) : db' = db := by
  simp only [accepts, Txn.bind_eq] at h
  obtain ⟨found, db₁, hget, h⟩ := Txn.run_bind_ok_inv h
  obtain rfl := (TableOf.get_reads _ _).run hget
  cases found with
  | none => simp [Txn.run_pure] at h
  | some r =>
    have hquiet : ¬ r.used_s + cfg.touch_s < now_s := Int64.not_lt.mpr (hnear r _ hget)
    simp only [hquiet, ite_false] at h
    split at h
    · simp only [Txn.pure_eq, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · obtain ⟨_, _, _, h⟩ := Txn.run_bind_ok_inv h
      simp [Txn.run_pure] at h

end Sessions

end Lanes.Auth.Rows
