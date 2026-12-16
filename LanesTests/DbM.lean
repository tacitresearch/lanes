/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Proofs
public import Lanes.Testing
public import Lanes.Db.CallFlow
public import Lanes.Services.Postgres.Migration
public import LanesTests.Standalone

/-! Unit tests, model checks, DST, live worker throughput test, and `db_wp` proofs for `TableMap`,
`DbM`, `lanes_data schema`, rich `Sql.Op`, `Jobs`/`Once`/`Auth.Rows` `DbM` APIs, and `MigrationOp`. -/

@[expose] public section

namespace LanesTests.DbM

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Sql

/-! ## `lanes_data schema` + `TableMap` + `DbM` -/

lanes_data structure Account where
  id : Int64
  name : String
  balance : Int64
  tag : Option String := none
  deriving DecidableEq, Repr, ToJson, FromJson
  table accounts key id
    index byTag on tag

lanes_data structure Entry where
  id : Int64
  account : Int64
  delta : Int64
  createdAt : Int64
  deriving DecidableEq, Repr, ToJson, FromJson
  table entries key id
    index byAccount on account

lanes_data schema LedgerDb where
  accounts
  entries

inductive LedgerCmd : Type → Type where
  | deposit (acctId : Int64) (amount : Int64) : LedgerCmd Bool
  | getBalance (acctId : Int64) : LedgerCmd (Option Int64)

def readBalance (acctId : Int64) : QueryM LedgerDb String (Option Int64) := do
  return (← LedgerDb.accountsRef.get acctId).map (·.balance)

def depositTxn (acctId amount : Int64) : TxnM LedgerDb String Bool := do
  if amount.toInt ≤ 0 then return false
  let (acct?, nowMs) ← DbM.liftQuery (DbM.both (LedgerDb.accountsRef.get acctId) DbM.nowMs)
  match acct? with
  | none => return false
  | some acct =>
    if acct.balance.toInt + amount.toInt > Int64.maxValue.toInt then return false
    let eid ← DbM.freshId
    let _ ← LedgerDb.accountsRef.upsert { acct with balance := acct.balance + amount }
    let _ ← LedgerDb.entriesRef.upsert
      { id := eid, account := acctId, delta := amount, createdAt := nowMs }
    return true

/-- error: Application type mismatch: The argument
  LedgerDb.accountsRef.insert { id := 1, name := "x", balance := 0 }
has type
  TxnM LedgerDb String Bool
but is expected to have type
  DbM Effect.read LedgerDb String Bool
in the application
  both (LedgerDb.accountsRef.insert { id := 1, name := "x", balance := 0 }) -/
#guard_msgs in
example : QueryM LedgerDb String (Bool × Option Account) :=
  DbM.both (LedgerDb.accountsRef.insert (E := String) { id := 1, name := "x", balance := 0 })
    (LedgerDb.accountsRef.get 1)

def ledgerHandler : CmdHandler LedgerDb String LedgerCmd where
  run
    | .deposit acctId amount => depositTxn acctId amount
    | .getBalance acctId => DbM.liftQuery (readBalance acctId)

/-- Every account has a non-negative balance. -/
def NonNegBalances (db : LedgerDb) : Prop :=
  ∀ k a, db.accounts.get k = some a → 0 ≤ a.balance.toInt

theorem readBalance_preserves (acctId : Int64) :
    DbM.Preserves (readBalance acctId) NonNegBalances :=
  QueryM.preserves_all (readBalance acctId) NonNegBalances

/-! ### `int64_omega` and `DbM.ofTotal` / `QueryM.ofTotal` ergonomics tests -/

private example (a b c : Int64) (h1 : a ≤ b) (h2 : b < c) : a < c := by int64_omega
private example (a b : Int64) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by int64_omega
private example (a b : Int64) (h1 : a < b) : a ≠ b := by int64_omega
private example (n : Nat) (h : n < 2 ^ 63) : (0 : Int64) ≤ Int64.ofNat n := by int64_omega
private example (m n : Nat) (h1 : m < n) (h2 : n < 2 ^ 63) :
    Int64.ofNat m < Int64.ofNat n := by int64_omega
private example (a : Int64) (h1 : (0 : Int64) ≤ a) (h2 : a < 10) : a ≤ 9 := by int64_omega
private example (a : Int64) (h : (-10 : Int64) < a) : (-11 : Int64) < a := by int64_omega
private example (z : Int) (h1 : -(2 ^ 63 : Int) ≤ z) (h2 : z < 2 ^ 63) (h3 : 0 ≤ z) :
    (0 : Int64) ≤ Int64.ofInt z := by int64_omega
private example (a b : Int64) (h1 : (0 : Int64) ≤ a) (h2 : a < 100)
    (h3 : (0 : Int64) ≤ b) (h4 : b < 100) : a + b < 200 := by int64_omega
private example (a b : Int64) (h1 : (0 : Int64) ≤ b) (h2 : b ≤ a) (h3 : a < 100) :
    (0 : Int64) ≤ a - b := by int64_omega

private def totalBalance (acctId : Int64) : QueryM LedgerDb Empty (Option Int64) := do
  return (← LedgerDb.accountsRef.get acctId).map (·.balance)

private example (acctId : Int64) (m : Moment) (db : LedgerDb) :
    (QueryM.ofTotal (E := String) (totalBalance acctId)).wp
      (fun bal? db' => db' = db ∧ bal? = (db.accounts.get acctId).map (·.balance)) m db := by
  unfold totalBalance
  db_wp

private example (acctId : Int64) (m : Moment) (db : LedgerDb) :
    (QueryM.ofTotal (E := String) (totalBalance acctId)).runQuery m db =
      .ok ((db.accounts.get acctId).map (·.balance)) := by
  rw [DbM.runQuery_ofTotal]
  simp [totalBalance, DbM.runQuery, DbM.bind_eq, DbM.run_bind, DbM.pure_eq, DbM.run,
    TableRef.get, TableRef.getOp, Except.map, Except.mapError]

theorem depositTxn_preserves (acctId amount : Int64) :
    DbM.Preserves (depositTxn acctId amount) NonNegBalances := by
  intro m db hinv
  unfold depositTxn
  split
  · db_wp; exact hinv
  · next hpos =>
    db_wp
    cases hget : db.accounts.get acctId with
    | none => db_wp; exact hinv
    | some acct =>
      db_wp
      refine ⟨fun _ => hinv, fun hno_ovf id k a hget' => ?_⟩
      by_cases hkeq : k = acct.id
      · subst hkeq
        rw [TableMap.get_upsert] at hget'
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget'
        subst hget'
        have hge := hinv acctId acct hget
        have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
        have hbal_le := acct.balance.toInt_lt
        rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      · rw [TableMap.get_upsert] at hget'
        simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget'
        exact hinv k a hget'

theorem ledgerHandler_preserves : CmdPreserves ledgerHandler.run NonNegBalances
  | _, .deposit acctId amount => depositTxn_preserves acctId amount
  | _, .getBalance acctId => by
    intro m db hinv
    dsimp only [ledgerHandler]
    db_wp
    exact QueryM.preserves_all (readBalance acctId) NonNegBalances m db hinv

/-- Total commit-existence proof: `depositTxn` always commits (never aborts). -/
theorem depositTxn_commits (acctId amount : Int64) (db : LedgerDb) (m : Moment) :
    (depositTxn acctId amount).commits m db := by
  unfold depositTxn
  split
  · db_wp
  · db_wp
    cases db.accounts.get acctId with
    | none => db_wp
    | some acct => db_wp

/-! ## `db_wp` reads a schema's tables as fields of the database -/

/-- A read then a write through a generated `TableRef` leave a goal about `db.accounts`, the row's
key read through the generated `keyOf_eq`. -/
example (db : LedgerDb) (m : Moment) (a : Account) :
    (do let _ ← LedgerDb.accountsRef.get a.id; LedgerDb.accountsRef.upsert a :
      TxnM LedgerDb String Bool).wp (fun _ db' => db'.accounts.get a.id = some a) m db := by
  db_wp
  guard_target = (db.accounts.upsert a.id a).get a.id = some a
  simp

example (db : LedgerDb) (m : TableMap Int64 Account) :
    LedgerDb.accountsRef.getMap (LedgerDb.accountsRef.setMap db m) = m := by
  simp only [tableRefGetMap, tableRefSetMap]

/-- `db_wp` reads a row's key through its table's codec and the codec's `keyOf_eq`. -/
example (a : Account) : LedgerDb.accountsRef.codec.keyOf a = a.id := by
  simp only [tableCodecKeyOf]

/-- A codec that is a variable is left as it is. -/
example (c : TableCodec Int64 Account) (a : Account) (P : Int64 → Prop) (h : P (c.keyOf a)) :
    P (c.keyOf a) := by
  fail_if_success simp only [tableCodecKeyOf]
  exact h

/-- A codec behind a plain definition, with no `keyOf_eq` of its own, is not unfolded. -/
def hiddenAccounts : TableCodec Int64 Account := accounts

example (a : Account) (P : Int64 → Prop) (h : P (hiddenAccounts.keyOf a)) : P (hiddenAccounts.keyOf a) := by
  fail_if_success simp only [tableCodecKeyOf]
  exact h

/-- A `keyOf_eq` that is not about the codec's `keyOf` is not read: here it states another
column, which a rewrite would put where the key is. -/
def oddAccounts : TableCodec Int64 Account := accounts

theorem oddAccounts.keyOf_eq (a : Account) : a.balance = a.balance := rfl

example (a : Account) (P : Int64 → Prop) (h : P (oddAccounts.keyOf a)) : P (oddAccounts.keyOf a) := by
  fail_if_success simp only [tableCodecKeyOf]
  exact h

/-- A `TableRef` that is a variable is left as it is. -/
example (t : TableRef LedgerDb Int64 Account) (db : LedgerDb) (h : t.getMap db = db.accounts) :
    t.getMap db = db.accounts := by
  fail_if_success simp only [tableRefGetMap]
  exact h

/-! ## Generated table independence (`TableRef.Disjoint`) & `DbM.wp_frame` -/

/-- `lanes_data schema` generates pairwise independence lemmas and `TableRef.Disjoint` instances. -/
example (db : LedgerDb) (m : TableMap Int64 Account) :
    LedgerDb.entriesRef.getMap (LedgerDb.accountsRef.setMap db m) = LedgerDb.entriesRef.getMap db := by
  simp

example : TableRef.Disjoint LedgerDb.accountsRef LedgerDb.entriesRef := inferInstance

example : TableRef.Disjoint LedgerDb.entriesRef LedgerDb.accountsRef := inferInstance

/-- `db_frame` simplifies concrete schema lens updates and abstract disjoint lenses alike. -/
example {Db K₁ V₁ K₂ V₂ : Type} [DbState Db] (r₁ : TableRef Db K₁ V₁) (r₂ : TableRef Db K₂ V₂)
    [TableRef.Disjoint r₁ r₂] (db : Db) (m : TableMap K₂ V₂) :
    r₁.getMap (r₂.setMap db m) = r₁.getMap db := by
  db_frame

/-- `DbM.wp_preserves_disjoint_one` proves a single-table write leaves every disjoint table as it
was, using the auto-generated `TableRef.Disjoint` instance. -/
example (db : LedgerDb) (m : Moment) (a : Account) :
    (LedgerDb.accountsRef.upsert (E := String) a).wp
      (fun _ db' => db'.entries = db.entries) m db :=
  DbM.wp_preserves_disjoint_one LedgerDb.entriesRef
    (TableRef.writesOnly_upsert LedgerDb.accountsRef a) m db

/-- `DbM.wp_frame` composes across multi-step transactions writing through a list of handles. -/
example {Db K₁ V₁ K₂ V₂ : Type} [DbState Db] [BEq K₁] [LawfulBEq K₁]
    (r₁ : TableRef Db K₁ V₁) (r₂ : TableRef Db K₂ V₂) [TableRef.Disjoint r₂ r₁]
    (v : V₁) (k : K₁) (m : Moment) (db : Db) :
    (do let _ ← r₁.upsert (E := String) v; r₁.delete_ k).wp
      (fun _ db' => r₂.getMap db' = r₂.getMap db) m db := by
  have hw : (do let _ ← r₁.upsert (E := String) v; r₁.delete_ k).WritesOnly [⟨r₁⟩] :=
    DbM.writesOnly_bind (TableRef.writesOnly_upsert r₁ v) fun _ => TableRef.writesOnly_delete_ r₁ k
  exact DbM.wp_preserves_disjoint_one r₂ hw m db

/-! ## Mixed logged + `unlogged` `Semantics.invariant_sql` crash soundness -/

lanes_data structure DurableCount where
  id : Int64
  total : Int64
  deriving DecidableEq, Repr, Hashable
  table durable_counts key id

lanes_data structure UnloggedSlot where
  id : Int64
  hits : Int64
  deriving DecidableEq, Repr, Hashable
  unlogged table unlogged_slots key id

lanes_data schema MixedCrashDb where
  counts : durable_counts
  slots : unlogged_slots

inductive MixedCrashCmd : Type → Type where
  | setZero (id : Int64) : MixedCrashCmd Unit
  | recordHit (id : Int64) : MixedCrashCmd Unit

def mixedCrashHandler : CmdHandler MixedCrashDb String MixedCrashCmd where
  run
    | .setZero id => MixedCrashDb.countsRef.upsert_ { id, total := 0 }
    | .recordHit id => MixedCrashDb.slotsRef.upsert_ { id, hits := 1 }

def LoggedNonNeg (s : MixedCrashDb) : Prop :=
  s.counts.Every fun r => 0 ≤ r.total.toInt

def UnloggedBounded (s : MixedCrashDb) : Prop :=
  s.slots.Every fun r => r.hits.toInt ≤ 100

theorem mixedCrashHandler_preserves_logged :
    CmdPreserves mixedCrashHandler.run LoggedNonNeg
  | _, .setZero id => by
    intro m db hinv
    dsimp only [mixedCrashHandler]
    unfold LoggedNonNeg
    db_wp
    exact TableMap.every_upsert hinv (by dsimp; decide)
  | _, .recordHit id => by
    intro m db hinv
    dsimp only [mixedCrashHandler]
    unfold LoggedNonNeg
    db_wp
    exact hinv

theorem mixedCrashHandler_preserves_unlogged :
    CmdPreserves mixedCrashHandler.run UnloggedBounded
  | _, .setZero id => by
    intro m db hinv
    dsimp only [mixedCrashHandler]
    unfold UnloggedBounded
    db_wp
    exact hinv
  | _, .recordHit id => by
    intro m db hinv
    dsimp only [mixedCrashHandler]
    unfold UnloggedBounded
    db_wp
    exact TableMap.every_upsert hinv (by dsimp; decide)

theorem mixedCrash_logged_invariant_sql :
    (Semantics.sqlSpec mixedCrashHandler (Lanes.Db.Sql.State.empty MixedCrashDb.schema)).Invariant
      (fun w => ∃ s : MixedCrashDb, DbState.Stores w.db s ∧ LoggedNonNeg s) :=
  Semantics.invariant_sql MixedCrashDb.stores_empty (TableMap.every_empty _)
    mixedCrashHandler_preserves_logged

theorem mixedCrash_unlogged_invariant_sql :
    (Semantics.sqlSpec mixedCrashHandler (Lanes.Db.Sql.State.empty MixedCrashDb.schema)).Invariant
      (fun w => ∃ s : MixedCrashDb, DbState.Stores w.db s ∧ UnloggedBounded s) :=
  Semantics.invariant_sql MixedCrashDb.stores_empty (TableMap.every_empty _)
    mixedCrashHandler_preserves_unlogged
    (fun _ _ => TableMap.every_empty _)

/-! ## Executable checks -/

def sampleMap : TableMap Int64 Account :=
  TableMap.ofList
    [ (1, { id := 1, name := "Alice", balance := 100, tag := some "vip" }),
      (2, { id := 2, name := "Bob", balance := 250, tag := none }),
      (3, { id := 3, name := "alicia", balance := 50, tag := some "vip" }),
      (4, { id := 4, name := "Cara", balance := 400, tag := some "std" }) ]

def testTableMap : Bool :=
  let m := sampleMap
  let nulls := m.countWhere (fun a => a.tag.isNone)
  let nonNulls := m.countWhere (fun a => a.tag.isSome)
  let likes := m.countWhere (fun a => sqlLike a.name "Ali%")
  let ilikes := m.countWhere (fun a => sqlILike a.name "ali%")
  let nes := m.countWhere (fun a => a.name != "Bob")
  let anys := m.countWhere (fun a => ([1, 3] : List Int64).contains a.id)
  let total := m.sumWhere (fun _ => true) (·.balance)
  let minBal := m.minWhere (fun _ => true) (·.balance)
  let maxBal := m.maxWhere (fun _ => true) (·.balance)
  let avgBal := m.avgWhere (fun _ => true) (·.balance)
  let ordered := m.scanInOrder (fun _ => true) (fun a b => a.balance ≤ b.balance) 2
  let keyset := m.scanKeyset (fun _ => true) (fun a b => a.balance ≤ b.balance) (some (100 : Int64))
    (fun c a => c < a.balance) 2
  let locked := m.scanInOrder (fun a => a.id != 1 && a.id != 3) (fun a b => a.id ≤ b.id) 2
  let (updRet, m1) := m.updateReturning 2 (fun a => { a with balance := a.balance + 10 })
  let (delRet, m2) := m1.deleteReturning 3
  let (uwRows, m3) := m2.updateWhere (fun a => a.tag == some "vip") (fun a => { a with balance := a.balance + 1 })
  let (dwRows, m4) := m3.deleteWhere (fun a => a.balance.toInt < 150)
  nulls == 1 && nonNulls == 3 && likes == 1 && ilikes == 2 && nes == 3 && anys == 2
    && total == 800 && minBal == some 50 && maxBal == some 400 && avgBal == some (800, 4)
    && ordered.map (·.id) == [3, 1]
    && keyset.map (·.id) == [2, 4]
    && locked.map (·.id) == [2, 4]
    && updRet.map (·.balance) == some 260
    && delRet.map (·.name) == some "alicia"
    && uwRows.length == 1 && dwRows.length == 1 && m4.size == 2

def testDbMAndSchema : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let m : Moment := { now_ms := 12345, seed := 7 }
  let ids : Nat → Int64 := fun i => Int64.ofNat (1000 + i)
  let txn := depositTxn 1 50
  let r1 := txn.run m ids 0 init
  let bothOk :=
    match r1 with
    | .ok (true, db1, 1) =>
      (db1.accounts.get 1).map (·.balance) == some 150
        && (db1.entries.get 1000).map (·.createdAt) == some 12345
    | _ => false
  let q := readBalance 1
  let qOk := match q.runQuery m init with
    | .ok (some 100) => true
    | _ => false
  let schemaOk := LedgerDb.schema.map (·.name) == ["accounts", "entries"]
    && (LedgerDb.postgresDdl.splitOn "CREATE TABLE").length > 2
    && (LedgerDb.sqliteDdl.splitOn "CREATE TABLE").length > 2
  bothOk && qOk && schemaOk

def testRichSqlOp : Bool :=
  let t : Table := accounts.table
  let rows : List Row :=
    [ [.int 1, .text "Alice", .int 100, .text "vip"],
      [.int 2, .text "Bob", .int 250, .null],
      [.int 3, .text "alicia", .int 50, .text "vip"] ]
  let db : Sql.State := { tables := [(t.name, rows)] }
  let scanNull : Sql.Scan := { table := t, where_ := .atom 3 .isNull, limit := 10 }
  let scanILike : Sql.Scan :=
    { table := t, where_ := .atom 1 (.ilike "ali%"), orderBy := [{ column := 2, order := .asc }], limit := 10 }
  let scanAny : Sql.Scan :=
    { table := t, where_ := .atom 0 (.anyOf [.int 1, .int 3]), orderBy := [{ column := 2, order := .desc }], limit := 10 }
  let scanKeyset : Sql.Scan :=
    { table := t, orderBy := [{ column := 2 }], keyset := some { columns := [2], values := [.int 50] }, limit := 10 }
  let updRet : Sql.Op := .updateWhere t [(2, .int 300)] true (.atom 3 .isNull)
  let delRet : Sql.Op := .delete t [.int 3] true
  let sumScan : Sql.Scan := { table := t, where_ := .atom 3 .isNotNull, limit := 10 }
  let sumOp : Sql.Op := .aggregate sumScan .sum 2
  let nullIdxValid := t.valid
  let uniqueNullTable : Table :=
    { name := "bad_u", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "opt", ty := .text, nullable := true }],
      indexes := [{ name := "u_opt", columns := [1], unique := true }] }
  let rNull := (Sql.Op.scan scanNull).apply db
  let rILike := (Sql.Op.scan scanILike).apply db
  let rAny := (Sql.Op.scan scanAny).apply db
  let rKeyset := (Sql.Op.scan scanKeyset).apply db
  let rUpd := updRet.apply db
  let rDel := delRet.apply db
  let rSum := sumOp.apply db
  nullIdxValid && !uniqueNullTable.valid
    && (match rNull with | .ok (rs, _) => rs.length == 1 | _ => false)
    && (match rILike with | .ok (rs, _) => rs.map (·[0]?) == [some (.int 3), some (.int 1)] | _ => false)
    && (match rAny with | .ok (rs, _) => rs.map (·[0]?) == [some (.int 1), some (.int 3)] | _ => false)
    && (match rKeyset with | .ok (rs, _) => rs.map (·[0]?) == [some (.int 1), some (.int 2)] | _ => false)
    && (match rUpd with | .ok (rs, db') => rs.length == 1 && (db'.rows t.name).any (·[2]? == some (.int 300)) | _ => false)
    && (match rDel with | .ok (some _, db') => (db'.rows t.name).length == 2 | _ => false)
    && (match rSum with | .ok (.sum 150, _) => true | _ => false)

def emailQueue : Jobs.Queue (LanesTests.Standalone.JobsDb "email_jobs") (String × Int64) :=
  { ref := LanesTests.Standalone.jobsRef "email_jobs", payload := Jobs.Payload.json }

def testJobsHardening : Bool :=
  let db0 : LanesTests.Standalone.JobsDb "email_jobs" := ∅
  let runJ {α : Type} (t : TxnM (LanesTests.Standalone.JobsDb "email_jobs") String α) (db : LanesTests.Standalone.JobsDb "email_jobs") :=
    t.run {} (fun _ => 0) 0 db
  -- 1. LawfulJson payload round-trip directly in Lanes.Db.Jobs
  let jobWork : String × Int64 := ("u@example.com", 42)
  let jsonRt := emailQueue.payload.decode (emailQueue.payload.encode jobWork) == some jobWork
  -- 2. Enqueue headroom: reject row with < 800 bytes headroom below Table.rowBytes_max
  let huge := String.ofList (List.replicate (Table.rowBytes_max - 500) 'a')
  let enq (spec : Jobs.EnqueueSpec (String × Int64)) (db : LanesTests.Standalone.JobsDb "email_jobs") :=
    (emailQueue.enqueueWithId spec id).run {} (fun _ => 0) 0 db
  let tooBig := enq { id := 1, key := "big", work := (huge, 1), due_ms := 0 } db0
  let fitsOk := enq { id := 2, key := "small", work := jobWork, due_ms := 0 } db0
  let headroomOk := (tooBig matches .error .noHeadroom)
    && (match fitsOk with | .ok (.added 2, _, _) => true | _ => false)
  -- An id held under another key is told apart from a row too large, and a key held is neither
  let idTakenOk := match fitsOk with
    | .ok (_, db1, _) =>
      (enq { id := 2, key := "other", work := jobWork, due_ms := 0 } db1 matches .error .idTaken)
        && (enq { id := 9, key := "small", work := jobWork, due_ms := 0 } db1 matches .ok (.already 2, _, _))
    | .error _ => false
  let padded (n : Nat) : String × Int64 := (String.ofList (List.replicate n 'a'), 1)
  let rowBytes (n : Nat) := emailQueue.table.rowBytes (Jobs.JobRow.toRow (emailQueue.encodeJobRow
    { id := 3, key := "edge", work := padded n, due_ms := 0, status := .pending, attempts := 0,
      lease := 0 }))
  let rowBytes_max := Table.rowBytes_max - 800
  let pad := rowBytes_max - rowBytes 0
  let edge (n : Nat) := enq { id := 3, key := "edge", work := padded n, due_ms := 0 } db0
  let headroomEdge := rowBytes pad == rowBytes_max
    && (match edge pad with | .ok (.added 3, _, _) => true | _ => false)
    && (edge (pad + 1) matches .error .noHeadroom)
  -- 3. attempts_max := 0 normalized to 1
  let cfgZero : Jobs.Config := { attempts_max := 0, lease_ms := 1000 }
  let jFresh : Jobs.Job (String × Int64) :=
    { id := 2, key := "small", work := jobWork, due_ms := 0, status := .pending, attempts := 0, lease := 0 }
  let zeroAttemptsOk := !cfgZero.spent jFresh && cfgZero.spent { jFresh with attempts := 1 }
  -- 4. Signed Int64 wraparound clamped to Int64.maxValue
  let nearMax : Int64 := Int64.maxValue - 10
  let clampedAdd := Jobs.Config.addMsSat nearMax 100 == Int64.maxValue
  let clampedLease := Jobs.Config.clampMs (2 ^ 65) == Int64.maxValue
  let periodicSafe := (cfgZero.finished nearMax { jFresh with every_ms := 1000 } .ok).due_ms == Int64.maxValue
  -- 5. Poison-pill dead-lettering in claim (never aborts!)
  let corruptRow : Jobs.JobRow :=
    { id := 99, key := "bad", work := "{not-json", due_ms := 0,
      status := Jobs.Status.pending.code, attempts := 0, lease := 0,
      every_ms := 0, note := "", created_at_ms := 0, runs := 0 }
  let dbPoison : LanesTests.Standalone.JobsDb "email_jobs" := { jobs := TableMap.empty.upsert 99 corruptRow }
  let poisonOk := match runJ (emailQueue.claim {} (fun _ => Pure.pure ()) 99 10) dbPoison with
    | .ok (none, db', _) =>
      match db'.jobs.get 99 with
      | some r => r.status == Jobs.Status.failed.code && r.note == "unreadable job payload"
      | none => false
    | _ => false
  -- 6. finishWith on an unreadable row records nothing, and the next job's finish still counts
  let validJob : Jobs.Job (String × Int64) := { jFresh with id := 10, lease := 1 }
  let dbBatch : LanesTests.Standalone.JobsDb "email_jobs" :=
    { jobs := (TableMap.empty.upsert 10 (emailQueue.encodeJobRow validJob)).upsert 99 corruptRow }
  let isolateOk := match runJ (do
      let bad ← emailQueue.finishWith {} (fun _ => Pure.pure ()) 99 0 50 .ok
      let good ← emailQueue.finishWith {} (fun _ => Pure.pure ()) 10 1 50 .ok
      return [bad, good]) dbBatch with
    | .ok ([false, true], db', _) =>
      match (db'.jobs.entries.map (·.2)).filterMap emailQueue.decodeJobRow with
      | [j'] => j'.id == 10 && j'.status == .done
      | _ => false
    | _ => false
  -- 7. pruneTerminalBefore deletes old terminal jobs and keeps pending jobs
  let oldDone : Jobs.Job (String × Int64) := { jFresh with id := 20, key := "k20", due_ms := 10, status := .done }
  let oldFail : Jobs.Job (String × Int64) := { jFresh with id := 21, key := "k21", due_ms := 20, status := .failed }
  let oldPend : Jobs.Job (String × Int64) := { jFresh with id := 22, key := "k22", due_ms := 5, status := .pending }
  let newDone : Jobs.Job (String × Int64) := { jFresh with id := 23, key := "k23", due_ms := 100, status := .done }
  let dbPrune : LanesTests.Standalone.JobsDb "email_jobs" :=
    { jobs := [oldDone, oldFail, oldPend, newDone].foldl
        (fun m j => m.upsert j.id (emailQueue.encodeJobRow j)) TableMap.empty }
  let pruneJobsOk := match runJ (emailQueue.pruneTerminalBefore 50) dbPrune with
    | .ok (2, db', _) =>
      let ids := ((db'.jobs.entries.map (·.2)).filterMap emailQueue.decodeJobRow).map (·.id)
      ids.contains 22 && ids.contains 23 && !ids.contains 20 && !ids.contains 21
    | _ => false
  jsonRt && headroomOk && idTakenOk && headroomEdge && zeroAttemptsOk && clampedAdd && clampedLease
    && periodicSafe && poisonOk && isolateOk && pruneJobsOk

def testOncePrune : Bool :=
  let ref : TableRef (TableMap String IdempotencyKeys.Entry) String IdempotencyKeys.Entry := {
    codec := IdempotencyKeys.Entry.tableCodec "idem_keys"
    getMap := id
    setMap := fun _ m => m
    get_set _ _ := rfl
    set_get _ := rfl
    set_set _ _ _ := rfl
    stores_get _ _ h := h.elim
    stores_set _ _ _ _ h _ _ _ := h.elim }
  let keys : IdempotencyKeys (TableMap String IdempotencyKeys.Entry) String := { ref, payload := Jobs.Payload.text }
  let entries : List IdempotencyKeys.Entry :=
    [ { key := "old1", requestHash := "h1", answer := "a", created_at_ms := 10 },
      { key := "old2", requestHash := "h2", answer := "b", created_at_ms := 49 },
      { key := "at_cut", requestHash := "h3", answer := "c", created_at_ms := 50 },
      { key := "fresh", requestHash := "h4", answer := "d", created_at_ms := 90 } ]
  let db1 : TableMap String IdempotencyKeys.Entry :=
    entries.foldl (fun m e => m.upsert e.key e) TableMap.empty
  let prunedOk := match (keys.pruneBefore (E := String) 50).run {} (fun _ => 0) 0 db1 with
    | .ok (2, db', _) =>
      let rem := (db'.entries.map fun e => e.2.key).mergeSort (· ≤ ·)
      rem == ["at_cut", "fresh"]
    | _ => false
  prunedOk

structure AccountCursor where
  balance : Int64
  id : Int64
  deriving DecidableEq, Repr

def sqlParityReadTxn : QueryM LedgerDb String (Option Account × Bool × List Account × Nat × Bool ×
    List Account × List Account × Int64 × Option Int64 × Option Int64 × Option (Int64 × Nat)) := do
  let a := LedgerDb.accountsRef
  let g1 ← a.get 1
  let c2 ← a.contains 2
  let many ← a.getMany [1, 3, 99]
  let wVipOrNull := accounts.col.tag.eqSome "vip" |>.or accounts.col.tag.isNull
  let wFiltered := wVipOrNull.and (accounts.col.balance.ge 50)
  let cnt ← a.countWhere wFiltered
  let ex ← a.existsWhere ((accounts.col.name.ilike "ali%").and (accounts.col.balance.lt 200))
  let keysetOrd := KeysetOrder.of2 accounts.col.balance accounts.col.id .asc
    (·.balance) (·.id) AccountCursor.mk
  let scanned ← a.scanWhere (accounts.col.tag.isNotNull.and (accounts.col.name.ne "Cara")) keysetOrd.toOrderBy 10
  let paged ← a.scanKeyset WhereClause.true_ keysetOrd (.after { balance := 50, id := 3 }) 2
  let tot ← a.sumWhere (accounts.col.id.anyOf [1, 2, 4]) accounts.col.balance
  let mn ← a.minWhere accounts.col.tag.isNotNull accounts.col.balance
  let mx ← a.maxWhere (WhereClause.not accounts.col.tag.isNull) accounts.col.balance
  let av ← a.avgWhere (accounts.col.name.like "A%") accounts.col.balance
  return (g1, c2, many, cnt, ex, scanned, paged, tot, mn, mx, av)

def sqlParityWriteTxn : TxnM LedgerDb String (Bool × Bool × Option Account × Option Account ×
    List Account × Nat × Option Account × Nat × List Account) := do
  let a := LedgerDb.accountsRef
  let okDep ← depositTxn 1 50
  let insNew ← a.insert { id := 5, name := "Dan", balance := 75, tag := some "new" }
  let insDup ← a.insert { id := 5, name := "Dup", balance := 999, tag := none }
  let repRet ← a.replaceReturning { id := 5, name := "Daniel", balance := 80, tag := some "new" }
  let patRet ← a.patchReturning 2
    (accounts.col.balance.setCol 260 ++ accounts.col.tag.setCol (some "upgraded"))
  let _ ← a.modify 3 fun x => { x with balance := x.balance + 25 }
  let updRet ← a.updateWhere (accounts.col.tag.eqSome "vip") (accounts.col.tag.setCol (some "gold"))
  let delRet ← a.deleteReturning 4
  let locked ← a.scanWhere (accounts.col.balance.gt 70) accounts.col.id.asc 2
  let delCnt ← a.deleteWhereCount (accounts.col.balance.le 75)
  return (okDep && insNew && !insDup, locked.length == 2, repRet, patRet, updRet, delCnt, delRet,
    locked.length, locked)

def sameRowSet (a b : List Row) : Bool :=
  a.length == b.length && a.all (b.contains ·) && b.all (a.contains ·)

def testRefused : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let rawInit : Sql.State := LedgerDb.toSqlState init
  let m : Moment := {}
  let ids : Nat → Int64 := fun i => Int64.ofNat i
  let zeroByte : TxnM LedgerDb String Bool :=
    LedgerDb.accountsRef.insert { id := 90, name := "a\x00b", balance := 0 }
  let keys (n : Nat) : TxnM LedgerDb String (List Account) :=
    LedgerDb.accountsRef.getMany ((List.range n).map Int64.ofNat)
  let abortsFirst : TxnM LedgerDb String Bool := do
    let (_ : Unit) ← DbM.abort "stop"
    zeroByte
  let sqlRefuses {α : Type} : Except (SqlError String) α → Bool
    | .error (.sql _) => true
    | _ => false
  zeroByte.refused m ids 0 init && sqlRefuses (zeroByte.runViaSql m ids 0 rawInit)
    && (zeroByte.run m ids 0 init).toOption.isSome
    && (keys (Scan.in_max + 1)).refused m ids 0 init
    && sqlRefuses ((keys (Scan.in_max + 1)).runViaSql m ids 0 rawInit)
    && !(keys Scan.in_max).refused m ids 0 init
    && ((keys Scan.in_max).runViaSql m ids 0 rawInit).toOption.map (·.1.length) == some 4
    && !abortsFirst.refused m ids 0 init
    && (match abortsFirst.runViaSql m ids 0 rawInit with
        | .error (.aborted "stop") => true
        | _ => false)

def testSumOverflow : Bool :=
  let m : Moment := {}
  let ids : Nat → Int64 := fun _ => 0
  let row (i b : Int64) : Account := { id := i, name := s!"n{i}", balance := b }
  let db (bs : List Int64) : LedgerDb :=
    { accounts := (bs.zipIdx.map fun (b, i) => row (Int64.ofNat i) b).foldl (fun t a => t.upsert a.id a) {}
      entries := {} }
  let a := LedgerDb.accountsRef
  let sum : QueryM LedgerDb String Int64 := a.sumWhere .true_ accounts.col.balance
  let avg : QueryM LedgerDb String (Option (Int64 × Nat)) := a.avgWhere .true_ accounts.col.balance
  let answers {α : Type} [DecidableEq α] (q : QueryM LedgerDb String α) (bs : List Int64) (v : α) : Bool :=
    !q.refused m ids 0 (db bs) && (match q.runQuery m (db bs) with | .ok x => x = v | _ => false)
      && (match q.runQueryViaSql m (LedgerDb.toSqlState (db bs)) with | .ok x => x = v | _ => false)
  let refuses {α : Type} (q : QueryM LedgerDb String α) (bs : List Int64) : Bool :=
    q.refused m ids 0 (db bs) && (match q.runQueryViaSql m (LedgerDb.toSqlState (db bs)) with
      | .error (.sql _) => true
      | _ => false)
  answers sum [Int64.maxValue - 1, 1] Int64.maxValue
    && refuses sum [Int64.maxValue, 1]
    && answers sum [Int64.minValue + 1, -1] Int64.minValue
    && refuses sum [Int64.minValue, -1]
    && answers sum [Int64.maxValue, 1, -1] Int64.maxValue
    && answers sum [] 0
    && answers avg [Int64.maxValue - 1, 1] (some (Int64.maxValue, 2))
    && refuses avg [Int64.maxValue, 1]
    && answers avg [] none

def testRunViaSqlParity : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let rawInit : Sql.State := LedgerDb.toSqlState init
  let m : Moment := { now_ms := 12345, seed := 7 }
  let ids : Nat → Int64 := fun i => Int64.ofNat (2000 + i)
  let rReadPure := sqlParityReadTxn.runQuery m init
  let rReadSql := sqlParityReadTxn.runQueryViaSql m rawInit
  let readParity := match rReadPure, rReadSql with
    | .ok (g1, c2, many, cnt, ex, sc, pg, tot, mn, mx, av),
      .ok (g1', c2', many', cnt', ex', sc', pg', tot', mn', mx', av') =>
      g1 == g1' && c2 == c2'
        && sameRowSet (many.map accounts.toRow) (many'.map accounts.toRow)
        && cnt == cnt' && ex == ex'
        && sc == sc' && pg == pg'
        && tot == tot' && mn == mn' && mx == mx' && av == av'
        && cnt == 3 && ex == true && sc.map (·.id) == [3, 1] && pg.map (·.id) == [1, 2]
        && tot == 750 && mn == some 50 && mx == some 400 && av == some (100, 1)
    | _, _ => false
  let rWritePure := sqlParityWriteTxn.run m ids 0 init
  let rWriteSql := sqlParityWriteTxn.runViaSql m ids 0 rawInit
  let writeParity := match rWritePure, rWriteSql with
    | .ok ((okFlags, lockOk, repRet, patRet, updRet, delCnt, delRet, lockLen, locked), dbP, iP),
      .ok ((okFlags', lockOk', repRet', patRet', updRet', delCnt', delRet', lockLen', locked'), rawS, iS) =>
      let rawP := LedgerDb.toSqlState dbP
      okFlags == okFlags' && okFlags == true
        && lockOk == lockOk' && lockOk == true
        && repRet == repRet' && patRet == patRet'
        && sameRowSet (updRet.map accounts.toRow) (updRet'.map accounts.toRow)
        && delCnt == delCnt' && delCnt == 1
        && delRet == delRet' && lockLen == lockLen' && locked == locked'
        && iP == iS && iP == 1
        && sameRowSet (rawP.rows "accounts") (rawS.rows "accounts")
        && sameRowSet (rawP.rows "entries") (rawS.rows "entries")
    | _, _ => false
  readParity && writeParity

def testCallFlow : Bool :=
  let cfg : CallFlow.Config := {
    attempts_max := 3, backoff_ms := 10, backoff_max_ms := 25, deadline_ms := some 100 }
  let s0 : CallFlow.RetryState := { started_ms := 1000 }
  let d1 := CallFlow.decide cfg s0 1005 0 (.conflict : Attempt String Nat)
  let ok1 := match d1 with
    | .retry w s1 => w == 5 && s1.attempt == 1
    | .done _ => false
  let s1 : CallFlow.RetryState := { started_ms := 1000, attempt := 1 }
  let d2 := CallFlow.decide cfg s1 1020 3 (.dropped : Attempt String Nat)
  let ok2 := match d2 with
    | .retry w s2 => w ≤ cfg.backoff_max_ms && w == 13 && s2.attempt == 2
    | .done _ => false
  -- At the attempts_max bound: 3rd attempt (attempt := 2) ends instead of retrying.
  let sAtBound : CallFlow.RetryState := { started_ms := 1000, attempt := cfg.attempts_max - 1 }
  let dBound := CallFlow.decide cfg sAtBound 1030 0 (.conflict : Attempt String Nat)
  let okBound := match dBound with
    | .done (.failed .conflict) => true
    | _ => false
  -- Exponential wait past backoff_max_ms is clamped to backoff_max_ms.
  let bigCfg : CallFlow.Config := { attempts_max := 10, backoff_ms := 20, backoff_max_ms := 30 }
  let dCap := CallFlow.decide bigCfg { started_ms := 0, attempt := 5 } 0 15 (.conflict : Attempt String Nat)
  let okCap := match dCap with
    | .retry w _ => w == bigCfg.backoff_max_ms
    | .done _ => false
  -- Deadline expiry stops retrying even with attempts remaining.
  let dExp := CallFlow.decide cfg s0 1100 0 (.conflict : Attempt String Nat)
  let okExp := match dExp with
    | .done (.failed .conflict) => true
    | _ => false
  -- Committed and unknown never retry.
  let okDone :=
    (CallFlow.decide (E := String) cfg s0 1000 0 (.committed 7) == .done (.ok 7))
      && (CallFlow.decide cfg s0 1000 0 (.unknown : Attempt String Nat) == .done (.unknown Outcome.lostCommit))
  -- Lazy retry-memoized freshId: record once, replay same id on retry.
  let sRec := CallFlow.recordId s0 42
  let sRec2 := CallFlow.recordId sRec 43
  let okMemo := (CallFlow.takeId s0 0 == none) && (CallFlow.takeId sRec 0 == some 42)
    && (CallFlow.takeId sRec 1 == none) && (CallFlow.takeId sRec2 0 == some 42)
    && (CallFlow.takeId sRec2 1 == some 43)
  let okSqlState := CallFlow.isSerializationFailure "40001"
    && CallFlow.isSerializationFailure "40P01" && !CallFlow.isSerializationFailure "23505"
  let okClamp := CallFlow.clampUInt32 50 == 50 && CallFlow.clampUInt32 (2 ^ 40) == 4294967295
  let defaultBounds := ({} : CallFlow.Config).attempts_max == 5
    && ({} : CallFlow.Config).backoff_max_ms == 200
  ok1 && ok2 && okBound && okCap && okExp && okDone && okMemo && okSqlState && okClamp && defaultBounds

/-! ## Typed abort `E` (`TxnM`, `wpResult`, `mapError`, `Runner`) -/

inductive TransferErr where
  | missingAccount (id : Int64)
  | insufficientFunds (have_ need : Int64)
  deriving DecidableEq, Repr

def withdrawTxn (acctId amount : Int64) : TxnM LedgerDb TransferErr Int64 := do
  match ← LedgerDb.accountsRef.get acctId with
  | none => DbM.abort (.missingAccount acctId)
  | some acct =>
    let _ ← LedgerDb.accountsRef.patch acctId (accounts.col.balance.setCol (acct.balance - amount))
    if acct.balance.toInt < amount.toInt then
      DbM.abort (.insufficientFunds acct.balance amount)
    return acct.balance - amount

theorem withdrawTxn_wpResult (acctId amount : Int64) (m : Moment) (db : LedgerDb) :
    (withdrawTxn acctId amount).wpResult
      (fun bal db' => (db'.accounts.get acctId).map (·.balance) = some bal)
      (fun err => err = .missingAccount acctId ∨ ∃ a, db.accounts.get acctId = some a ∧ err = .insufficientFunds a.balance amount)
      m db := by
  unfold withdrawTxn
  db_wp
  cases hget : db.accounts.get acctId with
  | none =>
    db_wp
    exact Or.inl trivial
  | some acct =>
    db_wp
    refine ⟨fun _ => Or.inr ⟨acct, rfl, rfl⟩, fun _ => ?_⟩
    simp only [TableMap.get_updateReturning_snd, hget, beq_self_eq_true, ↓reduceIte, Option.map_some]
    rfl

def testTypedAbort : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let m : Moment := { now_ms := 100, seed := 1 }
  let h0 : Memory.Held := { state := { db := LedgerDb.toSqlState init, next := 0 } }
  let (out1, cs1, h1) := h0.txn true m (withdrawTxn 1 500)
  let (out2, cs2, h2) := h1.txn true m (withdrawTxn 999 10)
  let (out3, cs3, h3) := h2.txn true m (withdrawTxn 1 40)
  let (out4, _, _) := h3.txn true m (withdrawTxn 1 10)
  let mapped := ((withdrawTxn 1 500).mapError (fun e => s!"err:{reprStr e}")).run m (fun _ => 0) 0 init
  (match out1 with | .aborted (.insufficientFunds 100 500) => true | _ => false)
    && cs1.isEmpty && h1.state.db.tables == h0.state.db.tables && h1.state.next == 0
    && (match out2 with | .aborted (.missingAccount 999) => true | _ => false)
    && cs2.isEmpty && h2.state.db.tables == h0.state.db.tables
    && (match out3 with | .committed 60 => true | _ => false)
    && !cs3.isEmpty && h3.state.db.tables != h0.state.db.tables
    && (match out4 with | .committed 50 => true | _ => false)
    && (match mapped with | .error s => s.contains "insufficientFunds" | .ok _ => false)

/-! ## Unique secondary-index parity (`DbM.run` ≡ `DbM.runViaSql`), ReDoS-free `LIKE`, nullable keyset, `anyOf` cap -/

lanes_data structure UniqUser where
  id : Int64
  email : String
  role : String
  deriving DecidableEq, Repr
  table uniq_users key id
    unique index byEmail on email

lanes_data schema UniqDb where
  users : uniq_users

def uniqClashTxn : TxnM UniqDb String (Bool × Bool × Bool × Bool × Option UniqUser × Bool × Option UniqUser × List UniqUser × Nat) := do
  let u := UniqDb.usersRef
  let i1 ← u.insert { id := 1, email := "a@x", role := "user" }
  let i2 ← u.insert { id := 2, email := "b@x", role := "user" }
  let iClash ← u.insert { id := 3, email := "a@x", role := "user" }
  let upClash ← u.upsert { id := 2, email := "a@x", role := "admin" }
  let repClash ← u.replaceReturning { id := 2, email := "a@x", role := "admin" }
  let patClash ← u.patch 2 (uniq_users.col.email.setCol "a@x")
  let patRetClash ← u.patchReturning 2 (uniq_users.col.email.setCol "a@x")
  let uwClash ← u.updateWhere (uniq_users.col.role.eq "user") (uniq_users.col.email.setCol "dup@x")
  let uwCntClash ← u.updateWhereCount (uniq_users.col.role.eq "user") (uniq_users.col.email.setCol "dup@x")
  return (i1 && i2, iClash, upClash, false, repClash, patClash, patRetClash, uwClash, uwCntClash)

def testAuditRegressions : Bool :=
  -- 1. Unique secondary index enforcement matches identically between DbM.run and DbM.runViaSql
  let uInit : UniqDb := { users := {} }
  let uRaw : Sql.State := UniqDb.toSqlState uInit
  let m : Moment := { now_ms := 1, seed := 1 }
  let rPure := uniqClashTxn.run m (fun _ => 0) 0 uInit
  let rSql := uniqClashTxn.runViaSql m (fun _ => 0) 0 uRaw
  let uniqParity := match rPure, rSql with
    | .ok (resP, dbP, _), .ok (resS, rawS, _) =>
      resP == resS
        && resP == (true, false, false, false, none, false, none, [], 0)
        && sameRowSet ((UniqDb.toSqlState dbP).rows "uniq_users") (rawS.rows "uniq_users")
    | _, _ => false
  -- 2. Linear-time DP matchLikeChars does not blow up on adversarial repeated-% pattern
  let adversarialText := String.ofList (List.replicate 80 'a')
  let adversarialPat := String.join (List.replicate 25 "%a") ++ "%b"
  let likeLinear := !sqlLike adversarialText adversarialPat
    && sqlLike "hello_world" "hello\\_world" == false
    && sqlLike "hello\\world" "hello\\world" == true
  -- 3. Sql.Scan.valid rejects nullable columns in KeysetBound while accepting non-null columns
  let ksNullBad : Sql.Scan :=
    { table := accounts.table, keyset := some { columns := [3], values := [.text "vip"] }, limit := 10 }
  let ksNonNullOk : Sql.Scan :=
    { table := accounts.table, keyset := some { columns := [2], values := [.int 50] }, limit := 10 }
  let keysetValidOk := !ksNullBad.valid && ksNonNullOk.valid
  -- 4. Column.anyOf does not silently truncate past Scan.in_max (512); Sql.Where.valid refuses >512
  let bigIds := (List.range 600).map Int64.ofNat
  let bigClause := accounts.col.id.anyOf bigIds
  let okClause := accounts.col.id.anyOf ((List.range Scan.in_max).map Int64.ofNat)
  let anyOfCapOk := !bigClause.sql.valid accounts.table
    && okClause.sql.valid accounts.table
    && bigClause.eval { id := 599, name := "", balance := 0 }
  -- 5. TableRef.modify / modifyReturning refuse PK mutation without overwriting another row
  let modDb : LedgerDb :=
    { accounts := TableMap.empty
        |>.upsert 1 { id := 1, name := "alice", balance := 10 }
        |>.upsert 2 { id := 2, name := "bob", balance := 20 } }
  let modRes := (LedgerDb.accountsRef.modify (E := String) 1 fun a => { a with id := 2, balance := 999 }).run {} (fun n => Int64.ofNat (n + 1)) 0 modDb
  let modRetRes := (LedgerDb.accountsRef.modifyReturning (E := String) 1 fun a => { a with id := 2, balance := 999 }).run {} (fun n => Int64.ofNat (n + 1)) 0 modDb
  let modGuardOk :=
    (match modRes with
      | .ok (false, db', _) => db'.accounts.get 1 == some { id := 1, name := "alice", balance := 10 }
        && db'.accounts.get 2 == some { id := 2, name := "bob", balance := 20 }
      | _ => false)
    && (match modRetRes with
      | .ok (none, db', _) => db'.accounts.get 1 == some { id := 1, name := "alice", balance := 10 }
        && db'.accounts.get 2 == some { id := 2, name := "bob", balance := 20 }
      | _ => false)
  uniqParity && likeLinear && keysetValidOk && anyOfCapOk && modGuardOk

/-! ## `DbM` `Jobs`, `Once`, `Auth.Rows`, `Check.Service.model` under `Check.search`/`Check.dstWithRole`, `MigrationOp`, live `Db.Worker.start` -/

lanes_data structure MailJob where
  recipient : String
  priority : Int64
  note : Option String := none
  deriving DecidableEq, Repr, ToJson, FromJson

def mailRef : TableRef (LanesTests.Standalone.JobsDb "mail_jobs") Int64 Jobs.JobRow :=
  LanesTests.Standalone.jobsRef "mail_jobs"

def mailQueue : Jobs.Queue (LanesTests.Standalone.JobsDb "mail_jobs") MailJob :=
  { ref := mailRef, payload := Jobs.Payload.json }

def testJobsDbM : Bool :=
  let cfg : Jobs.Config := { attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
  let m : Moment := { now_ms := 50, seed := 1 }
  let ids : Nat → Int64 := fun i => Int64.ofNat (100 + i)
  let work1 : MailJob := { recipient := "a@x", priority := 1, note := some "welcome" }
  let work2 : MailJob := { recipient := "b@x", priority := 2 }
  let enqTxn : TxnM (LanesTests.Standalone.JobsDb "mail_jobs") String
      (Jobs.Queue.Enqueued × Jobs.Queue.Enqueued × Jobs.Queue.Enqueued) := do
    let e1 ← mailQueue.enqueue "k1" work1 10 (onErr := reprStr)
    let e2 ← mailQueue.enqueue "k1" work2 5 (onErr := reprStr)
    let e3 ← mailQueue.enqueue "k2" work2 20 (onErr := reprStr)
    return (e1, e2, e3)
  match enqTxn.run m ids 0 ∅ with
  | .error _ => false
  | .ok ((e1, e2, e3), db1, _) =>
    let enqOk := e1 == .added 100 && e2 == .already 100 && e3 == .added 102
    let dueOk := match (mailQueue.listDue (E := String) 25 10).runQuery m db1 with
      | .ok [100, 102] => true
      | _ => false
    let findOk := match (mailQueue.find (E := String) "k1").runQuery m db1 with
      | .ok (some j) => j.work == work1 && j.created_at_ms == 50
      | _ => false
    -- Poison pill row dead-lettered cleanly by claim (never aborts!)
    let poisonRow : Jobs.JobRow :=
      { id := 999, key := "bad", work := "{not-json", due_ms := 0,
        status := Jobs.Status.pending.code, attempts := 0, lease := 0 }
    let dbPoison := mailRef.setMap db1 ((mailRef.getMap db1).upsert 999 poisonRow)
    let poisonOk := match (mailQueue.claim (E := String) cfg (fun _ => Pure.pure ()) 999 25).run m ids 0 dbPoison with
      | .ok (none, dbP', _) =>
        match (mailRef.getMap dbP').get 999 with
        | some r => r.status == Jobs.Status.failed.code && r.note == "unreadable job payload"
        | none => false
      | _ => false
    -- Claim 100, then verify finishWith rolls back cleanly when onEnd aborts, and commits on ok
    let claimFinishOk := match (mailQueue.claim (E := String) cfg (fun _ => Pure.pure ()) 100 25).run m ids 0 db1 with
      | .ok (some j100, dbClaimed, _) =>
        let abortHook : Jobs.Ending MailJob → TxnM (LanesTests.Standalone.JobsDb "mail_jobs") String Unit :=
          fun _ => .abort "saga rollback"
        let rolledBack := match (mailQueue.finishWith cfg abortHook j100.id j100.lease 30 .ok).run m ids 0 dbClaimed with
          | .error "saga rollback" => true
          | _ => false
        let finished := match (do
            let counted ← mailQueue.finishWith (E := String) cfg (fun _ => Pure.pure ()) j100.id j100.lease 30 .ok
            let absent ← mailQueue.finishWith cfg (fun _ => Pure.pure ()) 999 0 30 .ok
            return [counted, absent] : TxnM _ String _).run m ids 0 dbClaimed with
          | .ok ([true, false], dbDone, _) =>
            let cancelled := match (mailQueue.cancel (E := String) (fun _ => Pure.pure ()) "k2").run m ids 0 dbDone with
              | .ok (true, dbCan, _) =>
                match (mailQueue.pruneTerminalBefore (E := String) 200).run m ids 0 dbCan with
                | .ok (2, dbPruned, _) => (mailRef.getMap dbPruned).size == 0
                | _ => false
              | _ => false
            cancelled
          | _ => false
        j100.lease == 1 && rolledBack && finished
      | _ => false
    -- Saturating lease arithmetic near Int64.maxValue never wraps negative
    let satOk := match (mailQueue.claim (E := String) cfg (fun _ => Pure.pure ()) 100 (Int64.maxValue - 5)).run m ids 0 db1 with
      | .ok (some jSat, _, _) => jSat.due_ms == Int64.maxValue
      | _ => false
    enqOk && dueOk && findOk && poisonOk && claimFinishOk && satOk

def testOnceAndAuthDbM : Bool :=
  let m : Moment := { now_ms := 1000, seed := 1 }
  let ids : Nat → Int64 := fun i => Int64.ofNat i
  -- 1. Db.IdempotencyKeys DbM API
  let keyRef : TableRef (TableMap String IdempotencyKeys.Entry) String IdempotencyKeys.Entry :=
    { codec := IdempotencyKeys.Entry.tableCodec "idem_m"
      getMap := id, setMap := fun _ x => x
      get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl
      stores_get := fun _ _ h => h.elim, stores_set := fun _ _ _ _ h _ _ _ => h.elim }
  let keys : IdempotencyKeys (TableMap String IdempotencyKeys.Entry) String := { ref := keyRef, payload := Jobs.Payload.text }
  let onceTxn : TxnM (TableMap String IdempotencyKeys.Entry) String (String × String × IdempotencyKeys.CheckResult String) := do
    let r1 ← keys.once "req-1" "hash-A" (DbM.pure "ans-1") "mismatch"
    let r2 ← keys.once "req-1" "hash-A" (DbM.pure "SHOULD-NOT-RUN") "mismatch"
    let chk ← keys.check "req-1" "hash-B"
    return (r1, r2, chk)
  let onceOk := match onceTxn.run m ids 0 {} with
    | .ok (("ans-1", "ans-1", .mismatch), dbK, _) =>
      let misAbort := match (keys.once "req-1" "hash-B" (DbM.pure "bad") "payload-mismatch").run m ids 0 dbK with
        | .error "payload-mismatch" => true
        | _ => false
      let pruneOk :=
        match (keys.record (E := String) "req-old" "h" "old" 100).run m ids 0 dbK with
        | .ok (true, dbK2, _) =>
          match (keys.pruneBefore (E := String) 500).run m ids 0 dbK2 with
          | .ok (1, dbK3, _) => dbK3.contains "req-1" && !dbK3.contains "req-old"
          | _ => false
        | _ => false
      misAbort && pruneOk
    | _ => false
  -- 2. Auth.Rows.Sessions DbM API
  let sCfg : Auth.Rows.Sessions.Config := { idle_s := 60, absolute_s := 300, touch_s := 10 }
  let sessRef : TableRef (TableMap Int64 Auth.Rows.SessionRow) Int64 Auth.Rows.SessionRow :=
    { codec := Auth.Rows.Sessions.tableCodec sCfg
      getMap := id, setMap := fun _ x => x
      get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl
      stores_get := fun _ _ h => h.elim, stores_set := fun _ _ _ _ h _ _ _ => h.elim }
  let sessTxn : TxnM (TableMap Int64 Auth.Rows.SessionRow) String
      (Bool × Bool × Option Int64 × Option Int64 × Option String × Option String × Nat × Option String) := do
    let o1 ← Auth.Rows.Sessions.create sessRef 1 "alice" 100
    let oDup ← Auth.Rows.Sessions.create sessRef 1 "bob" 100
    let freshSid ← Auth.Rows.Sessions.createFresh sessRef "carol" 101
    let collideSid ← Auth.Rows.Sessions.createFresh sessRef "dave" 102
    let h1 ← Auth.Rows.Sessions.holder sCfg sessRef 1 105
    let a1 ← Auth.Rows.Sessions.accepts sCfg sessRef 1 120
    let mine ← Auth.Rows.Sessions.ofUser sessRef "alice" 10
    Auth.Rows.Sessions.close sessRef 1
    if let some sid := freshSid then
      Auth.Rows.Sessions.close sessRef sid
    let afterClose ← Auth.Rows.Sessions.accepts sCfg sessRef 1 125
    return (o1, oDup, freshSid, collideSid, h1, a1, mine.length, afterClose)
  let idsDup : Nat → Int64 := fun i => if i == 0 then ids 0 else 1
  let sessOk := match sessTxn.run m idsDup 0 {} with
    | .ok ((true, false, some sid, none, some "alice", some "alice", 1, none), dbS, used) =>
      sid == ids 0 && used == 2 && dbS.size == 0
    | _ => false
  -- 3. Auth.Rows.Failures DbM API
  let fCfg : Auth.Rows.Failures.Config := { limit := 2, lockout_s := 120 }
  let failRef : TableRef (TableMap String Auth.Rows.AttemptsRow) String Auth.Rows.AttemptsRow :=
    { codec := Auth.Rows.Failures.tableCodec fCfg
      getMap := id, setMap := fun _ x => x
      get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl
      stores_get := fun _ _ h => h.elim, stores_set := fun _ _ _ _ h _ _ _ => h.elim }
  let failTxn : TxnM (TableMap String Auth.Rows.AttemptsRow) String (Bool × Bool × Bool × Bool × Bool) := do
    let l0 ← Auth.Rows.Failures.locked fCfg failRef "alice" 10
    let _ ← Auth.Rows.Failures.failed fCfg failRef "alice" 10
    let l1 ← Auth.Rows.Failures.locked fCfg failRef "alice" 11
    let _ ← Auth.Rows.Failures.failed fCfg failRef "alice" 12
    let l2 ← Auth.Rows.Failures.locked fCfg failRef "alice" 15
    Auth.Rows.Failures.succeeded fCfg failRef "alice" 15
    let l2Still ← Auth.Rows.Failures.locked fCfg failRef "alice" 15
    Auth.Rows.Failures.unlock failRef "alice"
    let l3 ← Auth.Rows.Failures.locked fCfg failRef "alice" 16
    return (l0, l1, l2, l2Still, l3)
  let failOk := match failTxn.run m ids 0 {} with
    | .ok ((false, false, true, true, false), _, _) => true
    | _ => false
  onceOk && sessOk && failOk

lanes_data structure MiniAccount where
  id : Int64
  balance : Int64
  deriving DecidableEq, Repr, Hashable
  table mini_accounts key id

abbrev MiniDb := TableMap Int64 MiniAccount

def miniRef : TableRef MiniDb Int64 MiniAccount where
  codec := mini_accounts
  getMap := id
  setMap _ m := m
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

/-- `db_wp`'s table simprocs leave a `TableRef` behind a definition that is not reducible. -/
example (db : MiniDb) : miniRef.getMap db = db := by
  fail_if_success simp only [tableRefGetMap]
  rfl

example (db m : MiniDb) : miniRef.setMap db m = m := by
  fail_if_success simp only [tableRefSetMap]
  rfl

def miniDbNonNeg (db : MiniDb) : Bool :=
  db.rows.all fun a => 0 ≤ a.balance.toInt

theorem miniDelete_commits_of_contains (m : Moment) (db : MiniDb) (k : Int64)
    (h : db.contains k = true) :
    ((do if ← miniRef.delete k then DbM.pure () else DbM.abort "missing" : TxnM MiniDb String Unit)).commits m db := by
  db_wp
  simpa [miniRef] using h

/-! ## `wpTotal` of pipelined reads, and of a run under an idempotency key -/

/-- Three reads in one round trip commit with what each read finds (`DbM.wpTotal_both3`). -/
theorem both3_commits {eff : Effect} (m : Moment) (db : LedgerDb) :
    (DbM.both3 (eff := eff) (E := String) (LedgerDb.accountsRef.get 1) (LedgerDb.accountsRef.get 2)
      (LedgerDb.entriesRef.get 1)).wpTotal
      (fun r db' => db' = db ∧ r = (db.accounts.get 1, db.accounts.get 2, db.entries.get 1)) m db := by
  db_wp

/-- Four reads likewise (`DbM.wpTotal_both4`). -/
theorem both4_commits {eff : Effect} (m : Moment) (db : LedgerDb) :
    (DbM.both4 (eff := eff) (E := String) (LedgerDb.accountsRef.get 1) (LedgerDb.accountsRef.get 2)
      (LedgerDb.entriesRef.get 1) (LedgerDb.entriesRef.get 2)).wpTotal
      (fun r db' => db' = db ∧
        r = (db.accounts.get 1, db.accounts.get 2, db.entries.get 1, db.entries.get 2)) m db := by
  db_wp

/-- Two pipelined writes in `TxnM` apply in strict left-to-right order (`DbM.wpGen_both`). -/
theorem both_writes_commits (m : Moment) (db : LedgerDb) (a1 a2 : Account) :
    (DbM.both (E := String) (LedgerDb.accountsRef.upsert_ a1)
      (LedgerDb.accountsRef.upsert_ a2)).wpTotal
      (fun _ db' => db'.accounts = (db.accounts.upsert a1.id a1).upsert a2.id a2) m db := by
  db_wp

abbrev OnceDb := TableMap String IdempotencyKeys.Entry

def onceRef : TableRef OnceDb String IdempotencyKeys.Entry where
  codec := IdempotencyKeys.Entry.tableCodec "idem_once"
  getMap := id
  setMap _ m := m
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

def onceKeys : IdempotencyKeys OnceDb String := { ref := onceRef, payload := Jobs.Payload.text }

/-- The entry a run under `"k"` with hash `"h"` records for the answer `"a"`. -/
def onceEntry (m : Moment) : IdempotencyKeys.Entry :=
  { key := "k", requestHash := "h", answer := "a", created_at_ms := Int64.ofNat m.now_ms }

/-- A first run under a free key commits its body's answer and records it
(`IdempotencyKeys.wpTotal_once`), with no unfolding of `once`, `check` or `record`. -/
theorem once_first_commits (m : Moment) (db : OnceDb) (hfree : db.get "k" = none) :
    (onceKeys.once (E := String) "k" "h" (DbM.pure "a") "mismatch").wpTotal
      (fun a db' => a = "a" ∧ db' = db.upsert "k" (onceEntry m)) m db := by
  refine onceKeys.wpTotal_once "k" "h" _ _ _ m db hfree ?_
  rw [DbM.wpTotal_pure]
  exact ⟨TableRef.clashes_eq_false_of_no_unique (by decide) _ _, hfree, rfl, rfl⟩

/-- A repeat under the recorded key commits the recorded answer and changes nothing, whatever its
body (`IdempotencyKeys.wpTotal_once_replay`): here a body that would abort. -/
theorem once_repeat_replays (m m' : Moment) (db : OnceDb) :
    (onceKeys.once (E := String) "k" "h" (DbM.abort "never run") "mismatch").wpTotal
      (fun a db' => a = "a" ∧ db' = db.upsert "k" (onceEntry m)) m' (db.upsert "k" (onceEntry m)) := by
  refine onceKeys.wpTotal_once_replay "k" "h" _ _ _ m' _ (entry := onceEntry m) (a := "a") ?_ rfl rfl
    ⟨rfl, rfl⟩
  change (db.upsert "k" (onceEntry m)).get "k" = some (onceEntry m)
  simp

/-! ## `DbM.wpTotalFresh`: a command that draws an id and aborts when it is taken -/

/-- Opens an account under a drawn id, and aborts when an account holds that id. -/
def miniOpen : TxnM MiniDb String Int64 := do
  let id ← DbM.freshId
  if ← miniRef.insert { id, balance := 0 } then return id else DbM.abort "taken"

/-- No account holds `id`. -/
def miniFree (id : Int64) (db : MiniDb) : Prop := db.get id = none

/-- On any database, under an id no account holds, `miniOpen` commits and stores the account. -/
theorem miniOpen_commits (m : Moment) (db : MiniDb) :
    miniOpen.wpTotalFresh miniFree (fun id db' =>
      db'.get id = some { id, balance := 0 } ∧ ∀ k, k ≠ id → db'.get k = db.get k) m db := by
  unfold miniOpen
  db_wp
  intro id hfree
  have hnew : db.contains id = false := by simpa [TableMap.contains, miniFree] using hfree
  simp +contextual [miniRef, mini_accounts.keyOf_eq, TableMap.insert, hnew]

/-- A database holding account 1. -/
def miniOne : MiniDb := TableMap.ofList [(1, { id := 1, balance := 10 })]

/-- `miniFree` is not vacuous: the stream of 2s draws an id `miniOne` does not hold. -/
theorem miniOpen_drawsFresh (m : Moment) : miniOpen.drawsFresh miniFree m (fun _ => 2) 0 miniOne :=
  ⟨by unfold miniFree; decide, trivial⟩

/-- So that run commits, by `DbM.wpTotalFresh_sound`. -/
theorem miniOpen_runs (m : Moment) :
    ∃ db' i', miniOpen.run m (fun _ => 2) 0 miniOne = .ok (2, db', i') ∧
      db'.get 2 = some { id := 2, balance := 0 } := by
  obtain ⟨a, db', i', hrun, hget, -⟩ := DbM.wpTotalFresh_sound miniOpen miniFree _ m miniOne
    (miniOpen_commits m miniOne) (fun _ => 2) 0 (miniOpen_drawsFresh m)
  have ha : a = 2 := by
    have h : miniOpen.run m (fun _ => 2) 0 miniOne =
        .ok (2, (miniOne.insert 2 { id := 2, balance := 0 }).2, 1) := rfl
    rw [h] at hrun
    cases hrun
    rfl
  subst ha
  exact ⟨db', i', hrun, hget⟩

/-- The stream of 1s is not fresh there, the run on it aborts, and so `wpTotal`, which is for every
stream, does not hold of `miniOpen` on `miniOne`. -/
theorem miniOpen_collides (m : Moment) :
    ¬ miniOpen.drawsFresh miniFree m (fun _ => 1) 0 miniOne ∧
      miniOpen.run m (fun _ => 1) 0 miniOne = .error "taken" ∧
      ¬ miniOpen.wpTotal (fun _ _ => True) m miniOne := by
  have hrun : miniOpen.run m (fun _ => 1) 0 miniOne = .error "taken" := rfl
  refine ⟨fun h => absurd h.1 (by unfold miniFree; decide), hrun, fun h => ?_⟩
  obtain ⟨a, db', i', hok, -⟩ := DbM.wpTotal_sound miniOpen _ m miniOne h (fun _ => 1) 0
  rw [hrun] at hok
  cases hok

/-! ## `TableMap`: an insert at a known key, and what a scan holds -/

example (db : MiniDb) (h : db.get 7 = none) (a : MiniAccount) :
    db.insert 7 a = (true, db.upsert 7 a) := TableMap.insert_of_get_none h a

example : miniOne.insert 1 { id := 1, balance := 0 } = (false, miniOne) :=
  TableMap.insert_of_get_some (r := { id := 1, balance := 10 }) (by decide) _

example : miniOne.scanInOrder (fun a => a.balance == 10) (fun a b => a.id ≤ b.id) 1 ≠ [] :=
  TableMap.scanInOrder_ne_nil (k := 1) (r := { id := 1, balance := 10 }) (by decide) (by decide) _
    (by decide)

example (a : MiniAccount) (h : a ∈ miniOne.scanInOrder (fun a => a.balance == 10) (fun a b => a.id ≤ b.id) 5) :
    a.balance = 10 := by simpa using (TableMap.mem_scanInOrder h).2

example (db : MiniDb) (p q : MiniAccount → Bool) :
    db.filter (fun a => p a && q a) = (db.filter p).filter q := TableMap.filter_and db p q

/-! ## `deriving Decidable` on an invariant built from `TableMap.Every` -/

def MiniNonNeg (db : MiniDb) : Prop := db.Every fun a => 0 ≤ a.balance.toInt
  deriving Decidable

def LedgerSmall (limit : Int) (db : LedgerDb) : Prop :=
  (db.accounts.Every fun a => a.balance.toInt ≤ limit) ∧
    db.entries.EveryEntry fun id e => e.id = id
  deriving Decidable

example : MiniNonNeg miniOne := by decide

example : ¬ MiniNonNeg (TableMap.ofList [(1, { id := 1, balance := -1 })]) := by decide

example : LedgerSmall 5 { accounts := .empty, entries := .empty } := by decide

def testServiceCheckAndDst : Bool :=
  let init : MiniDb := TableMap.ofList [(1, { id := 1, balance := 10 })]
  let soundExec : Int64 → TxnM MiniDb String Bool := fun delta => do
    if delta.toInt < 0 then return false
    match ← miniRef.get 1 with
    | none => return false
    | some a =>
      let _ ← miniRef.upsert { a with balance := a.balance + delta }
      return true
  let buggyExec : Int64 → TxnM MiniDb String Bool := fun delta => do
    match ← miniRef.get 1 with
    | none => return false
    | some a =>
      let _ ← miniRef.upsert { a with balance := a.balance + delta }
      return true
  let inv : Check.Property (Check.Service.State Int64 MiniDb Unit (Outcome String Bool) Unit) :=
    .always "balances non-negative" fun s => miniDbNonNeg s.db
  let witness : Check.Property (Check.Service.State Int64 MiniDb Unit (Outcome String Bool) Unit) :=
    .sometimes "deposit reaches balance 15" fun s => (s.db.get 1).any (·.balance == 15)
  let app exec requests := Check.Service.transactions exec init requests { storeFails := 1, storeUnknowns := 1 }
  let rep := Check.search (Check.Service.model (app soundExec [5, -3])) [inv, witness] { states_max := 5000 }
  let dst exec requests := Check.dstWithRole (Check.Service.model (app exec requests)) [inv]
    Check.Service.Label.role { runs := 40, maxSteps := 20 }
  rep.ok && (dst soundExec [5, -3]).failure.isNone && (dst buggyExec [-25]).failure.isSome

def testMigrationConsolidation : Bool :=
  let t0 : Table := {
    name := "widgets"
    key := 1
    columns := [{ name := "id", ty := .int }, { name := "name", ty := .text }] }
  let m1 := Migration.ofOps "0001_create_widgets" [.createTable t0]
  let m2 := Migration.ofOps "0002_add_note"
    [ .addColumn "widgets" { name := "note", ty := .text, nullable := true } .null,
      .addIndex "widgets" { name := "by_name", columns := [1] } ]
  let m3 := Migration.ofRawSql "0003_raw_comment"
    "COMMENT ON TABLE \"widgets\" IS 'v1';"
    "SELECT 1;"
    id
  let pgFiles := Migration.postgresFiles [m1, m2, m3]
  let pgServiceFiles := Postgres.Migration.files [m1, m2, m3]
  let sqFiles := Migration.sqliteFiles [m1, m2, m3]
  let schemaAfter := [m1, m2, m3].foldl (fun s m => m.schema s) []
  let opsCountOk := m1.ops.length == 1 && m2.ops.length == 2 && m3.ops.length == 1
  let pgOk := pgFiles == pgServiceFiles
    && pgFiles.length == 3
    && (pgFiles[0]?.map (·.2.contains "CREATE TABLE")).getD false
    && (pgFiles[1]?.map (·.2.contains "ADD COLUMN")).getD false
    && (pgFiles[1]?.map (·.2.contains "CREATE INDEX")).getD false
    && (pgFiles[2]?.map (·.2.contains "COMMENT ON TABLE")).getD false
  let sqOk := sqFiles.length == 3
    && (sqFiles[0]?.map (·.2.contains "CREATE TABLE")).getD false
    && (sqFiles[2]?.map (·.2.contains "SELECT 1")).getD false
  let schemaOk := match schemaAfter with
    | [t] => t.name == "widgets" && t.columns.length == 3 && t.indexes.length == 1
    | _ => false
  opsCountOk && pgOk && sqOk && schemaOk

/-- With `poll_ms := 1000` and `batch_max := 4`, 32 jobs finish well under 1500 ms: a round that
found work is followed at once by the next. -/
def live : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema [mailQueue.table]
    | return [("jobs worker DbM: declareSchema", false)]
  let cfg : Db.Lease.Config Bool := {
    jobs := { attempts_max := 2, lease_ms := 5000, batch_max := 4 }
    attempt_ms := 4000
    classify := fun
      | true => .ok
      | false => .retry "retry" }
  let totalJobs : Nat := 32
  let mut enqOk := true
  for i in [:totalJobs] do
    let w : MailJob := { recipient := s!"u{i}@example.com", priority := Int64.ofNat i }
    let res ← ((mem.store _ String).txn "txn" (← Moment.read) (mailQueue.enqueue s!"job-{i}" w 0 (onErr := reprStr))).block
    match res with
    | .ok (.added _) => pure ()
    | _ => enqOk := false
  let doneCount ← IO.mkRef 0
  let perform (_ : Db.Lease.Call MailJob) (_ : Nat) : Std.Async.Async (Rpc.Reply Bool) := do
    doneCount.modify (· + 1)
    return .answer true
  let t0 ← IO.monoMsNow
  let .ok worker ← IO.wait (← (Db.Worker.start cfg.jobs
      (Db.Lease.workflow mailQueue cfg (fun _ => return ()) ·) (mem.store _ String) perform
      (poll_ms := 1000)).asTask)
    | return [("jobs worker DbM: starts worker", false)]
  let finishedInTime ← do
    let mut ok := false
    for _ in [:75] do
      if (← doneCount.get) ≥ totalJobs then
        ok := true
        break
      IO.sleep 20
    pure ok
  let elapsed_ms := (← IO.monoMsNow) - t0
  let _ ← IO.wait (← worker.stop.asTask)
  let finalDone ← doneCount.get
  let remainingDue ← ((mem.store _ _).query "query" (← Moment.read) (mailQueue.listDue (E := String) 9999999999999 64)).block
  let noneDue := match remainingDue with
    | .ok [] => true
    | _ => false
  return [
    ("jobs worker DbM: Worker.start drains 32 jobs with poll_ms=1000 in <1500ms (no 16 jobs/s cap)",
      enqOk && finishedInTime && finalDone == totalJobs && noneDue && elapsed_ms < 1500) ]

def testKeysetOrderAfterRow : Bool :=
  let a1 : Account := { id := 1, name := "Alice", balance := 100, tag := some "vip" }
  let a2 : Account := { id := 2, name := "Bob", balance := 200, tag := none }
  let a3 : Account := { id := 3, name := "Cara", balance := 100, tag := some "std" }
  let a4 : Account := { id := 4, name := "Dan", balance := 50, tag := none }
  let db : LedgerDb := { accounts := TableMap.ofList [(1, a1), (2, a2), (3, a3), (4, a4)] }
  let ordAsc := KeysetOrder.of2 accounts.col.balance accounts.col.id .asc
    (·.balance) (·.id) AccountCursor.mk
  let ordDesc := KeysetOrder.of2 accounts.col.balance accounts.col.id .desc
    (·.balance) (·.id) AccountCursor.mk
  -- Ascending order: a4 (50,4), a1 (100,1), a3 (100,3), a2 (200,2)
  let strictAsc := ordAsc.afterRow a1
  let incAsc := ordAsc.atOrAfterRow a1
  let evalAscOk :=
    !strictAsc.eval a4 && !strictAsc.eval a1 && strictAsc.eval a3 && strictAsc.eval a2 &&
    !incAsc.eval a4 && incAsc.eval a1 && incAsc.eval a3 && incAsc.eval a2
  -- Descending order: a2 (200,2), a3 (100,3), a1 (100,1), a4 (50,4)
  let strictDesc := ordDesc.afterRow a3
  let incDesc := ordDesc.atOrAfterRow a3
  let evalDescOk :=
    !strictDesc.eval a2 && !strictDesc.eval a3 && strictDesc.eval a1 && strictDesc.eval a4 &&
    !incDesc.eval a2 && incDesc.eval a3 && incDesc.eval a1 && incDesc.eval a4
  -- Page-chaining via cursorOf and KeysetPage through TableRef.scanKeyset
  let m : Moment := { now_ms := 0, seed := 0 }
  let p1 := (LedgerDb.accountsRef.scanKeyset (E := String) .true_ ordDesc .first 2).runQuery m db
  let pagingOk := match p1 with
    | .ok [r1, r2] =>
      let p2 := (LedgerDb.accountsRef.scanKeyset (E := String) .true_ ordDesc
        (.after (ordDesc.cursorOf r2)) 2).runQuery m db
      let p2Inc := (LedgerDb.accountsRef.scanKeyset (E := String) .true_ ordDesc
        (.atOrAfter (ordDesc.cursorOf r2)) 2).runQuery m db
      match p2, p2Inc with
      | .ok [r3, r4], .ok [i1, i2] =>
        r1 == a2 && r2 == a3 && r3 == a1 && r4 == a4 && i1 == a3 && i2 == a1
      | _, _ => false
    | _ => false
  evalAscOk && evalDescOk && pagingOk

def testQueryFilter : Bool :=
  let db : LedgerDb :=
    { accounts := TableMap.empty
        |>.upsert 1 { id := 1, name := "alice", balance := 100 }
        |>.upsert 2 { id := 2, name := "bob", balance := 200 }
        |>.upsert 3 { id := 3, name := "carol", balance := 50 },
      entries := TableMap.empty
        |>.upsert 10 { id := 10, account := 1, delta := 25, createdAt := 1 }
        |>.upsert 11 { id := 11, account := 2, delta := -5, createdAt := 2 }
        |>.upsert 12 { id := 12, account := 2, delta := 40, createdAt := 3 } }
  let raw : Sql.State :=
    ((Sql.State.empty LedgerDb.schema).setRows accounts.table.name
      (db.accounts.entries.map fun kv => accounts.toRow kv.2)).setRows entries.table.name
      (db.entries.entries.map fun kv => entries.toRow kv.2)
  let m : Moment := { now_ms := 0, seed := 0 }
  let hasPosEntry : QueryFilter LedgerDb.accountsRef :=
    QueryFilter.inSubquery accounts.col.id LedgerDb.entriesRef entries.col.account
      (entries.col.delta.gt 0)
  let richOrPos : QueryFilter LedgerDb.accountsRef :=
    (QueryFilter.ofWhere (accounts.col.name.eq "carol")).or hasPosEntry
  let ord := KeysetOrder.of2 accounts.col.balance accounts.col.id .desc
    Prod.fst Prod.snd Prod.mk
  let qScan : QueryM LedgerDb String (List Account) :=
    LedgerDb.accountsRef.scanFilter richOrPos accounts.col.id.asc 10
  let qKeyset : QueryM LedgerDb String (List Account) :=
    LedgerDb.accountsRef.scanKeysetFilter hasPosEntry ord .first 1
  let qCount : QueryM LedgerDb String Nat :=
    LedgerDb.accountsRef.countFilter hasPosEntry.not
  let qExists : QueryM LedgerDb String Bool :=
    LedgerDb.accountsRef.existsFilter ((QueryFilter.ofWhere (accounts.col.balance.ge 200)).and hasPosEntry)
  let scanOk := (qScan.runQuery m db).toOption == some [
      { id := 1, name := "alice", balance := 100 },
      { id := 2, name := "bob", balance := 200 },
      { id := 3, name := "carol", balance := 50 }]
    && (qScan.runQueryViaSql m raw).toOption == (qScan.runQuery m db).toOption
  let keysetOk := (qKeyset.runQuery m db).toOption == some [{ id := 2, name := "bob", balance := 200 }]
    && (qKeyset.runQueryViaSql m raw).toOption == (qKeyset.runQuery m db).toOption
  let countOk := (qCount.runQuery m db).toOption == some 1
    && (qCount.runQueryViaSql m raw).toOption == (qCount.runQuery m db).toOption
  let existsOk := (qExists.runQuery m db).toOption == some true
    && (qExists.runQueryViaSql m raw).toOption == (qExists.runQuery m db).toOption
  -- Bound check: subquery_max (8) accepted, 9 refused
  let oneSub : Sql.Filter := .inSubquery 0 { table := entries.table, col := 1 }
  let rec repAnd : Nat → Sql.Filter
    | 0 => .base .true_
    | 1 => oneSub
    | n + 1 => .and oneSub (repAnd n)
  let boundOk := (repAnd 8).valid accounts.table && !(repAnd 9).valid accounts.table
  scanOk && keysetOk && countOk && existsOk && boundOk

def testCountBy : Bool :=
  let db : LedgerDb :=
    { accounts := TableMap.empty
        |>.upsert 1 { id := 1, name := "alice", balance := 100, tag := some "vip" }
        |>.upsert 2 { id := 2, name := "bob", balance := 200, tag := some "std" }
        |>.upsert 3 { id := 3, name := "carol", balance := 50, tag := none }
        |>.upsert 4 { id := 4, name := "dave", balance := 300, tag := some "vip" }
        |>.upsert 5 { id := 5, name := "eve", balance := 150, tag := none }
        |>.upsert 6 { id := 6, name := "frank", balance := 10, tag := some "beta" },
      entries := TableMap.empty }
  let raw : Sql.State :=
    ((Sql.State.empty LedgerDb.schema).setRows accounts.table.name
      (db.accounts.entries.map fun kv => accounts.toRow kv.2)).setRows entries.table.name []
  let m : Moment := { now_ms := 0, seed := 0 }
  let a := LedgerDb.accountsRef
  -- All 4 GroupOrders on nullable Option String column `tag`
  -- Groups: none -> 2, some "beta" -> 1, some "std" -> 1, some "vip" -> 2
  let qKeyAsc : QueryM LedgerDb String (List (Option String × Nat)) :=
    a.countBy accounts.col.tag .true_ .keyAsc
  let qKeyDesc : QueryM LedgerDb String (List (Option String × Nat)) :=
    a.countBy accounts.col.tag .true_ .keyDesc
  let qCountDesc : QueryM LedgerDb String (List (Option String × Nat)) :=
    a.countBy accounts.col.tag .true_ .countDesc
  let qCountAsc : QueryM LedgerDb String (List (Option String × Nat)) :=
    a.countBy accounts.col.tag .true_ .countAsc
  let qFilteredLim : QueryM LedgerDb String (List (Option String × Nat)) :=
    a.countBy accounts.col.tag (accounts.col.balance.ge 50) .countDesc 2
  let keyAscOk := (qKeyAsc.runQuery m db).toOption ==
      some [(none, 2), (some "beta", 1), (some "std", 1), (some "vip", 2)]
    && (qKeyAsc.runQueryViaSql m raw).toOption == (qKeyAsc.runQuery m db).toOption
  let keyDescOk := (qKeyDesc.runQuery m db).toOption ==
      some [(some "vip", 2), (some "std", 1), (some "beta", 1), (none, 2)]
    && (qKeyDesc.runQueryViaSql m raw).toOption == (qKeyDesc.runQuery m db).toOption
  let countDescOk := (qCountDesc.runQuery m db).toOption ==
      some [(none, 2), (some "vip", 2), (some "beta", 1), (some "std", 1)]
    && (qCountDesc.runQueryViaSql m raw).toOption == (qCountDesc.runQuery m db).toOption
  let countAscOk := (qCountAsc.runQuery m db).toOption ==
      some [(some "beta", 1), (some "std", 1), (none, 2), (some "vip", 2)]
    && (qCountAsc.runQueryViaSql m raw).toOption == (qCountAsc.runQuery m db).toOption
  let filtLimOk := (qFilteredLim.runQuery m db).toOption ==
      some [(none, 2), (some "vip", 2)]
    && (qFilteredLim.runQueryViaSql m raw).toOption == (qFilteredLim.runQuery m db).toOption
  -- Empty table & validity guards (limit_max, keyset rejected, invalid col rejected)
  let emptyDb : LedgerDb := { accounts := TableMap.empty, entries := TableMap.empty }
  let emptyOk := (qKeyAsc.runQuery m emptyDb).toOption == some []
  let validAtMax := (Sql.Op.countBy { table := accounts.table, limit := Sql.Scan.limit_max } 3 .keyAsc).valid
  let invalidPastMax := !(Sql.Op.countBy { table := accounts.table, limit := Sql.Scan.limit_max + 1 } 3 .keyAsc).valid
  let invalidCol := !(Sql.Op.countBy { table := accounts.table } 99 .keyAsc).valid
  let invalidKeyset := !(Sql.Op.countBy
    { table := accounts.table, keyset := some { columns := [0], values := [.int 1] } } 3 .keyAsc).valid
  -- High-cardinality regression (25,000 distinct keys): must be stack-safe and O(n log n)
  let hiN : Nat := 25000
  let hiKeys : List Sql.Value := (List.range hiN).map fun i => Sql.Value.int (Int64.ofNat i)
  let hiGroups := TableMap.groupCountsOf Sql.Value.compare hiKeys
  let hiOk := hiGroups.length == hiN
    && hiGroups.head? == some (Sql.Value.int 0, 1)
    && hiGroups.getLast? == some (Sql.Value.int (Int64.ofNat (hiN - 1)), 1)
  keyAscOk && keyDescOk && countDescOk && countAscOk && filtLimOk
    && emptyOk && validAtMax && invalidPastMax && invalidCol && invalidKeyset && hiOk

def tests : List (String × Bool) :=
  [ ("TableMap: relational ops, predicates, aggregates, keyset, returning", testTableMap),
    ("KeysetOrder: afterRow strict/inclusive (asc/desc) and cursorOf scanKeyset paging",
      testKeysetOrderAfterRow),
    ("QueryFilter: semi-join combinators, scanFilter/scanKeysetFilter/countFilter/existsFilter SQL parity & subquery_max bound",
      testQueryFilter),
    ("TableRef.countBy: GROUP BY count across all 4 GroupOrders, NULLs, WHERE, LIMIT, empty table, and validity bounds",
      testCountBy),
    ("DbM & lanes_data schema: pipelined both, freshId, query & DDL", testDbMAndSchema),
    ("DbM.runViaSql parity: SQL-executable ReadOp/WriteOp matches TableMap semantics", testRunViaSqlParity),
    ("DbM.refused: SQL the schema does not admit is refused, at one past each bound and not at it, and not after an abort", testRefused),
    ("DbM.refused: a SUM or AVG is answered at each Int64 bound and refused one past it (#939)", testSumOverflow),
    ("Sql.Op & Columns: rich SQL predicates, orderBy, keyset, returning, aggregates, nullable index", testRichSqlOp),
    ("CallFlow: retry/backoff/deadline/takeId/clampUInt32 and attempts_max/backoff_max_ms bounds", testCallFlow),
    ("DbM typed abort E: TxnM/wpResult/mapError/Memory.Held.txn roll back cleanly with domain error", testTypedAbort),
    ("DbM audit regressions: unique secondary index parity, DP LIKE, nullable keyset guard, anyOf 512 cap", testAuditRegressions),
    ("Jobs hardening: LawfulJson payload, headroom, attemptsLimit, saturating Int64, poison-pill, isolation, prune",
      testJobsHardening),
    ("Db.IdempotencyKeys: byCreated secondary index and pruneBefore TTL retention", testOncePrune),
    ("Jobs DbM: lanes_data ToJson/FromJson payload, enqueue/listDue/claim/poison-pill/finishWith/pruneTerminalBefore",
      testJobsDbM),
    ("Once & Auth.Rows DbM: requestHash mismatch, replay, pruneBefore, Sessions & Failures TableRef APIs",
      testOnceAndAuthDbM),
    ("Check.Service.model: model checking and reproducible DST with store failures",
      testServiceCheckAndDst),
    ("Migration consolidation: MigrationOp single source of truth for Postgres/SQLite SQL & schema",
      testMigrationConsolidation) ]

end LanesTests.DbM
