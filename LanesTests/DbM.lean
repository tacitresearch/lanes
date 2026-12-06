/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Proofs
public import Lanes.Testing
public import Lanes.Db.CallFlow
public import Lanes.Web.JobsJson

/-! Unit tests and `db_wp` proofs for `TableMap`, `DbM`, `lanes_data schema`, rich `SqlOp`,
`Jobs` hardening, and `Once.Keys.pruneBefore`. -/

@[expose] public section

namespace LanesTests.DbM

open Lanes Lanes.Db Lanes.Db.DbM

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
  accounts : Int64 => Account := accounts
  entries : Int64 => Entry := entries

inductive LedgerCmd : Type → Type where
  | deposit (acctId : Int64) (amount : Int64) : LedgerCmd Bool
  | getBalance (acctId : Int64) : LedgerCmd (Option Int64)

def readBalance (acctId : Int64) : QueryM LedgerDb (Option Int64) := do
  return (← LedgerDb.accountsRef.get acctId).map (·.balance)

def depositTxn (acctId amount : Int64) : TxnM LedgerDb Bool := do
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
  TxnME LedgerDb String Bool
but is expected to have type
  QueryME LedgerDb String Bool
in the application
  both (LedgerDb.accountsRef.insert { id := 1, name := "x", balance := 0 }) -/
#guard_msgs in
example : QueryM LedgerDb (Bool × Option Account) :=
  DbM.both (LedgerDb.accountsRef.insert (E := String) { id := 1, name := "x", balance := 0 })
    (LedgerDb.accountsRef.get 1)

def ledgerHandler : CmdHandler LedgerDb LedgerCmd where
  run
    | .deposit acctId amount => depositTxn acctId amount
    | .getBalance acctId => DbM.liftQuery (readBalance acctId)

/-- Every account has a non-negative balance. -/
def NonNegBalances (db : LedgerDb) : Prop :=
  ∀ k a, db.accounts.get k = some a → 0 ≤ a.balance.toInt

theorem readBalance_preserves (acctId : Int64) :
    DbM.Preserves (readBalance acctId) NonNegBalances :=
  QueryM.preserves_all (readBalance acctId) NonNegBalances

theorem depositTxn_preserves (acctId amount : Int64) :
    DbM.Preserves (depositTxn acctId amount) NonNegBalances := by
  intro m db hinv
  unfold depositTxn
  split
  · db_wp; exact hinv
  · next hpos =>
    db_wp
    cases hget : (LedgerDb.accountsRef.getMap db).get acctId with
    | none => db_wp; exact hinv
    | some acct =>
      db_wp
      refine ⟨fun _ => hinv, fun hno_ovf id k a hget' => ?_⟩
      simp only [LedgerDb.accountsRef_setMap, LedgerDb.entriesRef_setMap, LedgerDb.accountsRef_getMap] at hget hget'
      by_cases hkeq : k = acct.id
      · subst hkeq
        rw [TableMap.get_upsert] at hget'
        simp only [LedgerDb.accountsRef, LedgerDb_codec_0, accounts.codec, accounts.key.keyOf_eq,
          beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget'
        subst hget'
        have hge := hinv acctId acct hget
        have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
        have hbal_le := acct.balance.toInt_lt
        rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      · rw [TableMap.get_upsert] at hget'
        simp only [LedgerDb.accountsRef, LedgerDb_codec_0, accounts.codec, accounts.key.keyOf_eq,
          beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget'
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
    cases (LedgerDb.accountsRef.getMap db).get acctId with
    | none => db_wp
    | some acct => db_wp

/-! ## Executable checks -/

def sampleMap : TableMap Int64 Account :=
  TableMap.ofList
    [ (1, { id := 1, name := "Alice", balance := 100, tag := some "vip" }),
      (2, { id := 2, name := "Bob", balance := 250, tag := none }),
      (3, { id := 3, name := "alicia", balance := 50, tag := some "vip" }),
      (4, { id := 4, name := "Cara", balance := 400, tag := some "std" }) ]

def testTableMap : Bool :=
  let m := sampleMap
  let nulls := m.countWhere (Pred.isNull (·.tag))
  let nonNulls := m.countWhere (Pred.isNotNull (·.tag))
  let likes := m.countWhere (Pred.like (·.name) "Ali%")
  let ilikes := m.countWhere (Pred.ilike (·.name) "ali%")
  let nes := m.countWhere (Pred.ne (·.name) "Bob")
  let anys := m.countWhere (Pred.anyOf (·.id) [1, 3])
  let total := m.sumWhere (fun _ => true) (·.balance)
  let minBal := m.minWhere (fun _ => true) (·.balance)
  let maxBal := m.maxWhere (fun _ => true) (·.balance)
  let avgBal := m.avgWhere (fun _ => true) (·.balance)
  let ordered := m.scanInOrder (fun _ => true) (fun a b => a.balance ≤ b.balance) 2
  let keyset := m.scanKeyset (fun _ => true) (fun a b => a.balance ≤ b.balance) (some (100 : Int64))
    (fun c a => c < a.balance) 2
  let locked := m.forUpdateSkipLocked (fun a => a.id != 1 && a.id != 3) (fun a b => a.id ≤ b.id) 2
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

def testDbMAndMemo : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let m : Moment := { now_ms := 12345, seed := 7 }
  let ids : Nat → Int64 := fun i => Int64.ofNat (1000 + i)
  let txn := depositTxn 1 50
  let r1 := txn.run m ids 0 init
  let (r2, memo1) := txn.runMemo m { next := 1000 } 0 init
  let (r3, _) := txn.runMemo m memo1 0 init
  let bothOk :=
    match r1, r2, r3 with
    | .ok (true, db1, 1), .ok (true, db2, 1), .ok (true, db3, 1) =>
      db1 == db2 && db2 == db3
        && (db1.accounts.get 1).map (·.balance) == some 150
        && (db1.entries.get 1000).map (·.createdAt) == some 12345
        && memo1.memo == [1000]
    | _, _, _ => false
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
  let db : Db := { tables := [(t.name, rows)] }
  let scanNull : RichScan := { table := t, conds := [(3, .isNull)], limit := 10 }
  let scanILike : RichScan :=
    { table := t, conds := [(1, .ilike "ali%")], orderBy := [{ column := 2, order := .asc }], limit := 10 }
  let scanAny : RichScan :=
    { table := t, conds := [(0, .anyOf [.int 1, .int 3])], orderBy := [{ column := 2, order := .desc }], limit := 10 }
  let scanKeyset : RichScan :=
    { table := t, orderBy := [{ column := 2 }], keyset := some { columns := [2], values := [.int 50] }, limit := 10 }
  let updRet : SqlOp := .updateWhere t [(3, .isNull)] [(2, .int 300)] true
  let delRet : SqlOp := .delete t [.int 3] true
  let sumScan : RichScan := { table := t, conds := [(3, .isNotNull)], limit := 10 }
  let sumOp : SqlOp := .aggregate sumScan .sum 2
  let nullIdxValid := t.valid
  let uniqueNullTable : Table :=
    { name := "bad_u", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "opt", ty := .text, nullable := true }],
      indexes := [{ name := "u_opt", columns := [1], unique := true }] }
  let rNull := (SqlOp.scan scanNull).apply db
  let rILike := (SqlOp.scan scanILike).apply db
  let rAny := (SqlOp.scan scanAny).apply db
  let rKeyset := (SqlOp.scan scanKeyset).apply db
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

def emailQueue : Jobs.Queue (String × Int64) :=
  { name := "email_jobs", payload := Jobs.Payload.ofJson }

def testJobsHardening : Bool :=
  let db0 : Db := Db.empty [emailQueue.table]
  -- 1. LawfulJson payload round-trip directly in Lanes.Db.Jobs
  let jobWork : String × Int64 := ("u@example.com", 42)
  let jsonRt := emailQueue.payload.decode (emailQueue.payload.encode jobWork) == some jobWork
  -- 2. Enqueue headroom: reject row with < 800 bytes headroom below Table.rowBytes_max
  let huge := String.ofList (List.replicate (Table.rowBytes_max - 500) 'a')
  let tooBig := (emailQueue.enqueue 1 "big" (huge, 1) 0).run db0
  let fitsOk := (emailQueue.enqueue 2 "small" jobWork 0).run db0
  let headroomOk := (match tooBig with | .error _ => true | .ok _ => false)
    && (match fitsOk with | .ok (.added 2, _) => true | _ => false)
  -- 3. attempts_max := 0 normalized to 1
  let cfgZero : Jobs.Config := { attempts_max := 0, lease_ms := 1000 }
  let jFresh : Jobs.Job (String × Int64) :=
    { id := 2, key := "small", work := jobWork, due_ms := 0, status := .pending, attempts := 0, lease := 0 }
  let zeroAttemptsOk := !cfgZero.spent jFresh && cfgZero.spent { jFresh with attempts := 1 }
  -- 4. Signed Int64 wraparound clamped to Int64.maxValue
  let nearMax : Int64 := Int64.maxValue - 10
  let clampedAdd := Jobs.Config.addMsSat nearMax 100 == Int64.maxValue
  let clampedLease := Jobs.Config.clampMs (2 ^ 65) == Int64.maxValue
  let periodicSafe := (cfgZero.finishedSafe nearMax { jFresh with every_ms := 1000 } .ok).due_ms == Int64.maxValue
  let budgetOk := Jobs.Config.attemptBudgetMs 5000 1200 == 3800 && Jobs.Config.attemptBudgetMs 500 900 == 0
  -- 5. Poison-pill dead-lettering in claimSafe (never aborts!)
  let corruptRow : Row :=
    [.int 99, .text "bad", .text "{not-json", .int 0, .int Jobs.Status.pending.code,
     .int 0, .int 0, .int 0, .text "", .int 0, .int 0]
  let dbPoison : Db := db0.setRows emailQueue.name [corruptRow]
  let poisonOk := match (emailQueue.claimSafe {} 99 10).run dbPoison with
    | .ok (none, db') =>
      match (db'.rows emailQueue.name).find? (emailQueue.table.hasKey [.int 99]) with
      | some r => r[4]? == some (.int Jobs.Status.failed.code) && r[8]? == some (.text "unreadable job payload")
      | none => false
    | _ => false
  -- 6. finishAllSafe per-job abort isolation
  let validJob : Jobs.Job (String × Int64) := { jFresh with id := 10, lease := 1 }
  let dbBatch : Db := db0.setRows emailQueue.name [emailQueue.toRow validJob, corruptRow]
  let batchOutcomes : List Jobs.Outcome :=
    [{ id := 99, lease := 0, verdict := .ok }, { id := 10, lease := 1, verdict := .ok }]
  let isolateOk := match (emailQueue.finishAllSafe {} 50 batchOutcomes).run dbBatch with
    | .ok ([false, true], db') =>
      match emailQueue.jobs db' with
      | [j'] => j'.id == 10 && j'.status == .done
      | _ => false
    | _ => false
  -- 7. pruneTerminalBefore deletes old terminal jobs and keeps pending jobs
  let oldDone : Jobs.Job (String × Int64) := { jFresh with id := 20, key := "k20", due_ms := 10, status := .done }
  let oldFail : Jobs.Job (String × Int64) := { jFresh with id := 21, key := "k21", due_ms := 20, status := .failed }
  let oldPend : Jobs.Job (String × Int64) := { jFresh with id := 22, key := "k22", due_ms := 5, status := .pending }
  let newDone : Jobs.Job (String × Int64) := { jFresh with id := 23, key := "k23", due_ms := 100, status := .done }
  let dbPrune : Db := db0.setRows emailQueue.name
    [emailQueue.toRow oldDone, emailQueue.toRow oldFail, emailQueue.toRow oldPend, emailQueue.toRow newDone]
  let pruneJobsOk := match (emailQueue.pruneTerminalBefore 50 10).run dbPrune with
    | .ok (2, db') =>
      let ids := (emailQueue.jobs db').map (·.id)
      ids.contains 22 && ids.contains 23 && !ids.contains 20 && !ids.contains 21
    | _ => false
  jsonRt && headroomOk && zeroAttemptsOk && clampedAdd && clampedLease
    && periodicSafe && budgetOk && poisonOk && isolateOk && pruneJobsOk

def testOncePrune : Bool :=
  let keys : Keys String := { name := "idem_keys", payload := Jobs.Payload.text }
  let db0 : Db := Db.empty [keys.table]
  let db1 := db0.setRows keys.name
    [ [.text "old1", .text "a", .int 10],
      [.text "old2", .text "b", .int 49],
      [.text "at_cut", .text "c", .int 50],
      [.text "fresh", .text "d", .int 90] ]
  let zeroOk := match (keys.pruneBefore 50 0).run db1 with
    | .ok (0, db') => (db'.rows keys.name).length == 4
    | _ => false
  let prunedOk := match (keys.pruneBefore 50 10).run db1 with
    | .ok (2, db') =>
      let rem := (db'.rows keys.name).filterMap fun r => match r with | .text k :: _ => some k | _ => none
      rem == ["at_cut", "fresh"]
    | _ => false
  zeroOk && prunedOk

def sqlParityReadTxn : QueryM LedgerDb (Option Account × Bool × List Account × Nat × Bool ×
    List Account × List Account × Int64 × Option Int64 × Option Int64 × Option (Int64 × Nat)) := do
  let a := LedgerDb.accountsRef
  let g1 ← a.get 1
  let c2 ← a.contains 2
  let many ← a.getMany [1, 3, 99]
  let wVipOrNull := accounts.col.tag.eqSome "vip" |>.or accounts.col.tag.isNull
  let wFiltered := wVipOrNull.and (accounts.col.balance.ge 50)
  let cnt ← a.countWhere wFiltered
  let ex ← a.existsWhere ((accounts.col.name.ilike "ali%").and (accounts.col.balance.lt 200))
  let ord := accounts.col.balance.asc ++ accounts.col.id.asc
  let scanned ← a.scanWhere (accounts.col.tag.isNotNull.and (accounts.col.name.ne "Cara")) ord 10
  let cursor := KeysetCursor.of2 accounts.col.balance (50 : Int64) accounts.col.id (3 : Int64)
  let paged ← a.scanKeyset WhereClause.true_ ord (some cursor) 2
  let tot ← a.sumWhere (accounts.col.id.anyOf [1, 2, 4]) accounts.col.balance
  let mn ← a.minWhere accounts.col.tag.isNotNull accounts.col.balance
  let mx ← a.maxWhere (WhereClause.not accounts.col.tag.isNull) accounts.col.balance
  let av ← a.avgWhere (accounts.col.name.like "A%") accounts.col.balance
  return (g1, c2, many, cnt, ex, scanned, paged, tot, mn, mx, av)

def sqlParityWriteTxn : TxnM LedgerDb (Bool × Bool × Option Account × Option Account ×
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
  let locked ← a.forUpdateSkipLocked (accounts.col.balance.gt 70) accounts.col.id.asc 2
  let delCnt ← a.deleteWhereCount (accounts.col.balance.le 75)
  return (okDep && insNew && !insDup, locked.length == 2, repRet, patRet, updRet, delCnt, delRet,
    locked.length, locked)

def sameRowSet (a b : List Row) : Bool :=
  a.length == b.length && a.all (b.contains ·) && b.all (a.contains ·)

def testRunViaSqlParity : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let rawInit : Db := LedgerDb.toRawDb init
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
      let rawP := LedgerDb.toRawDb dbP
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
    attempts_max := 3, backoff_ms := 10, backoffMax_ms := 25, deadline_ms := some 100 }
  let s0 : CallFlow.RetryState := { started_ms := 1000 }
  let d1 := CallFlow.decide cfg s0 1005 0 (.conflict : Attempt Nat)
  let ok1 := match d1 with
    | .retry w s1 => w == 5 && s1.attempt == 1
    | .done _ => false
  let s1 : CallFlow.RetryState := { started_ms := 1000, attempt := 1 }
  let d2 := CallFlow.decide cfg s1 1020 3 (.dropped : Attempt Nat)
  let ok2 := match d2 with
    | .retry w s2 => w ≤ cfg.backoffMax_ms && w == 13 && s2.attempt == 2
    | .done _ => false
  -- At the attempts_max bound: 3rd attempt (attempt := 2) ends instead of retrying.
  let sAtBound : CallFlow.RetryState := { started_ms := 1000, attempt := cfg.attempts_max - 1 }
  let dBound := CallFlow.decide cfg sAtBound 1030 0 (.conflict : Attempt Nat)
  let okBound := match dBound with
    | .done (.failed .conflict) => true
    | _ => false
  -- Exponential wait past backoffMax_ms is clamped to backoffMax_ms.
  let bigCfg : CallFlow.Config := { attempts_max := 10, backoff_ms := 20, backoffMax_ms := 30 }
  let dCap := CallFlow.decide bigCfg { started_ms := 0, attempt := 5 } 0 15 (.conflict : Attempt Nat)
  let okCap := match dCap with
    | .retry w _ => w == bigCfg.backoffMax_ms
    | .done _ => false
  -- Deadline expiry stops retrying even with attempts remaining.
  let dExp := CallFlow.decide cfg s0 1100 0 (.conflict : Attempt Nat)
  let okExp := match dExp with
    | .done (.failed .conflict) => true
    | _ => false
  -- Committed and unknown never retry.
  let okDone :=
    (CallFlow.decide cfg s0 1000 0 (.committed 7) == .done (.committed 7))
      && (CallFlow.decide cfg s0 1000 0 (.unknown : Attempt Nat) == .done .unknown)
  -- Lazy retry-memoized freshId: record once, replay same id on retry.
  let sRec := CallFlow.recordId s0 42
  let okMemo := (CallFlow.takeId s0 0 == none) && (CallFlow.takeId sRec 0 == some 42)
  let okSqlState := CallFlow.isSerializationFailure "40001"
    && CallFlow.isSerializationFailure "40P01" && !CallFlow.isSerializationFailure "23505"
  let okClamp := CallFlow.clampUInt32 50 == 50 && CallFlow.clampUInt32 (2 ^ 40) == 4294967295
  let defaultBounds := ({} : CallFlow.Config).attempts_max == 5
    && ({} : CallFlow.Config).backoffMax_ms == 200
  ok1 && ok2 && okBound && okCap && okExp && okDone && okMemo && okSqlState && okClamp && defaultBounds

def rawTotalQuery : RawQuery LedgerDb String Int64 where
  tables := [accounts.table.name]
  sql := "SELECT COALESCE(SUM(balance), 0) FROM accounts WHERE balance >= $1"
  params := [.int 100]
  decode rows :=
    match rows with
    | [[.int total]] => .ok total
    | _ => .error "expected single int row"
  spec db :=
    .ok ((db.accounts.rows.filter (·.balance ≥ 100)).foldl (fun acc a => acc + a.balance) 0)

def testRawSql : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let rawInit : Db := LedgerDb.toRawDb init
  let pureRes := match rawTotalQuery.spec init with
    | .ok 750 => true
    | _ => false
  let opValid := (SqlOp.rawRead ["accounts"] "SELECT 1" []).valid
    && !(SqlOp.rawRead ["BadTable"] "SELECT 1" []).valid
    && !(SqlOp.rawRead ["accounts"] "" []).valid
    && !(SqlOp.rawRead ["accounts"] "SELECT '\x00'" []).valid
    && !(SqlOp.rawRead ["accounts"] "SELECT $1" [.text "a\x00b"]).valid
  let opMeta := (SqlOp.rawRead ["accounts"] "SELECT 1" []).table? == none
    && !(SqlOp.rawRead ["accounts"] "SELECT 1" []).writes
  let execErr := match SqlOp.exec rawInit (.rawRead ["accounts"] "SELECT 1" []) with
    | .error _ => true
    | .ok _ => false
  pureRes && opValid && opMeta && execErr

/-! ## Typed abort `E` (`TxnME`, `wpResult`, `mapError`, `TypedRunnerE`) -/

inductive TransferErr where
  | missingAccount (id : Int64)
  | insufficientFunds (have_ need : Int64)
  deriving DecidableEq, Repr

def withdrawTxn (acctId amount : Int64) : TxnME LedgerDb TransferErr Int64 := do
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
  cases hget : (LedgerDb.accountsRef.getMap db).get acctId with
  | none =>
    db_wp
    exact Or.inl trivial
  | some acct =>
    db_wp
    refine (TableRef.wpResult_patch ..).mpr ?_
    refine ⟨fun _ => Or.inr ⟨acct, hget, rfl⟩, fun _ => ?_⟩
    rw [LedgerDb.accountsRef_getMap] at hget
    unfold TableRef.patchMap
    simp only [TableRef.clashes_eq_false_of_no_unique (t := LedgerDb.accountsRef) (by decide),
      Bool.false_eq_true, ↓reduceIte, LedgerDb.accountsRef_setMap, LedgerDb.accountsRef_getMap,
      hget, TableMap.get_upsert, beq_self_eq_true, Option.map_some]
    rfl

inductive TransferCmd : Type → Type where
  | withdraw (acctId amount : Int64) : TransferCmd Int64

def testTypedAbort : Bool :=
  let init : LedgerDb := { accounts := sampleMap, entries := {} }
  let m : Moment := { now_ms := 100, seed := 1 }
  let runner : TypedRunnerE LedgerDb TransferErr TransferCmd :=
    { handler := { run := fun | .withdraw id amt => withdrawTxn id amt }, db := init }
  let (out1, r1) := runner.exec m (.withdraw 1 500)
  let (out2, r2) := r1.exec m (.withdraw 999 10)
  let (out3, r3) := r2.exec m (.withdraw 1 40)
  let mapped := ((withdrawTxn 1 500).mapError (fun e => s!"err:{reprStr e}")).run m (fun _ => 0) 0 init
  out1 == .aborted (.insufficientFunds 100 500)
    && r1.db == init
    && out2 == .aborted (.missingAccount 999)
    && r2.db == init
    && out3 == .ok 60
    && (r3.db.accounts.get 1).map (·.balance) == some 60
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
  users : Int64 => UniqUser := uniq_users

def uniqClashTxn : TxnM UniqDb (Bool × Bool × Bool × Bool × Option UniqUser × Bool × Option UniqUser × List UniqUser × Nat) := do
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
  let uRaw : Db := UniqDb.toRawDb uInit
  let m : Moment := { now_ms := 1, seed := 1 }
  let rPure := uniqClashTxn.run m (fun _ => 0) 0 uInit
  let rSql := uniqClashTxn.runViaSql m (fun _ => 0) 0 uRaw
  let uniqParity := match rPure, rSql with
    | .ok (resP, dbP, _), .ok (resS, rawS, _) =>
      resP == resS
        && resP == (true, false, false, false, none, false, none, [], 0)
        && sameRowSet ((UniqDb.toRawDb dbP).rows "uniq_users") (rawS.rows "uniq_users")
    | _, _ => false
  -- 2. Linear-time DP matchLikeChars does not blow up on adversarial repeated-% pattern
  let adversarialText := String.ofList (List.replicate 80 'a')
  let adversarialPat := String.join (List.replicate 25 "%a") ++ "%b"
  let likeLinear := !sqlLike adversarialText adversarialPat
    && sqlLike "hello_world" "hello\\_world" == false
    && sqlLike "hello\\world" "hello\\world" == true
  -- 3. RichScan.valid rejects nullable columns in KeysetBound while accepting non-null columns
  let ksNullBad : RichScan :=
    { table := accounts.table, keyset := some { columns := [3], values := [.text "vip"] }, limit := 10 }
  let ksNonNullOk : RichScan :=
    { table := accounts.table, keyset := some { columns := [2], values := [.int 50] }, limit := 10 }
  let keysetValidOk := !ksNullBad.valid && ksNonNullOk.valid
  -- 4. ColOf.anyOf caps to Scan.in_max (512) so SqlWhere.valid holds
  let bigIds := (List.range 600).map Int64.ofNat
  let bigClause := accounts.col.id.anyOf bigIds
  let anyOfCapOk := bigClause.sql.valid accounts.table
    && bigClause.eval { id := 0, name := "", balance := 0 }
    && bigClause.eval { id := 511, name := "", balance := 0 }
    && !bigClause.eval { id := 512, name := "", balance := 0 }
  uniqParity && likeLinear && keysetValidOk && anyOfCapOk

def tests : List (String × Bool) :=
  [ ("TableMap: relational ops, predicates, aggregates, keyset, skipLocked, returning", testTableMap),
    ("DbM & lanes_data schema: pipelined both, freshId retry memoization, query & DDL", testDbMAndMemo),
    ("DbM.runViaSql parity: SQL-executable ReadOp/WriteOp matches TableMap semantics", testRunViaSqlParity),
    ("SqlOp & Columns: rich SQL predicates, orderBy, keyset, returning, aggregates, nullable index", testRichSqlOp),
    ("CallFlow: retry/backoff/deadline/IdMemo/clampUInt32 and attempts_max/backoffMax_ms bounds", testCallFlow),
    ("RawQuery: standalone read-only SQL escape hatch with mandatory table list and pure spec", testRawSql),
    ("DbM typed abort E: TxnME/wpResult/mapError/TypedRunnerE roll back cleanly with domain error", testTypedAbort),
    ("DbM audit regressions: unique secondary index parity, DP LIKE, nullable keyset guard, anyOf 512 cap", testAuditRegressions),
    ("Jobs hardening: LawfulJson payload, headroom, attemptsMax, saturating Int64, poison-pill, isolation, prune",
      testJobsHardening),
    ("Once.Keys: byCreated secondary index and pruneBefore TTL retention", testOncePrune) ]

end LanesTests.DbM
