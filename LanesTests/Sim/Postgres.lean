/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Services.Postgres
public import LanesTests.Sim.Loop

/-!
Deterministic simulation tests for the PostgreSQL driver (`LanesTests.Sim.Postgres`):
Drives the real `Postgres.Core` and `Postgres.Wire` code over `SimWorld` (`LanesTests.Sim.Loop`)
against an in-memory wire-protocol fake PostgreSQL server backed directly by `Sql.Op.exec`
(zero SQL parser, zero OS threads, 100% deterministic and replayable by seed).

Closes all 6 previously untested PostgreSQL driver items in `TRUST.md`:
1. A send that fails while its read stays open (`SimWorld.breakWrite`).
2. A connection lost after `COMMIT` is sent (`Outcome.unknown`, never `.failed`, never retried).
3. Request deadlines (`timeout_ms` + out-of-band `CancelRequest`, including blackholed cancel-socket
   reaping via `Core.wakeAt`) and connection-open deadlines (`connectTimeout_ms` + HA failover).
4. Pool refusal (`waiting_max`) and checkout expiry (`checkout_ms`).
5. A fetch of ids (`DbM.freshId` / `nextval`) that fails (both pre-tx and in-tx, plus `source = none`).
6. SCRAM-SHA-256 authentication (valid handshake and forged server signature rejection).
Plus stale prepared statements (`26000`), partial frames / `moreReadable` (`readRoundsMax = 16`),
and 30-seed concurrent swarm chaos checking continuous FD, pool, and balance-conservation invariants.
-/

@[expose] public section

namespace LanesTests.Sim.Postgres

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Sql Lanes.Postgres Lanes.Runtime

/-! ## Simulated Ledger Schema & Transactions -/

lanes_data structure SimAccount where
  id : Int64
  balance : Int64
  deriving DecidableEq, Repr
  table sim_accounts key id

lanes_data structure SimEntry where
  id : Int64
  fromAcct : Int64
  toAcct : Int64
  amount : Int64
  deriving DecidableEq, Repr
  table sim_entries key id

lanes_data schema SimLedgerDb where
  sim_accounts
  sim_entries

private def acctTable : Sql.Table := SimLedgerDb.sim_accountsRef.table
private def entryTable : Sql.Table := SimLedgerDb.sim_entriesRef.table

private def readBalance (acctId : Int64) : QueryM SimLedgerDb String (Option Int64) := do
  return (← SimLedgerDb.sim_accountsRef.get acctId).map (·.balance)

private def readTwoBalances (a b : Int64) :
    QueryM SimLedgerDb String (Option Int64 × Option Int64) := do
  let (ra, rb) ← DbM.both (SimLedgerDb.sim_accountsRef.get a) (SimLedgerDb.sim_accountsRef.get b)
  return (ra.map (·.balance), rb.map (·.balance))

/-- Transfer `amount` from `fromId` to `toId` using 1-RTT `DbM.both` pipelining. -/
private def transferTxn (fromId toId amount : Int64) : TxnM SimLedgerDb String Bool := do
  if amount.toInt ≤ 0 || fromId == toId then return false
  let (from?, to?) ← DbM.liftQuery (DbM.both
    (SimLedgerDb.sim_accountsRef.get fromId)
    (SimLedgerDb.sim_accountsRef.get toId))
  match from?, to? with
  | some a, some b =>
    if a.balance.toInt < amount.toInt then return false
    let _ ← SimLedgerDb.sim_accountsRef.upsert { a with balance := a.balance - amount }
    let _ ← SimLedgerDb.sim_accountsRef.upsert { b with balance := b.balance + amount }
    return true
  | _, _ => return false

/-- Transfer + record an audit entry using `DbM.freshId` INSIDE the transaction (`idsInTx`). -/
private def transferWithFreshId (fromId toId amount : Int64) : TxnM SimLedgerDb String (Option Int64) := do
  if amount.toInt ≤ 0 || fromId == toId then return none
  let (from?, to?) ← DbM.liftQuery (DbM.both
    (SimLedgerDb.sim_accountsRef.get fromId)
    (SimLedgerDb.sim_accountsRef.get toId))
  match from?, to? with
  | some a, some b =>
    if a.balance.toInt < amount.toInt then return none
    let eid ← DbM.freshId
    let _ ← SimLedgerDb.sim_accountsRef.upsert { a with balance := a.balance - amount }
    let _ ← SimLedgerDb.sim_accountsRef.upsert { b with balance := b.balance + amount }
    let _ ← SimLedgerDb.sim_entriesRef.insert { id := eid, fromAcct := fromId, toAcct := toId, amount }
    return some eid
  | _, _ => return none

/-- Call `DbM.freshId` BEFORE any SQL statement (pre-tx `.ids` path), then insert an entry. -/
private def freshIdFirstTxn (fromId toId amount : Int64) : TxnM SimLedgerDb String Int64 := do
  let eid ← DbM.freshId
  let _ ← SimLedgerDb.sim_entriesRef.insert { id := eid, fromAcct := fromId, toAcct := toId, amount }
  return eid

private def initialSqlState (numAccounts : Nat := 4) (initBal : Int64 := 1000) : Sql.State := Id.run do
  let mut st := Sql.State.empty [acctTable, entryTable]
  for i in [0:numAccounts] do
    let row : Sql.Row := [.int (Int64.ofNat (i + 1)), .int initBal]
    match Sql.Op.exec st (.insert acctTable row) with
    | .ok (_, st') => st := st'
    | .error _ => pure ()
  return st

private def totalBalance (st : Sql.State) : Int :=
  (st.rows acctTable.name).foldl (init := 0) fun acc row =>
    match row[1]? with
    | some (Sql.Value.int b) => acc + b.toInt
    | _ => acc

/-! ## Zero-Parser `StmtRegistry` (`sqlOpStatement` → `Sql.Op.exec`) -/

private abbrev StmtHandler := List (Option String) → Option Sql.Op

private def decodeIntParam (p? : Option String) : Option Int64 :=
  p?.bind Lanes.Postgres.Sql.decodeInt

private def decodeNatParam (p? : Option String) : Option Nat :=
  p?.bind String.toNat?

private def buildStmtRegistry : Std.HashMap String StmtHandler := Id.run do
  let mut m : Std.HashMap String StmtHandler := {}
  let acctT := acctTable
  let entryT := entryTable
  let dummyAcctRow : Sql.Row := [.int 0, .int 0]
  let dummyEntryRow : Sql.Row := [.int 0, .int 0, .int 0, .int 0]

  -- sim_accounts: get
  let getAcctSql := (Lanes.Postgres.Sql.sqlOpStatement (.get acctT [.int 0])).sql
  m := m.insert getAcctSql fun ps => do
    let id ← decodeIntParam (ps.getD 0 none)
    return .get acctT [.int id]

  -- sim_accounts: scan (no where, no keyset, with limit)
  let scanAcctSql := (Lanes.Postgres.Sql.sqlOpStatement (.scan { table := acctT, limit := 16 })).sql
  m := m.insert scanAcctSql fun ps => do
    let lim ← decodeNatParam (ps.getD 0 none)
    return .scan { table := acctT, limit := lim }

  -- sim_accounts: insert
  let insAcctSql := (Lanes.Postgres.Sql.sqlOpStatement (.insert acctT dummyAcctRow)).sql
  m := m.insert insAcctSql fun ps => do
    let id ← decodeIntParam (ps.getD 0 none)
    let bal ← decodeIntParam (ps.getD 1 none)
    return .insert acctT [.int id, .int bal]

  -- sim_accounts: upsert
  let upsAcctSql := (Lanes.Postgres.Sql.sqlOpStatement (.upsert acctT dummyAcctRow)).sql
  m := m.insert upsAcctSql fun ps => do
    let id ← decodeIntParam (ps.getD 0 none)
    let bal ← decodeIntParam (ps.getD 1 none)
    return .upsert acctT [.int id, .int bal]

  -- sim_accounts: update (returning := false)
  -- Non-key columns come first ($1 = balance), then key columns ($2 = id)
  let updAcctSql := (Lanes.Postgres.Sql.sqlOpStatement (.update acctT dummyAcctRow false)).sql
  m := m.insert updAcctSql fun ps => do
    let bal ← decodeIntParam (ps.getD 0 none)
    let id ← decodeIntParam (ps.getD 1 none)
    return .update acctT [.int id, .int bal] false

  -- sim_entries: get
  let getEntrySql := (Lanes.Postgres.Sql.sqlOpStatement (.get entryT [.int 0])).sql
  m := m.insert getEntrySql fun ps => do
    let id ← decodeIntParam (ps.getD 0 none)
    return .get entryT [.int id]

  -- sim_entries: insert
  let insEntrySql := (Lanes.Postgres.Sql.sqlOpStatement (.insert entryT dummyEntryRow)).sql
  m := m.insert insEntrySql fun ps => do
    let id ← decodeIntParam (ps.getD 0 none)
    let f ← decodeIntParam (ps.getD 1 none)
    let t ← decodeIntParam (ps.getD 2 none)
    let amt ← decodeIntParam (ps.getD 3 none)
    return .insert entryT [.int id, .int f, .int t, .int amt]

  return m

private def stmtRegistry : Std.HashMap String StmtHandler := buildStmtRegistry

/-! ## Wire-Protocol Fake PostgreSQL Server -/

private def pgFrame (m : Backend) : ByteArray := m.encode

private def pgError (code : String) (msg : String := "sim error") : ByteArray :=
  pgFrame (.errorResponse [
    { code := 83, value := "ERROR" },
    { code := 67, value := code },
    { code := 77, value := msg }
  ])

private def pgCol (name : String) : Lanes.Postgres.Column :=
  { name, type := 25, size := 65535, modifier := 4294967295 }

private def encodeRowBytes (row : Sql.Row) : List (Option ByteArray) :=
  row.map fun v => (Lanes.Postgres.Sql.param v).map String.toUTF8

private def encodeSqlResult (op : Sql.Op) (res : Sql.Result) : ByteArray :=
  match res with
  | .row none =>
    let cols := op.table.columns.map fun c => pgCol c.name
    pgFrame (.rowDescription cols) ++ pgFrame (.commandComplete "SELECT 0")
  | .row (some r) =>
    let cols := op.table.columns.map fun c => pgCol c.name
    pgFrame (.rowDescription cols) ++ pgFrame (.dataRow (encodeRowBytes r)) ++ pgFrame (.commandComplete "SELECT 1")
  | .rows rs =>
    let cols := op.table.columns.map fun c => pgCol c.name
    let init := pgFrame (.rowDescription cols)
    let withRows := rs.foldl (fun acc r => acc ++ pgFrame (.dataRow (encodeRowBytes r))) init
    withRows ++ pgFrame (.commandComplete s!"SELECT {rs.length}")
  | .bool false =>
    pgFrame (.rowDescription [pgCol "ok"]) ++ pgFrame (.commandComplete "INSERT 0 0")
  | .bool true =>
    pgFrame (.rowDescription [pgCol "ok"]) ++ pgFrame (.dataRow [some "1".toUTF8])
      ++ pgFrame (.commandComplete "INSERT 0 1")
  | .count n =>
    pgFrame (.rowDescription [pgCol "count"]) ++ pgFrame (.dataRow [some (toString n).toUTF8])
      ++ pgFrame (.commandComplete "SELECT 1")
  | .agg _ =>
    pgFrame (.rowDescription [pgCol "agg"]) ++ pgFrame (.commandComplete "SELECT 0")
  | .groupCounts gs =>
    let init := pgFrame (.rowDescription [pgCol "key", pgCol "count"])
    let withRows := gs.foldl (fun acc (v, n) =>
      acc ++ pgFrame (.dataRow [(Lanes.Postgres.Sql.param v).map String.toUTF8, some (toString n).toUTF8])) init
    withRows ++ pgFrame (.commandComplete s!"SELECT {gs.length}")

private inductive PgAuthMode where
  | trust
  | scram (password : String)
  | scramForged (password : String)
  deriving DecidableEq, Repr

private structure PgFaultConfig where
  conflictRate : Nat := 0
  dropMidQueryRate : Nat := 0
  dropAfterCommitRate : Nat := 0
  dropAfterCommitOnce : Bool := false
  breakWriteAfterFirstReply : Bool := false
  stalePreparedOnce : Bool := false
  failSeqOnce : Bool := false
  failSeqAlways : Bool := false
  responseDelayMs : Nat := 0
  maxChunkBytes : Option Nat := none
  deriving Inhabited

private structure PgEndpointConfig where
  auth : PgAuthMode := .trust
  standby : Bool := false
  readOnly : Bool := false
  faults : PgFaultConfig := {}
  deriving Inhabited

private inductive PgConnPhase where
  | startup
  | saslInitial
  | saslResponse
  | ready
  | closed
  deriving DecidableEq, Repr

private structure PgBackendConn where
  connId : Nat
  endpointKey : String
  pid : Nat
  secret : Nat
  phase : PgConnPhase := .startup
  inBuf : ByteArray := .empty
  outQueue : ByteArray := .empty
  deliverAtMs : Nat := 0
  status : TxStatus := .idle
  txState : Option Sql.State := none
  txBaseVersion : Nat := 0
  txWrote : Bool := false
  skipping : Bool := false
  unnamedSql : Option String := none
  namedStmts : Std.HashMap String String := {}
  boundSql : Option String := none
  boundParams : List (Option String) := []
  clientNonce : String := ""
  serverFirst : String := ""
  binding : Scram.Binding := .none
  repliesSent : Nat := 0
  wroteBrokenTriggered : Bool := false
  dropAfterFlush : Bool := false

private structure FakePgServer where
  world : IO.Ref SimWorld
  endpoints : IO.Ref (Std.HashMap String PgEndpointConfig)
  db : IO.Ref Sql.State
  version : IO.Ref Nat
  seq : Lanes.Postgres.Sql.Sequence := { name := "lanes_ids", block := 4 }
  nextSeqVal : IO.Ref Nat
  conns : IO.Ref (Std.HashMap Nat PgBackendConn)
  nextPid : IO.Ref Nat
  cancelsReceived : IO.Ref (Array (Nat × Nat))
  commitsApplied : IO.Ref Nat
  oneShotDropCommitUsed : IO.Ref Bool
  oneShotStaleUsed : IO.Ref Bool
  oneShotFailSeqUsed : IO.Ref Bool

private def FakePgServer.new (world : IO.Ref SimWorld) (initDb : Sql.State)
    (endpoints : List (ByteArray × UInt16 × PgEndpointConfig))
    (seq : Lanes.Postgres.Sql.Sequence := { name := "lanes_ids", block := 4 }) : BaseIO FakePgServer := do
  let mut epMap : Std.HashMap String PgEndpointConfig := {}
  for (addr, port, cfg) in endpoints do
    epMap := epMap.insert (SimWorld.addrKey addr port) cfg
  return {
    world
    endpoints := ← IO.mkRef epMap
    db := ← IO.mkRef initDb
    version := ← IO.mkRef 1
    seq
    nextSeqVal := ← IO.mkRef 1
    conns := ← IO.mkRef {}
    nextPid := ← IO.mkRef 100
    cancelsReceived := ← IO.mkRef #[]
    commitsApplied := ← IO.mkRef 0
    oneShotDropCommitUsed := ← IO.mkRef false
    oneShotStaleUsed := ← IO.mkRef false
    oneShotFailSeqUsed := ← IO.mkRef false
  }

private def readU32BE (b : ByteArray) (off : Nat) : Option Nat :=
  match b[off]?, b[off + 1]?, b[off + 2]?, b[off + 3]? with
  | some a, some c, some d, some e =>
    some (((a.toNat * 256 + c.toNat) * 256 + d.toNat) * 256 + e.toNat)
  | _, _, _, _ => none

private def extractClientNonce (data : ByteArray) : Option String := do
  let s ← String.fromUTF8? data
  let parts := s.splitOn ",r="
  if parts.length < 2 then none
  else some (parts.tail!.head!)

private def extractBinding (data : ByteArray) : Option Scram.Binding := do
  let s ← String.fromUTF8? data
  if s.startsWith "n,," then some .none
  else if s.startsWith "y,," then some .unoffered
  else none

private def pgSalt : ByteArray := ByteArray.mk #[11, 22, 33, 44, 55, 66, 77, 88]

private def welcomeBytes (pid secret : Nat) : ByteArray :=
  pgFrame .authOk
    ++ pgFrame (.parameterStatus "server_version" "16.0")
    ++ pgFrame (.backendKeyData pid secret)
    ++ pgFrame (.readyForQuery .idle)

private def FakePgServer.execStatement (srv : FakePgServer) (ep : PgEndpointConfig)
    (conn : PgBackendConn) (sql : String) (params : List (Option String)) :
    BaseIO (PgBackendConn × ByteArray × Bool) := do
  -- Handle BEGIN
  if sql.startsWith "BEGIN" then
    let st ← srv.db.get
    let ver ← srv.version.get
    return ({ conn with status := .inTx, txState := some st, txBaseVersion := ver, txWrote := false },
      pgFrame (.commandComplete "BEGIN"), false)
  -- Handle COMMIT
  if sql == "COMMIT" then
    match conn.status with
    | .inTx =>
      let conflict ← SimWorld.chance srv.world ep.faults.conflictRate 100
      let curVer ← srv.version.get
      let ssiConflict := conn.txWrote && curVer != conn.txBaseVersion
      if conflict || ssiConflict then
        return ({ conn with status := .idle, txState := none, txWrote := false },
          pgError "40001" "could not serialize access", false)
      if let some st' := conn.txState then
        if conn.txWrote then
          srv.db.set st'
          srv.version.modify (· + 1)
      srv.commitsApplied.modify (· + 1)
      -- Check mid-COMMIT drop fault (commits FIRST, then drops before CommandComplete!)
      let dropUsed ← srv.oneShotDropCommitUsed.get
      let dropOnce ←
        if ep.faults.dropAfterCommitOnce && !dropUsed then
          srv.oneShotDropCommitUsed.set true
          pure true
        else pure false
      let dropRand ← SimWorld.chance srv.world ep.faults.dropAfterCommitRate 100
      if dropOnce || dropRand then
        return ({ conn with status := .idle, txState := none, txWrote := false, phase := .closed },
          .empty, true)
      return ({ conn with status := .idle, txState := none, txWrote := false },
        pgFrame (.commandComplete "COMMIT"), false)
    | .failed =>
      return ({ conn with status := .idle, txState := none, txWrote := false },
        pgFrame (.commandComplete "ROLLBACK"), false)
    | .idle =>
      return (conn, pgFrame (.commandComplete "COMMIT"), false)
  -- Handle ROLLBACK
  if sql == "ROLLBACK" then
    return ({ conn with status := .idle, txState := none, txWrote := false },
      pgFrame (.commandComplete "ROLLBACK"), false)
  -- In failed tx, reject statements until ROLLBACK
  if conn.status == .failed then
    return ({ conn with skipping := true }, pgError "25P02" "current transaction is aborted", false)
  -- Random mid-query drop
  if ← SimWorld.chance srv.world ep.faults.dropMidQueryRate 100 then
    return ({ conn with status := .idle, txState := none, txWrote := false, phase := .closed },
      .empty, true)
  -- ServerState HA probe
  if sql == ServerState.query then
    let standbyStr := if ep.standby then "t" else "f"
    let roStr := if ep.readOnly then "on" else "off"
    let bytes :=
      pgFrame (.rowDescription [pgCol "pg_is_in_recovery", pgCol "transaction_read_only"])
        ++ pgFrame (.dataRow [some standbyStr.toUTF8, some roStr.toUTF8])
        ++ pgFrame (.commandComplete "SELECT 1")
    return (conn, bytes, false)
  -- Sequence nextval
  if sql == srv.seq.next.sql then
    let failSeqUsed ← srv.oneShotFailSeqUsed.get
    let failOnce ←
      if ep.faults.failSeqOnce && !failSeqUsed then
        srv.oneShotFailSeqUsed.set true
        pure true
      else pure false
    if ep.faults.failSeqAlways || failOnce then
      let nextStatus := if conn.status == .inTx then .failed else conn.status
      return ({ conn with status := nextStatus, skipping := true },
        pgError "53300" "too many connections for sequence", false)
    let v ← srv.nextSeqVal.modifyGet fun n => (n, n + srv.seq.block)
    let bytes :=
      pgFrame (.rowDescription [pgCol "nextval"])
        ++ pgFrame (.dataRow [some (toString v).toUTF8])
        ++ pgFrame (.commandComplete "SELECT 1")
    return (conn, bytes, false)
  -- Large synthetic query for `readRoundsMax = 16` / `moreReadable` testing (60 rows × ~90B ≈ 5.5KB)
  if sql == "SELECT big_payload" then
    let payload := String.ofList (List.replicate 80 'x')
    let mut bytes := pgFrame (.rowDescription [pgCol "p"])
    for _ in [0:60] do
      bytes := bytes ++ pgFrame (.dataRow [some payload.toUTF8])
    bytes := bytes ++ pgFrame (.commandComplete "SELECT 60")
    return (conn, bytes, false)
  -- Zero-parser Sql.Op.exec via StmtRegistry
  match stmtRegistry[sql]? with
  | some mkOp =>
    match mkOp params with
    | some op =>
      let curDb ← match conn.txState with
        | some s => pure s
        | none => srv.db.get
      match Sql.Op.exec curDb op with
      | .ok (res, nextDb) =>
        let conn' :=
          if conn.status == .inTx then
            { conn with txState := some nextDb, txWrote := conn.txWrote || op.writes }
          else conn
        if conn.status != .inTx && op.writes then
          srv.db.set nextDb
          srv.version.modify (· + 1)
        return (conn', encodeSqlResult op res, false)
      | .error msg =>
        let nextStatus := if conn.status == .inTx then .failed else conn.status
        return ({ conn with status := nextStatus, skipping := true }, pgError "22000" msg, false)
    | none =>
      let nextStatus := if conn.status == .inTx then .failed else conn.status
      return ({ conn with status := nextStatus, skipping := true }, pgError "22P02" "bad params", false)
  | none =>
    let nextStatus := if conn.status == .inTx then .failed else conn.status
    return ({ conn with status := nextStatus, skipping := true }, pgError "42601" s!"unregistered sql: {sql}", false)

private def FakePgServer.handleMessage (srv : FakePgServer) (ep : PgEndpointConfig)
    (conn : PgBackendConn) (msg : Frontend) : BaseIO (PgBackendConn × ByteArray × Bool) := do
  match conn.phase, msg with
  | .startup, .startup _ =>
    match ep.auth with
    | .trust =>
      return ({ conn with phase := .ready }, welcomeBytes conn.pid conn.secret, false)
    | .scram _ | .scramForged _ =>
      return ({ conn with phase := .saslInitial }, pgFrame (.authSasl ["SCRAM-SHA-256"]), false)
  | .saslInitial, .saslInitial _ data =>
    match extractBinding data, extractClientNonce data with
    | some binding, some cnonce =>
      let sFirst := s!"r={cnonce}srv{conn.pid},s={Base64.encode .std pgSalt},i=2"
      return ({ conn with phase := .saslResponse, binding, clientNonce := cnonce, serverFirst := sFirst },
        pgFrame (.authSaslContinue sFirst.toUTF8), false)
    | _, _ =>
      return ({ conn with phase := .closed }, pgError "28000" "bad sasl initial", true)
  | .saslResponse, .saslResponse data =>
    let pw := match ep.auth with | .scram p | .scramForged p => p | .trust => ""
    match Scram.respond conn.binding "" pw conn.clientNonce conn.serverFirst 4 with
    | .ok (final, sig) =>
      if data != final.toUTF8 then
        return ({ conn with phase := .closed }, pgError "28P01" "invalid password", true)
      let sig' := match ep.auth with
        | .scramForged _ => Sha256.hash sig
        | _ => sig
      let out := pgFrame (.authSaslFinal ("v=" ++ Base64.encode .std sig').toUTF8)
        ++ welcomeBytes conn.pid conn.secret
      return ({ conn with phase := .ready }, out, false)
    | .error _ =>
      return ({ conn with phase := .closed }, pgError "28000" "scram error", true)
  | .ready, .query sql =>
    let (conn', bytes, drop) ← srv.execStatement ep conn sql []
    if drop then return (conn', .empty, true)
    return (conn', bytes ++ pgFrame (.readyForQuery conn'.status), false)
  | .ready, .parse name sql _ =>
    if conn.skipping then return (conn, .empty, false)
    if conn.status == .failed then
      return ({ conn with skipping := true }, pgError "25P02" "failed tx", false)
    if name == "" then
      return ({ conn with unnamedSql := some sql }, pgFrame .parseComplete, false)
    else if conn.namedStmts.contains name then
      let nextStatus := if conn.status == .inTx then .failed else conn.status
      return ({ conn with status := nextStatus, skipping := true }, pgError "42P05" "duplicate stmt", false)
    else
      return ({ conn with namedStmts := conn.namedStmts.insert name sql }, pgFrame .parseComplete, false)
  | .ready, .bind _ name _ params _ =>
    if conn.skipping then return (conn, .empty, false)
    -- Optional one-shot stale prepared statement fault (26000)
    let staleUsed ← srv.oneShotStaleUsed.get
    if name != "" && ep.faults.stalePreparedOnce && !staleUsed then
      if conn.namedStmts.contains name && conn.repliesSent > 0 then
        srv.oneShotStaleUsed.set true
        let nextStatus := if conn.status == .inTx then .failed else conn.status
        return ({ conn with status := nextStatus, skipping := true, namedStmts := conn.namedStmts.erase name },
          pgError "26000" "prepared statement does not exist", false)
    let sql? := if name == "" then conn.unnamedSql else conn.namedStmts[name]?
    match sql? with
    | none =>
      let nextStatus := if conn.status == .inTx then .failed else conn.status
      return ({ conn with status := nextStatus, skipping := true },
        pgError "26000" "prepared statement does not exist", false)
    | some sql =>
      let decodedParams := params.map fun p? => p?.bind String.fromUTF8?
      return ({ conn with boundSql := some sql, boundParams := decodedParams }, pgFrame .bindComplete, false)
  | .ready, .describe .. =>
    if conn.skipping then return (conn, .empty, false)
    return (conn, .empty, false)
  | .ready, .close isPortal name =>
    if conn.skipping then return (conn, .empty, false)
    let conn' := if isPortal then conn else { conn with namedStmts := conn.namedStmts.erase name }
    return (conn', pgFrame .closeComplete, false)
  | .ready, .execute _ _ =>
    if conn.skipping then return (conn, .empty, false)
    let sql := conn.boundSql.getD ""
    srv.execStatement ep conn sql conn.boundParams
  | .ready, .sync =>
    let conn' := { conn with
      skipping := false
      unnamedSql := none
      boundSql := none
      boundParams := []
      repliesSent := conn.repliesSent + 1 }
    return (conn', pgFrame (.readyForQuery conn'.status), false)
  | .ready, .terminate =>
    return ({ conn with phase := .closed, status := .idle, txState := none }, .empty, true)
  | _, _ =>
    return ({ conn with phase := .closed }, pgError "08P01" "protocol violation", true)

private def FakePgServer.nextDeliveryAt (srv : FakePgServer) : BaseIO (Option Nat) := do
  let conns ← srv.conns.get
  let mut best : Option Nat := none
  for (_, c) in conns.toList do
    if !c.outQueue.isEmpty then
      best := match best with
        | none => some c.deliverAtMs
        | some b => some (min b c.deliverAtMs)
  return best

/-- Advance the fake PG server: accept new outbound connections, process incoming PG v3 frames,
handle out-of-band `CancelRequest`s, and flush due backend bytes (respecting `responseDelayMs` and
`maxChunkBytes`). Returns `true` if any work was performed. -/
private def FakePgServer.step (srv : FakePgServer) : BaseIO Bool := do
  let mut didWork := false
  let now ← SimWorld.now srv.world
  let epMap ← srv.endpoints.get

  -- 1. Accept any newly dialed outbound connections
  for (cid, addr, port) in ← SimWorld.drainOutbound srv.world do
    didWork := true
    let pid ← srv.nextPid.modifyGet fun p => (p, p + 1)
    let conn : PgBackendConn := {
      connId := cid
      endpointKey := SimWorld.addrKey addr port
      pid
      secret := pid * 31 + 7
    }
    srv.conns.modify (·.insert cid conn)

  -- 2. Process all active backend connections
  let ids := (← srv.conns.get).toList.map (·.1)
  for cid in ids do
    let some conn := (← srv.conns.get)[cid]? | continue
    if conn.phase == .closed then
      srv.conns.modify (·.erase cid)
      continue
    let simConn? ← SimWorld.getConn srv.world cid
    let closedByClient := match simConn? with | some sc => sc.serverClosed | none => true

    let ep := epMap.getD conn.endpointKey {}
    let mut conn := conn

    -- Drain bytes written by the driver (even if the client already closed after writing, e.g. CancelRequest)
    let incoming ← SimWorld.clientDrain srv.world cid 65536
    if !incoming.isEmpty then
      didWork := true
      conn := { conn with inBuf := conn.inBuf ++ incoming }
    else if closedByClient && conn.inBuf.isEmpty then
      srv.conns.modify (·.erase cid)
      continue

    -- Decode and handle as many complete frontend messages as available
    let mut dropped := false
    for _ in [0:64] do
      if conn.phase == .closed || conn.inBuf.isEmpty then break
      if conn.phase == .startup then
        if conn.inBuf.size < 8 then break
        let some len := readU32BE conn.inBuf 0 | dropped := true; break
        if len < 8 || len > 65536 then dropped := true; break
        if conn.inBuf.size < len then break
        let frameBytes := conn.inBuf.extract 0 len
        let rest := if len == conn.inBuf.size then .empty else conn.inBuf.extract len conn.inBuf.size
        conn := { conn with inBuf := rest }
        let code := (readU32BE frameBytes 4).getD 0
        if len == 16 && code == 80877102 then
          -- Out-of-band CancelRequest(pid, secret)!
          let targetPid := (readU32BE frameBytes 8).getD 0
          let targetSecret := (readU32BE frameBytes 12).getD 0
          srv.cancelsReceived.modify (·.push (targetPid, targetSecret))
          -- Cancel any matching backend connection's delayed response
          let allConns ← srv.conns.get
          for (otherId, other) in allConns.toList do
            if other.pid == targetPid && other.secret == targetSecret then
              let cancelOut := pgError "57014" "canceling statement due to user request"
                ++ pgFrame (.readyForQuery .idle)
              srv.conns.modify (·.insert otherId { other with
                outQueue := cancelOut, deliverAtMs := now, status := .idle, txState := none })
          conn := { conn with phase := .closed }
          SimWorld.clientFin srv.world cid
          break
        else
          match Frontend.decode .startup frameBytes with
          | some msg =>
            let (conn', out, drop) ← srv.handleMessage ep conn msg
            conn := conn'
            if drop then dropped := true; break
            if !out.isEmpty then
              let deliv := if conn.outQueue.isEmpty then now else conn.deliverAtMs
              conn := { conn with outQueue := conn.outQueue ++ out, deliverAtMs := deliv }
          | none => dropped := true; break
      else
        match Frame.read 65536 conn.inBuf 0 with
        | .more => break
        | .refuse => dropped := true; break
        | .done _ _ next =>
          let frameBytes := conn.inBuf.extract 0 next
          let rest := if next == conn.inBuf.size then .empty else conn.inBuf.extract next conn.inBuf.size
          conn := { conn with inBuf := rest }
          let expect : Frontend.Expect := match conn.phase with
            | .saslInitial => .saslInitial
            | .saslResponse => .saslResponse
            | _ => .query
          match Frontend.decode expect frameBytes with
          | some msg =>
            let isReady := conn.phase == .ready
            let (conn', out, drop) ← srv.handleMessage ep conn msg
            conn := conn'
            if drop then dropped := true; break
            if !out.isEmpty then
              let delay := if isReady then ep.faults.responseDelayMs else 0
              let deliv := if conn.outQueue.isEmpty then now + delay else conn.deliverAtMs
              conn := { conn with outQueue := conn.outQueue ++ out, deliverAtMs := deliv }
          | none => dropped := true; break

    if dropped then
      SimWorld.clientRst srv.world cid
      srv.conns.modify (·.erase cid)
      continue

    -- Flush due outgoing backend bytes (respecting responseDelayMs and maxChunkBytes)
    if !conn.outQueue.isEmpty && conn.deliverAtMs ≤ now then
      didWork := true
      let n := match ep.faults.maxChunkBytes with
        | some cap => min conn.outQueue.size (max 1 cap)
        | none => conn.outQueue.size
      let chunk := conn.outQueue.extract 0 n
      let rest := if n == conn.outQueue.size then .empty else conn.outQueue.extract n conn.outQueue.size
      SimWorld.clientSend srv.world cid chunk
      conn := { conn with outQueue := rest }
      -- Trigger `breakWrite` after the first complete reply is flushed
      if rest.isEmpty && ep.faults.breakWriteAfterFirstReply && conn.repliesSent ≥ 1 && !conn.wroteBrokenTriggered then
        conn := { conn with wroteBrokenTriggered := true }
        SimWorld.breakWrite srv.world cid

    srv.conns.modify (·.insert cid conn)

  return didWork

/-! ## Single-Threaded Deterministic Driver Harness -/

private structure SimHarness where
  world : IO.Ref SimWorld
  net : Loop.Ops
  loopFd : UInt32
  core : Lanes.Postgres.Core
  server : FakePgServer
  evBuf : ByteArray
  expectedTotal : Int
  violation : IO.Ref (Option String)

private def SimHarness.drv (h : SimHarness) :
    Db.Driver SimLedgerDb String (fun R => String × TxnM SimLedgerDb String R) :=
  Lanes.Postgres.Core.driver SimLedgerDb String h.core []

private def mkSimRandomBytes (world : IO.Ref SimWorld) (n : Nat) :
    BaseIO (Except String ByteArray) := do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    let b ← SimWorld.nextNat world 256
    out := out.push b.toUInt8
  return .ok out

private def mkSimJitter (world : IO.Ref SimWorld) : BaseIO Nat :=
  SimWorld.nextNat world 4

private def SimHarness.start (simCfg : SimConfig) (clientCfg : Client.Config)
    (policy : Lanes.Pool.Config) (endpoints : List (ByteArray × UInt16 × PgEndpointConfig))
    (source : Option Lanes.Postgres.Source := some { sequence := { name := "lanes_ids", block := 4 } })
    (flowCfg : CallFlow.Config := { attempts_max := 6, backoff_ms := 5, deadline_ms := some 10000 })
    (checkout_ms : Nat := 2000)
    (initDb : Sql.State := initialSqlState) : IO SimHarness := do
  let world ← SimWorld.new simCfg
  let net := SimWorld.ops world
  let loopFd ← net.new
  if loopFd == Loop.failed then throw (IO.userError "sim pg: failed to create loop")
  let place : LoopPlace := {
    index := 0
    cores := 1
    watch := fun sock => net.add loopFd sock
    close := fun sock => net.close sock
    now_ms := net.monoMsNow
    wall_ms := net.monoMsNow
    offloadCancellable := fun _ _ => pure (pure ())
  }
  let pool ← Lanes.Postgres.Pool.new clientCfg policy
  let core ← Lanes.Postgres.Core.openOnPlace pool policy source none flowCfg checkout_ms 0 place
    net (mkSimRandomBytes world) (mkSimJitter world)
  let seq := match source with | some s => s.sequence | none => { name := "lanes_ids", block := 4 }
  let server ← FakePgServer.new world initDb endpoints seq
  return {
    world, net, loopFd, core, server
    evBuf := ByteArray.emptyWithCapacity 2048
    expectedTotal := totalBalance initDb
    violation := ← IO.mkRef none
  }

private def SimHarness.recordViolation (h : SimHarness) (msg : String) : BaseIO Unit :=
  h.violation.modify fun prev => prev <|> some msg

private def SimHarness.checkInvariants (h : SimHarness) (ctx : String) : BaseIO Unit := do
  let w ← h.world.get
  if w.openFds > w.cfg.maxFds then
    h.recordViolation s!"{ctx}: openFds ({w.openFds}) > maxFds ({w.cfg.maxFds})"
  let st ← h.core.state.get
  let ps := st.pool
  if ps.size > h.core.cfg.policy.max then
    h.recordViolation s!"{ctx}: poolState.size ({ps.size}) > policy.max ({h.core.cfg.policy.max})"
  if ps.waiting.length > h.core.cfg.policy.waiting_max then
    h.recordViolation s!"{ctx}: waiting ({ps.waiting.length}) > waiting_max ({h.core.cfg.policy.waiting_max})"
  let curTotal := totalBalance (← h.server.db.get)
  if curTotal != h.expectedTotal then
    h.recordViolation s!"{ctx}: balance conservation violated ({curTotal} ≠ {h.expectedTotal})"

/-- Execute one deterministic turn of fake server + epoll wait + `drv.ready` + `drv.tick`. -/
private def SimHarness.stepOnce (h : SimHarness) (maxJumpMs : Nat := 50) (ctx : String := "step") :
    BaseIO Bool := do
  let srvDid ← h.server.step
  let events ← h.net.wait h.loopFd h.evBuf 0
  let count := events.size / 8
  for i in [0:count] do
    let word := h.net.event events i.toUSize
    let sock := (word >>> 8).toUInt32
    let flags := word &&& 7
    h.drv.ready sock flags
  h.drv.tick
  h.checkInvariants ctx
  if srvDid || count > 0 then return true
  if ← SimWorld.hasPendingEvents h.world then return true
  if !(← h.core.state.get).moreReadable.isEmpty then return true
  let now ← SimWorld.now h.world
  let coreWake ← h.drv.wakeAt
  let srvWake ← h.server.nextDeliveryAt
  let nextWake : Option Nat := match coreWake, srvWake with
    | some a, some b => some (min a b)
    | some a, none | none, some a => some a
    | none, none => none
  match nextWake with
  | some t =>
    let jump := if t > now then min (t - now) maxJumpMs else 1
    SimWorld.advanceMs h.world (max 1 jump)
    return true
  | none => return false

private def SimHarness.runUntil (h : SimHarness) (cond : BaseIO Bool) (maxSteps : Nat := 1000)
    (maxJumpMs : Nat := 50) (ctx : String := "run") : BaseIO Bool := do
  for i in [0:maxSteps] do
    if ← cond then return true
    let progressed ← h.stepOnce maxJumpMs s!"{ctx}[{i}]"
    if !progressed then break
  cond

private def SimHarness.stopAndCheckClean (h : SimHarness) : BaseIO Bool := do
  h.drv.stop
  h.net.close h.loopFd
  let w ← h.world.get
  let st ← h.core.state.get
  let viol ← h.violation.get
  if w.openFds != 0 then
    h.recordViolation s!"stop: leaked {w.openFds} FDs"
  return viol.isNone && w.openFds == 0 && st.cancels.isEmpty && st.lines.isEmpty && st.clients.isEmpty && st.rstates.isEmpty

private def loopbackAddr : ByteArray := ByteArray.mk #[127, 0, 0, 1]

private def mkClientCfg (port : UInt16 := 5432) (requireScram : Bool := false)
    (password : Option String := none) (timeout_ms : Nat := 2000)
    (connectTimeout_ms : Option Nat := none) (moreHosts : List Target := [])
    (targetSessionAttrs : TargetSessionAttrs := .any) : Client.Config :=
  { host := "127.0.0.1"
    port
    moreHosts
    sslmode := .disable
    timeout_ms
    connectTimeout_ms
    targetSessionAttrs
    conn := {
      user := "sim"
      database := "simdb"
      password := password.map (⟨·⟩)
      requireScram
      iterations_max := 4096
      prepared_max := 4
    } }

/-! ## Targeted Deterministic Tests (Closing All 6 `TRUST.md` PG Items) -/

/-- Test 1: SCRAM-SHA-256 authentication succeeds with valid password and rejects forged server signature. -/
private def testScramAuthAndForged : IO Bool := do
  -- Part A: valid SCRAM-SHA-256
  let cfg := mkClientCfg 5432 (requireScram := true) (password := some "s3cr3t")
  let h ← SimHarness.start { seed := 101 } cfg { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5432, { auth := .scram "s3cr3t" })]
  let resRef ← IO.mkRef (none : Option (Outcome String Bool))
  h.drv.txn 1 { now_ms := 0 } ("transfer", transferTxn 1 2 150) fun o => resRef.set (some o)
  let ok1 ← h.runUntil (return (← resRef.get).isSome) 400 20 "scram-ok"
  let balRef ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h.drv.query 2 "read" { now_ms := 10 } (readBalance 1) fun o => balRef.set (some o)
  let ok2 ← h.runUntil (return (← balRef.get).isSome) 400 20 "scram-read"
  let clean1 ← h.stopAndCheckClean
  let partA := ok1 && ok2 && clean1
    && (match ← resRef.get with | some (.ok true) => true | _ => false)
    && (match ← balRef.get with | some (.ok (some 850)) => true | _ => false)

  -- Part B: forged server signature is rejected
  let cfg2 := mkClientCfg 5432 (requireScram := true) (password := some "s3cr3t")
  let h2 ← SimHarness.start { seed := 102 } cfg2 { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5432, { auth := .scramForged "s3cr3t" })]
    (flowCfg := { attempts_max := 1, backoff_ms := 5, deadline_ms := some 2000 })
  let res2 ← IO.mkRef (none : Option (Outcome String Bool))
  h2.drv.txn 1 { now_ms := 0 } ("transfer", transferTxn 1 2 100) fun o => res2.set (some o)
  let done2 ← h2.runUntil (return (← res2.get).isSome) 400 20 "scram-forged"
  let commits2 ← h2.server.commitsApplied.get
  let clean2 ← h2.stopAndCheckClean
  let partB := done2 && clean2 && commits2 == 0
    && (match ← res2.get with | some (.failed _) => true | _ => false)
  return partA && partB

/-- Test 2: Connection lost after `COMMIT` is sent returns `Outcome.unknown`, never `.failed`, never retried. -/
private def testCommitDropUnknown : IO Bool := do
  let cfg := mkClientCfg 5432
  let h ← SimHarness.start { seed := 201 } cfg { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { dropAfterCommitOnce := true } })]
    (flowCfg := { attempts_max := 5, backoff_ms := 5, deadline_ms := some 5000 })
  let resRef ← IO.mkRef (none : Option (Outcome String Bool))
  h.drv.txn 1 { now_ms := 0 } ("transfer", transferTxn 1 2 250) fun o => resRef.set (some o)
  let done ← h.runUntil (return (← resRef.get).isSome) 400 20 "commit-drop"
  let commits ← h.server.commitsApplied.get
  let bal1 := match Sql.Op.exec (← h.server.db.get) (.get acctTable [.int 1]) with
    | .ok (.row (some [_, Sql.Value.int b]), _) => some b
    | _ => none
  let clean ← h.stopAndCheckClean
  return done && clean && commits == 1 && bal1 == some 750
    && (match ← resRef.get with | some (.unknown _) => true | _ => false)

/-- Test 3: A send that fails (`Loop.broken`) while its read stays open closes the broken line and retries cleanly. -/
private def testSendFailsWhileReadOpen : IO Bool := do
  let cfg := mkClientCfg 5432
  let h ← SimHarness.start { seed := 301 } cfg { max := 1, waiting_max := 4 }
    [(loopbackAddr, 5432, {})]
    (flowCfg := { attempts_max := 4, backoff_ms := 5, deadline_ms := some 5000 })
  -- First query warms the pool.
  let r1 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h.drv.query 1 "read" { now_ms := 0 } (readBalance 1) fun o => r1.set (some o)
  let ok1 ← h.runUntil (return (← r1.get).isSome) 300 20 "write-break-warm"
  -- Break writes (only!) on the pooled idle connection while keeping its read side open.
  let activeIds := (← h.server.conns.get).toList.map (·.1)
  for cid in activeIds do
    SimWorld.breakWrite h.world cid
  let nextBefore := (← h.world.get).nextConnId
  -- Second query reuses the pooled connection whose write is now broken while read is still open!
  let r2 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h.drv.query 2 "read" { now_ms := 10 } (readBalance 2) fun o => r2.set (some o)
  let ok2 ← h.runUntil (return (← r2.get).isSome) 500 20 "write-break-retry"
  let nextAfter := (← h.world.get).nextConnId
  let clean ← h.stopAndCheckClean
  return ok1 && ok2 && clean && !activeIds.isEmpty && nextAfter > nextBefore
    && (match ← r1.get with | some (.ok (some 1000)) => true | _ => false)
    && (match ← r2.get with | some (.ok (some 1000)) => true | _ => false)

/-- Test 4: Request `timeout_ms` fires out-of-band `CancelRequest`, and a blackholed cancel socket is
woken & reaped at 2000 ms via `Core.wakeAt` (directly testing the `Core.wakeAt` FD-leak bug fix!). -/
private def testRequestTimeoutAndCancelReap : IO Bool := do
  -- Part A: Normal CancelRequest reaches fake PG server
  let cfg := mkClientCfg 5432 (timeout_ms := 400)
  let h ← SimHarness.start { seed := 401 } cfg { max := 1, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { responseDelayMs := 3000 } })]
    (flowCfg := { attempts_max := 1, backoff_ms := 5, deadline_ms := some 5000 })
  let r1 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h.drv.query 1 "read" { now_ms := 0 } (readBalance 1) fun o => r1.set (some o)
  let done1 ← h.runUntil (return (← r1.get).isSome) 400 50 "req-timeout"
  -- Pump a few more steps so the CancelRequest socket flushes to the server
  let _ ← h.runUntil (return !(← h.server.cancelsReceived.get).isEmpty) 200 20 "cancel-deliver"
  let cancels ← h.server.cancelsReceived.get
  let clean1 ← h.stopAndCheckClean
  let partA := done1 && clean1 && !cancels.isEmpty
    && (match ← r1.get with | some (.failed _) => true | _ => false)

  -- Part B: Blackholed CancelRequest socket with NO other active clients/lines/retries!
  let cfg2 := mkClientCfg 5432 (timeout_ms := 400)
  let h2 ← SimHarness.start { seed := 402 } cfg2 { max := 1, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { responseDelayMs := 3000 } })]
    (flowCfg := { attempts_max := 1, backoff_ms := 5, deadline_ms := some 5000 })
  -- First connect normally (no delay on startup), wait until the query is in-flight, then blackhole port 5432!
  let r2 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h2.drv.query 1 "read" { now_ms := 0 } (readBalance 1) fun o => r2.set (some o)
  -- Run until the line is opened and query is sent (at ~0 ms)
  let _ ← h2.runUntil (do
    let ls := (← h2.core.state.get).lines
    return ls.toList.any fun (_, l) => l.wire.opened) 100 10 "blackhole-open"
  -- Now blackhole new connections (so the out-of-band CancelRequest SYN hangs forever!)
  SimWorld.setConnectMode h2.world loopbackAddr 5432 .blackhole
  let done2 ← h2.runUntil (return (← r2.get).isSome) 400 50 "blackhole-timeout"
  -- Verify a blackholed cancel socket is now tracked AND `drv.wakeAt` returns `some _` (NOT `none`!)
  let hasCancelBefore := !(← h2.core.state.get).cancels.isEmpty
  let wakeBefore ← h2.drv.wakeAt
  -- Now run until `core.cancels` is empty purely by following `drv.wakeAt`!
  let reaped ← h2.runUntil (return (← h2.core.state.get).cancels.isEmpty) 400 250 "blackhole-reap"
  let openAfterReap := (← h2.world.get).openFds
  let clean2 ← h2.stopAndCheckClean
  let partB := done2 && hasCancelBefore && wakeBefore.isSome && reaped && openAfterReap == 1 && clean2
  return partA && partB

/-- Test 5: `connectTimeout_ms` on blackholed host + HA `targetSessionAttrs := .primary` failover past standby. -/
private def testConnectTimeoutAndHaFailover : IO Bool := do
  let moreHosts : List Target := [
    { host := "127.0.0.1", port := 5433, password := none }, -- standby (rejected by .primary)
    { host := "127.0.0.1", port := 5434, password := none }  -- primary (accepted!)
  ]
  let cfg := mkClientCfg 5432 (timeout_ms := 5000) (connectTimeout_ms := some 250)
    (moreHosts := moreHosts) (targetSessionAttrs := .primary)
  let h ← SimHarness.start { seed := 501 } cfg { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5433, { standby := true, readOnly := true }),
     (loopbackAddr, 5434, { standby := false, readOnly := false })]
    (flowCfg := { attempts_max := 3, backoff_ms := 5, deadline_ms := some 10000 })
  SimWorld.setConnectMode h.world loopbackAddr 5432 .blackhole
  let resRef ← IO.mkRef (none : Option (Outcome String Bool))
  h.drv.txn 1 { now_ms := 0 } ("transfer", transferTxn 1 2 100) fun o => resRef.set (some o)
  let done ← h.runUntil (return (← resRef.get).isSome) 600 50 "ha-failover"
  let commits ← h.server.commitsApplied.get
  let clean ← h.stopAndCheckClean
  return done && clean && commits == 1
    && (match ← resRef.get with | some (.ok true) => true | _ => false)

/-- Test 6: Pool `waiting_max` refusal and `checkout_ms` expiry under saturation. -/
private def testPoolRefusalAndCheckoutExpiry : IO Bool := do
  let cfg := mkClientCfg 5432 (timeout_ms := 5000)
  let h ← SimHarness.start { seed := 601 } cfg { max := 1, waiting_max := 1 }
    [(loopbackAddr, 5432, { faults := { responseDelayMs := 800 } })]
    (flowCfg := { attempts_max := 1, backoff_ms := 5, deadline_ms := some 5000 })
    (checkout_ms := 200)
  let r1 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  let r2 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  let r3 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  -- Submit q1 and wait until it holds the opened connection (busy = 1, waiting = 0).
  h.drv.query 1 "read" { now_ms := 0 } (readBalance 1) fun o => r1.set (some o)
  let opened ← h.runUntil (do return (← h.core.state.get).pool.busy.length == 1) 100 10 "pool-busy"
  -- Now submit q2 (enters the 1-slot wait queue, expires at checkout_ms = 200) and q3 (refused immediately!).
  h.drv.query 2 "read" { now_ms := 0 } (readBalance 2) fun o => r2.set (some o)
  h.drv.query 3 "read" { now_ms := 0 } (readBalance 3) fun o => r3.set (some o)
  -- q3 should already be refused immediately while q2 is still waiting!
  let r3Early ← r3.get
  let r2Early ← r2.get
  let q3RefusedEarly := (match r3Early with | some (.failed _) => true | _ => false)
    && r2Early.isNone
  let done ← h.runUntil (do
    let v1 ← r1.get
    let v2 ← r2.get
    let v3 ← r3.get
    return v1.isSome && v2.isSome && v3.isSome) 500 50 "pool-limits"
  let clean ← h.stopAndCheckClean
  return opened && q3RefusedEarly && done && clean
    && (match ← r1.get with | some (.ok (some 1000)) => true | _ => false)
    && (match ← r2.get with | some (.failed _) => true | _ => false)

/-- Test 7: `DbM.freshId` fetch failures (pre-tx `.ids`, in-tx `.idsInTx`, and `source = none`). -/
private def testFreshIdFailures : IO Bool := do
  let cfg := mkClientCfg 5432
  -- Part A: pre-tx `.ids` fails once, retries, and succeeds
  let h1 ← SimHarness.start { seed := 701 } cfg { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { failSeqOnce := true } })]
  let r1 ← IO.mkRef (none : Option (Outcome String Int64))
  h1.drv.txn 1 { now_ms := 0 } ("fresh-pre", freshIdFirstTxn 1 2 50) fun o => r1.set (some o)
  let ok1 ← h1.runUntil (return (← r1.get).isSome) 400 20 "fresh-pre"
  let clean1 ← h1.stopAndCheckClean
  let partA := ok1 && clean1 && (match ← r1.get with | some (.ok id) => id.toInt ≥ 1 | _ => false)

  -- Part B: in-tx `.idsInTx` fails once, rolls back, retries, and succeeds
  let h2 ← SimHarness.start { seed := 702 } cfg { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { failSeqOnce := true } })]
  let r2 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h2.drv.txn 1 { now_ms := 0 } ("fresh-intx", transferWithFreshId 1 2 75) fun o => r2.set (some o)
  let ok2 ← h2.runUntil (return (← r2.get).isSome) 400 20 "fresh-intx"
  let clean2 ← h2.stopAndCheckClean
  let partB := ok2 && clean2 && (match ← r2.get with | some (.ok (some id)) => id.toInt ≥ 1 | _ => false)

  -- Part C: `source := none` fails closed cleanly
  let h3 ← SimHarness.start { seed := 703 } cfg { max := 2, waiting_max := 4 }
    [(loopbackAddr, 5432, {})] (source := none)
  let r3 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h3.drv.txn 1 { now_ms := 0 } ("fresh-none", transferWithFreshId 1 2 75) fun o => r3.set (some o)
  let ok3 ← h3.runUntil (return (← r3.get).isSome) 400 20 "fresh-none"
  let clean3 ← h3.stopAndCheckClean
  let partC := ok3 && clean3 && (match ← r3.get with | some (.failed _) => true | _ => false)
  return partA && partB && partC

/-- Test 8: Stale prepared statement (`26000`), partial frames (`maxChunkBytes := 7`, `maxWriteChunk := 11`),
and single-turn >16-read burst explicitly triggering `readRoundsMax` / `moreReadable`. -/
private def testStalePreparedAndChunkedMoreReadable : IO Bool := do
  -- Part A: Stale prepared statement (`26000`) + 7-byte read chunks + 11-byte write chunks
  let cfg := mkClientCfg 5432 (timeout_ms := 10000)
  let simCfg : SimConfig := { seed := 801, defaultMaxWriteChunk := some 11 }
  let h ← SimHarness.start simCfg cfg { max := 1, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { stalePreparedOnce := true, maxChunkBytes := some 7 } })]
  let r1 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h.drv.query 1 "read" { now_ms := 0 } (readBalance 1) fun o => r1.set (some o)
  let ok1 ← h.runUntil (return (← r1.get).isSome) 600 10 "chunk-1"
  let r2 ← IO.mkRef (none : Option (Outcome String (Option Int64)))
  h.drv.query 2 "read" { now_ms := 10 } (readBalance 1) fun o => r2.set (some o)
  let ok2 ← h.runUntil (return (← r2.get).isSome) 800 10 "chunk-2"
  let clean1 ← h.stopAndCheckClean
  let partA := ok1 && ok2 && clean1
    && (match ← r1.get with | some (.ok (some 1000)) => true | _ => false)
    && (match ← r2.get with | some (.ok (some 1000)) => true | _ => false)

  -- Part B: Single-turn large payload (~5.5KB in one `clientSend`) with `message_max := 256`
  -- so one `Wire.ready` call performs 16 full reads (`readRoundsMax`), sets `hitCap = true`,
  -- queues into `core.moreReadable`, and finishes via `drv.tick` without any new readiness edge!
  let baseCfg := mkClientCfg 5432 (timeout_ms := 10000)
  let cfg2 : Client.Config := { baseCfg with conn := { baseCfg.conn with message_max := 256 } }
  let h2 ← SimHarness.start { seed := 802 } cfg2 { max := 1, waiting_max := 4 }
    [(loopbackAddr, 5432, { faults := { maxChunkBytes := none } })]
  let r3 ← IO.mkRef (none : Option (Outcome Empty (List (List (Option String)))))
  let bigScript : Script (Attempt Empty (List (List (Option String)))) :=
    .send (.statement { sql := "SELECT big_payload" }) fun reply =>
      match reply with
      | .rows rs => .done (.committed rs.rows)
      | _ => .done .dropped
  h2.core.script 3 (some "big") bigScript fun o => r3.set (some o)
  -- Step until the single-shot server reply arrives and one `drv.ready` turn populates `moreReadable`
  let mut sawMoreReadable := false
  let mut sawImmediateWake := false
  let mut incompleteAfterCap := false
  for _ in [0:50] do
    let _ ← h2.server.step
    let events ← h2.net.wait h2.loopFd h2.evBuf 0
    let count := events.size / 8
    for i in [0:count] do
      let word := h2.net.event events i.toUSize
      h2.drv.ready (word >>> 8).toUInt32 (word &&& 7)
    if !(← h2.core.state.get).moreReadable.isEmpty then
      sawMoreReadable := true
      let now ← SimWorld.now h2.world
      sawImmediateWake := (← h2.drv.wakeAt) == some now
      incompleteAfterCap := (← r3.get).isNone
      break
    h2.drv.tick
  -- Now finish purely via `drv.tick` (replaying `moreReadable` with ZERO new `server.step` or `net.wait`!)
  for _ in [0:20] do
    if (← r3.get).isSome then break
    h2.drv.tick
  let clean2 ← h2.stopAndCheckClean
  let partB := sawMoreReadable && sawImmediateWake && incompleteAfterCap && clean2
    && (match ← r3.get with | some (.ok rows) => rows.length == 60 | _ => false)
  return partA && partB

/-! ## 30-Seed Concurrent Swarm Chaos -/

private def runChaosSeed (seed : UInt64) : IO Bool := do
  let simCfg : SimConfig := {
    seed
    maxFds := 32
    defaultSendBufCap := 256
    defaultMaxWriteChunk := if seed % 3 == 0 then some 29 else none
    shuffleEvents := true
  }
  let useScram := seed % 2 == 0
  let auth : PgAuthMode := if useScram then .scram "chaos-pw" else .trust
  let faults : PgFaultConfig := {
    conflictRate := 10
    dropMidQueryRate := 6
    dropAfterCommitRate := 4
    stalePreparedOnce := seed % 4 == 0
    failSeqOnce := seed % 5 == 0
    responseDelayMs := if seed % 3 == 1 then 15 else 0
    maxChunkBytes := if seed % 2 == 1 then some 37 else none
  }
  let cfg := mkClientCfg 5432 (requireScram := useScram)
    (password := if useScram then some "chaos-pw" else none)
    (timeout_ms := 600)
  let h ← SimHarness.start simCfg cfg { max := 3, waiting_max := 6 }
    [(loopbackAddr, 5432, { auth, faults })]
    (flowCfg := { attempts_max := 5, backoff_ms := 5, deadline_ms := some 4000 })
    (checkout_ms := 800)

  let completedRef ← IO.mkRef (0 : Nat)
  let mut reqId : Nat := 1
  let totalOps : Nat := 12

  for step in [0:600] do
    if reqId ≤ totalOps && step % 4 == 0 then
      let kind ← SimWorld.nextNat h.world 4
      let fromId := Int64.ofNat ((← SimWorld.nextNat h.world 4) + 1)
      let toId := Int64.ofNat ((← SimWorld.nextNat h.world 4) + 1)
      let amt := Int64.ofNat ((← SimWorld.nextNat h.world 50) + 1)
      let now ← SimWorld.now h.world
      let curId := reqId
      reqId := reqId + 1
      match kind with
      | 0 =>
        h.drv.txn curId { now_ms := now } ("xfer", transferTxn fromId toId amt) fun _ =>
          completedRef.modify (· + 1)
      | 1 =>
        h.drv.txn curId { now_ms := now } ("xfer-id", transferWithFreshId fromId toId amt) fun _ =>
          completedRef.modify (· + 1)
      | 2 =>
        h.drv.query curId "read2" { now_ms := now } (readTwoBalances fromId toId) fun _ =>
          completedRef.modify (· + 1)
      | _ =>
        h.drv.query curId "read" { now_ms := now } (readBalance fromId) fun _ =>
          completedRef.modify (· + 1)
      -- Occasionally cancel an in-flight request to exercise `Core.cancel` + `retire`
      if curId > 2 then
        if ← SimWorld.chance h.world 1 6 then
          h.drv.cancel (curId - 1)
    let _ ← h.stepOnce 25 s!"chaos-{seed}[{step}]"
    let doneCount ← completedRef.get
    if reqId > totalOps && doneCount ≥ totalOps then break

  -- Drain remaining work
  let _ ← h.runUntil (return (← completedRef.get) ≥ totalOps) 400 40 s!"chaos-{seed}-drain"
  let clean ← h.stopAndCheckClean
  return clean

private def testSwarmChaos30Seeds : IO Bool := do
  for s in [1:31] do
    let ok ← runChaosSeed s.toUInt64
    if !ok then
      IO.eprintln s!"sim postgres chaos failed on seed {s}"
      return false
  return true

@[no_expose] def tests : IO (List (String × Bool)) := do
  return [
    ("sim pg: SCRAM-SHA-256 valid auth & forged signature rejection", ← testScramAuthAndForged),
    ("sim pg: connection lost after COMMIT returns unknown (never retried)", ← testCommitDropUnknown),
    ("sim pg: send fails while read stays open closes & retries", ← testSendFailsWhileReadOpen),
    ("sim pg: request timeout CancelRequest & blackholed cancel reap via wakeAt", ← testRequestTimeoutAndCancelReap),
    ("sim pg: connectTimeout_ms & HA target_session_attrs failover", ← testConnectTimeoutAndHaFailover),
    ("sim pg: pool waiting_max refusal & checkout_ms expiry", ← testPoolRefusalAndCheckoutExpiry),
    ("sim pg: freshId fetch failure (pre-tx, in-tx, source=none)", ← testFreshIdFailures),
    ("sim pg: stale prepared (26000) & partial chunked moreReadable", ← testStalePreparedAndChunkedMoreReadable),
    ("sim pg: 30-seed concurrent swarm chaos (FD/pool/balance invariants)", ← testSwarmChaos30Seeds)
  ]

end LanesTests.Sim.Postgres
