/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Attempt
public import Lanes.Services.Sqlite.IO.Binding
public import Std.Data.HashMap

/-!
A connection to SQLite and the statements it keeps prepared (`Session`), and an attempt run on
it to its end (`Session.attempt`): each answer is told to its stage, which says what to send
next (`Stage.next`, `Lanes/Services/Sqlite/Attempt.lean`). It decides nothing of an attempt.
At most `statements_max` texts are kept prepared; past them every one is let go, and prepared again
when it is next sent.
-/

public section

namespace Lanes.Sqlite

open Lanes.Db

structure Session where
  private mk ::
  conn : Conn
  private stmts : IO.Ref (Std.HashMap String Stmt)
  statements_max : Nat
  rows_max : USize
  bytes_max : USize

def Session.prepare (s : Session) (sql : String) : IO Prepared := do
  if let some stmt := (← s.stmts.get)[sql]? then return .ok stmt
  let prepared ← s.conn.prepare sql
  if let .ok stmt := prepared then
    s.stmts.modify fun m => kept s.statements_max m sql stmt
  return prepared

def Session.exec (s : Session) (r : Request) : IO Answer := do
  let prepared ← if r.prepare then s.prepare r.sql else s.conn.prepare r.sql
  match prepared with
  | .ok stmt => stmt.run r.params s.rows_max s.bytes_max
  | .error message code => return .error message code

/-- A session on the file at `path`, or on a database in memory of its own for `:memory:`, with
`PRAGMA foreign_keys = ON` enabled. It throws when the file cannot be opened. -/
def Session.open (path : String) (busy_ms : UInt32) (statements_max : Nat := 256)
    (rows_max : USize := 10000) (bytes_max : USize := 67108864) : IO Session := do
  let s : Session :=
    { conn := ← Conn.open path busy_ms, stmts := ← IO.mkRef {}, statements_max, rows_max,
      bytes_max }
  match ← s.exec (.statement { sql := "PRAGMA foreign_keys = ON", prepare := false }) with
  | .rows _ => return s
  | .error message _ => throw (IO.userError s!"sqlite: PRAGMA foreign_keys = ON: {message}")

/-- Run an attempt to its end, from what it does first. It throws when a transaction is still
open once the attempt has ended, as after a `ROLLBACK` that failed; its caller then uses the
session no more. -/
partial def Session.attempt {α : Type} (s : Session) : Stage.Next α → IO (Attempt α)
  | .done a => do
    unless ← s.conn.autocommit do throw (IO.userError "sqlite: a transaction is open after its attempt ended")
    pure a
  | .send request stage => do s.attempt (stage.next (← s.exec request))

/-- Run a live-tracked legacy `Txn` attempt to its end, capturing exact commit `Change`s. -/
partial def Session.attemptTracked {α : Type} (s : Session) :
    TrackedStage.Next α → IO (Attempt (α × List Change))
  | .done a => do
    unless ← s.conn.autocommit do throw (IO.userError "sqlite: a transaction is open after its attempt ended")
    pure a
  | .send request stage => do s.attemptTracked (stage.next (← s.exec request))

/-- Run `action` under `PRAGMA query_only = ON` and unconditionally restore `PRAGMA query_only = OFF`
on exit; throws if either pragma fails so the pool discards a poisoned connection. -/
def Session.withQueryOnly {α : Type} (s : Session) (action : IO α) : IO α := do
  match ← s.exec (.statement { sql := "PRAGMA query_only = ON", prepare := false }) with
  | .rows _ => pure ()
  | .error message _ => throw (IO.userError s!"sqlite: PRAGMA query_only = ON: {message}")
  try
    action
  finally
    match ← s.exec (.statement { sql := "PRAGMA query_only = OFF", prepare := false }) with
    | .rows _ => pure ()
    | .error message _ => throw (IO.userError s!"sqlite: PRAGMA query_only = OFF: {message}")

/-- Run a typed `DbM` attempt to its end with lazy retry-memoized `freshId` allocation (`IdMemo`). -/
partial def Session.attemptDbM {eff : Effect} {S E α : Type} (s : Session)
    (query trackLive : Bool) (moment : Moment)
    (memo : IO.Ref DbM.IdMemo) (drawOne : BaseIO (Option Int64)) :
    DbMNext eff S E α → IO (DbMOutcome E α)
  | .done a => do
    unless ← s.conn.autocommit do throw (IO.userError "sqlite: a transaction is open after its attempt ended")
    pure (.done a)
  | .needRefill => do
    unless ← s.conn.autocommit do throw (IO.userError "sqlite: a transaction is open after its attempt ended")
    pure .needRefill
  | .needId inTxn k idIdx seen changes spans => do
    let cur ← memo.get
    match cur.memo[idIdx]? with
    | some id =>
      s.attemptDbM query trackLive moment memo drawOne
        (DbMStage.advance query trackLive moment inTxn (idIdx + 1) seen changes spans (k id))
    | none =>
      match ← drawOne with
      | some id =>
        memo.set { cur with memo := cur.memo ++ [id] }
        s.attemptDbM query trackLive moment memo drawOne
          (DbMStage.advance query trackLive moment inTxn (idIdx + 1) seen changes spans (k id))
      | none =>
        s.attemptDbM query trackLive moment memo drawOne
          (DbMStage.abortForIds (eff := eff) (S := S) (E := E) inTxn)
  | .send request stage => do
    s.attemptDbM query trackLive moment memo drawOne
      (stage.next query trackLive moment (← s.exec request))

end Lanes.Sqlite
