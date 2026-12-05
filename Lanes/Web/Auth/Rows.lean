/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Txn
public import Lanes.Db.ReadOnly
public import Lanes.Web.Auth.Login

/-!
# Failed log-ins and sessions, as rows

Process memory is lost at a restart, and two things
an application that lets users log in keeps must not be:

- **Failed log-ins.** A count kept in memory starts again from zero at each restart, so an
  attacker who can make the process restart guesses without a lock. `Failures` keeps them in a
  row per user, each transaction applying the pure `Auth.Attempts.fail` and `succeed`;
  `Lanes/Web/Auth/RowsSound.lean` proves every row within its limit (`Failures.bounded`) and
  the row after a failure (`Failures.failed_run`).
- **Sessions.** A signed token (`Lanes/Web/Auth/Token.lean`) needs no state to be checked. What
  the server must remember of a session is whether it was closed before its token expired:
  `Sessions` keeps a row per open session, which a log-out deletes, and so does a refusal for
  its age, so that a session closed or over stays so across a restart
  (`Sessions.closed_run`, `Sessions.over_refused`).
-/

@[expose] public section

namespace Lanes.Auth.Rows

open Lanes.Db

/-- A user's failed log-ins, as a row. The count fits a 64-bit integer because it never passes
the limit (`Failures.Config.limit`). `lockedAt_s` records when the lock began, so locks expire
automatically after `Failures.Config.lockout_s` seconds instead of locking out an account
permanently. -/
structure AttemptsRow where
  user : String
  failures : Int64
  locked : Bool
  lockedAt_s : Int64 := 0
  deriving DecidableEq, Repr, Hashable

def AttemptsRow.attempts (r : AttemptsRow) : Attempts :=
  { failures := r.failures.toInt.toNat, locked := r.locked }

def AttemptsRow.of (user : String) (a : Attempts) (lockedAt_s : Int64 := 0) : AttemptsRow :=
  { user, failures := Int64.ofNat a.failures, locked := a.locked, lockedAt_s }

namespace Failures

/-- Every limit is explicit. -/
structure Config where
  /-- Failures that lock an account. -/
  limit : Nat := 5
  limit_lt : limit < 2 ^ 63 := by decide
  /-- How long a lock lasts, in seconds, before expiring automatically. -/
  lockout_s : Nat := 900
  name : String := "login_attempts"

variable (cfg : Config)

def table : TableOf AttemptsRow where
  table := { name := cfg.name, key := 1,
             columns := [{ name := "account", ty := .text }, { name := "failures", ty := .int },
                         { name := "locked", ty := .bool }, { name := "locked_at_s", ty := .int }] }
  toRow r := [.text r.user, .int r.failures, .bool r.locked, .int r.lockedAt_s]
  ofRow
    | [.text user, .int failures, .bool locked, .int lockedAt_s] =>
      some { user, failures, locked, lockedAt_s }
    | _ => none
  ofRow_toRow _ := rfl

/-- Whether `r`'s lock is active at `now_s`: locked and within `cfg.lockout_s` of `lockedAt_s`. -/
def isLocked (r : AttemptsRow) (now_s : Int64) : Bool :=
  r.locked && now_s.toInt < r.lockedAt_s.toInt + cfg.lockout_s

/-- Next row after a failed log-in at `now_s`. An expired lock resets before counting this failure;
an active lock keeps its original `lockedAt_s` so repeated guesses cannot extend the lockout. -/
def failRow (user : String) (r : AttemptsRow) (now_s : Int64) : AttemptsRow :=
  let active := isLocked cfg r now_s
  let base : Attempts := if r.locked && !active then {} else r.attempts
  let next := base.fail cfg.limit
  let lockedAt_s := if active then r.lockedAt_s else if next.locked then now_s else 0
  AttemptsRow.of user next lockedAt_s

/-- Next row after a successful log-in at `now_s`: an active lock stays locked, while an expired
lock or unlocked row resets to zero failures and unlocked. -/
def succeedRow (user : String) (r : AttemptsRow) (now_s : Int64) : AttemptsRow :=
  if isLocked cfg r now_s then
    AttemptsRow.of user r.attempts.succeed r.lockedAt_s
  else
    AttemptsRow.of user Auth.Attempts.unlock 0

/-- A user's raw attempt row: zeroed and unlocked if there is no row. -/
def readRow (user : String) : Txn AttemptsRow := do
  return ((← (table cfg).get [.text user]).map fun r => { r with user }).getD (AttemptsRow.of user {})

/-- A user's failed log-ins: none if there is no row. -/
def read (user : String) : Txn Attempts := do
  return (← readRow cfg user).attempts

def writeRow (r : AttemptsRow) : Txn Unit := discard <| (table cfg).upsert r

def write (user : String) (a : Attempts) (lockedAt_s : Int64 := 0) : Txn Unit :=
  writeRow cfg (AttemptsRow.of user a lockedAt_s)

/-- A failed log-in at `now_s`: the count after it. -/
def failed (user : String) (now_s : Int64) : Txn Attempts := do
  let r := failRow cfg user (← readRow cfg user) now_s
  writeRow cfg r
  return r.attempts

def succeeded (user : String) (now_s : Int64) : Txn Unit := do
  let r ← readRow cfg user
  let next := succeedRow cfg user r now_s
  if r != next then
    writeRow cfg next

def unlock (user : String) : Txn Unit := write cfg user Auth.Attempts.unlock

/-- Whether `user` is actively locked at `now_s` (automatically false once `lockout_s` has elapsed). -/
def locked (user : String) (now_s : Int64) : Txn Bool := do
  return isLocked cfg (← readRow cfg user) now_s

end Failures

/-! ## Sessions -/

/-- An open session: its id (the one its signed token carries), its user, and when it began and
was last used, in seconds. -/
structure SessionRow where
  id : Int64
  user : String
  started_s : Int64
  used_s : Int64
  deriving DecidableEq, Repr, Hashable

namespace Sessions

structure Config where
  name : String := "sessions"
  /-- How long a session lasts after it was last used, and after it began. -/
  idle_s : Nat := 86400
  absolute_s : Nat := 2592000
  /-- How far a use must be past the last one written for `accepts` to write it. Uses closer
  than that write nothing, so that requests of one session at once do not write its row and
  conflict, and each wait and retry; a session may end up to `touch_s` before `idle_s` after
  its last use, never after. -/
  touch_s : Nat := 60

variable (cfg : Config)

/-- A user's sessions, so that an application can count and close them. -/
def byUser : Index := { name := "by_user", columns := [1] }

def table : TableOf SessionRow where
  table := { name := cfg.name, key := 1,
             columns := [{ name := "id", ty := .int }, { name := "account", ty := .text },
                         { name := "started_s", ty := .int }, { name := "used_s", ty := .int }],
             indexes := [byUser] }
  toRow r := [.int r.id, .text r.user, .int r.started_s, .int r.used_s]
  ofRow
    | [.int id, .text user, .int started_s, .int used_s] => some { id, user, started_s, used_s }
    | _ => none
  ofRow_toRow _ := rfl

def SessionRow.live (r : SessionRow) (now_s : Int64) : Bool :=
  now_s.toInt < r.used_s.toInt + cfg.idle_s && now_s.toInt < r.started_s.toInt + cfg.absolute_s

/-- Open a session under an id its token will carry; `false` if the id is taken. -/
def «open» (id : Int64) (user : String) (now_s : Int64) : Txn Bool :=
  (table cfg).insert { id, user, started_s := now_s, used_s := now_s }

/-- Close a session: its token lets nobody in again. -/
def close (id : Int64) : Txn Unit := discard <| (table cfg).delete [.int id]

/-- The user of a session that is open and not over at `now_s`, which it marks used when that is
more than `touch_s` past the use last written (`Config.touch_s`). A session that is over is
closed, when the transaction that refuses it commits. A time before the session was last used
is judged as that time, and leaves it: a clock that steps back or another instance's that lags
does not end a session. -/
def accepts (id : Int64) (now_s : Int64) : Txn (Option String) := do
  match ← (table cfg).get [.int id] with
  | some r =>
    let t := max now_s r.used_s
    if SessionRow.live cfg r t then
      if r.used_s.toInt + cfg.touch_s < now_s.toInt then
        discard <| (table cfg).update { r with used_s := t }
      return some r.user
    else
      close cfg id
      return none
  | none => return none

/-- The user of a session open and not over at `now_s`, as `accepts` judges it, for a request
that only reads: it marks nothing used and closes nothing. -/
def holder (id : Int64) (now_s : Int64) : Query (Option String) := do
  match ← (table cfg).query.get [.int id] with
  | some r => return if SessionRow.live cfg r (max now_s r.used_s) then some r.user else none
  | none => return none

/-- A user's open sessions, at most `limit`, by id. -/
def ofUser (user : String) (limit : Nat) : Txn (List SessionRow) :=
  (table cfg).lookup byUser [.text user] limit

end Sessions

end Lanes.Auth.Rows
