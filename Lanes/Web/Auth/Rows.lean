/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbM
public import Lanes.Db.Prune
public import Lanes.Web.Auth.Login

/-!
# Failed log-ins and sessions, as rows (`DbM` / `TableRef`)

Process memory is lost at a restart, and two things
an application that lets users log in keeps must not be:

- **Failed log-ins.** A count kept in memory starts again from zero at each restart, so an
  attacker who can make the process restart guesses without a lock. `Failures` keeps them in a
  row per user, each `DbM` transaction applying the pure `Auth.Attempts.fail` and `succeed`;
  `Lanes/Web/Auth/RowsSound.lean` proves every row within its limit (`Failures.Bounded`) and
  lockout invariants.
- **Sessions.** A signed token (`Lanes/Web/Auth/Token.lean`) needs no state to be checked. What
  the server must remember of a session is whether it was closed before its token expired:
  `Sessions` keeps a row per open session, which a log-out deletes, and so does a refusal for
  its age, so that a session closed or over stays so across a restart
  (`Sessions.close_refuses`).

Use it for an application with sign-in: `Sessions.create` at sign-in, `Sessions.accepts` in the auth
scheme, `Sessions.close` at sign-out, `Failures.locked`/`failed`/`succeeded` around a password
check, and `OAuthStates` for OAuth callbacks. Instead of: sessions or failed attempts kept in
process memory.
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
  limit : Int64 := 5
  /-- How long a lock lasts, in seconds, before expiring automatically. -/
  lockout_s : Nat := 900
  name : String := "login_attempts"

variable (cfg : Config)

def table : TableCodec String AttemptsRow where
  table := { name := cfg.name, key := 1,
             columns := [{ name := "account", ty := .text }, { name := "failures", ty := .int },
                         { name := "locked", ty := .bool }, { name := "locked_at_s", ty := .int }] }
  toRow r := [.text r.user, .int r.failures, .bool r.locked, .int r.lockedAt_s]
  ofRow
    | [.text user, .int failures, .bool locked, .int lockedAt_s] =>
      some { user, failures, locked, lockedAt_s }
    | _ => none
  ofRow_toRow _ := rfl
  toRow_of_ofRow {r a} h := by
    split at h
    · cases h; rfl
    · cases h
  encodeKey u := [.text u]
  decodeKey
    | [.text u] => some u
    | _ => none
  keyOf r := r.user
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

/-- Whether `r`'s lock is active at `now_s`: locked and within `cfg.lockout_s` of `lockedAt_s`. -/
def isLocked (r : AttemptsRow) (now_s : Int64) : Bool :=
  r.locked && now_s.toInt < r.lockedAt_s.toInt + cfg.lockout_s

/-- Next row after a failed log-in at `now_s`. An expired lock resets before counting this failure;
an active lock keeps its original `lockedAt_s` so repeated guesses cannot extend the lockout. -/
def failRow (user : String) (r : AttemptsRow) (now_s : Int64) : AttemptsRow :=
  let active := isLocked cfg r now_s
  let base : Attempts := if r.locked && !active then {} else r.attempts
  let next := base.fail cfg.limit.toInt.toNat
  let lockedAt_s := if active then r.lockedAt_s else if next.locked then now_s else 0
  AttemptsRow.of user next lockedAt_s

/-- Next row after a successful log-in at `now_s`: an active lock stays locked, while an expired
lock or unlocked row resets to zero failures and unlocked. -/
def succeedRow (user : String) (r : AttemptsRow) (now_s : Int64) : AttemptsRow :=
  if isLocked cfg r now_s then
    AttemptsRow.of user r.attempts.succeed r.lockedAt_s
  else
    AttemptsRow.of user Auth.Attempts.unlock 0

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
def byUser : Sql.Index := { name := "by_user", columns := [1] }

def table : TableCodec Int64 SessionRow where
  table := { name := cfg.name, key := 1,
             columns := [{ name := "id", ty := .int }, { name := "account", ty := .text },
                         { name := "started_s", ty := .int }, { name := "used_s", ty := .int }],
             indexes := [byUser] }
  toRow r := [.int r.id, .text r.user, .int r.started_s, .int r.used_s]
  ofRow
    | [.int id, .text user, .int started_s, .int used_s] => some { id, user, started_s, used_s }
    | _ => none
  ofRow_toRow _ := rfl
  toRow_of_ofRow {r s} h := by
    split at h
    · cases h; rfl
    · cases h
  encodeKey i := [.int i]
  decodeKey
    | [.int i] => some i
    | _ => none
  keyOf r := r.id
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

def SessionRow.live (r : SessionRow) (now_s : Int64) : Bool :=
  now_s.toInt < r.used_s.toInt + cfg.idle_s && now_s.toInt < r.started_s.toInt + cfg.absolute_s

/-! ### Native `DbM` / `TableRef` API for `Sessions` -/

abbrev tableCodec (cfg : Config) : TableCodec Int64 SessionRow := table cfg

def colUser {K : Type} {t : TableCodec K SessionRow}
    (hget : ∀ s, (t.toRow s).getD 1 .null = .text s.user := by intro s; rfl)
    (hset : ∀ s u, (t.toRow s).set 1 (.text u) = t.toRow { s with user := u } := by
      intro s u; rfl)
    (hvalid : 1 < t.table.columns.length := by decide) : Column t String :=
  Column.of t 1 "account" (·.user) (fun s u => { s with user := u }) hget hset hvalid

/-- Create a session under `id`; returns `false` if `id` is already taken. -/
def create {Db E : Type} [DbState Db] (ref : TableRef Db Int64 SessionRow)
    (id : Int64) (user : String) (now_s : Int64) : TxnM Db E Bool :=
  ref.insert { id, user, started_s := now_s, used_s := now_s }

/-- Draw a fresh `Int64` id and create a session under it (`TableRef.insertFresh`), returning
`some id` if inserted or `none` (without mutating `ref`) if the drawn id is already taken. -/
def createFresh {Db E : Type} [DbState Db] (ref : TableRef Db Int64 SessionRow)
    (user : String) (now_s : Int64) : TxnM Db E (Option Int64) :=
  ref.insertFresh fun id => { id, user, started_s := now_s, used_s := now_s }

/-- Close a session: its token lets nobody in again. -/
def close {Db E : Type} [DbState Db] (ref : TableRef Db Int64 SessionRow) (id : Int64) : TxnM Db E Unit :=
  discard <| ref.delete id

/-- Return the user of an open, live session at `now_s`, updating `used_s` when past `touch_s`,
or closing the row and returning `none` if the session has expired. -/
def accepts {Db E : Type} [DbState Db] (cfg : Config) (ref : TableRef Db Int64 SessionRow)
    (id : Int64) (now_s : Int64) : TxnM Db E (Option String) := do
  match ← ref.get id with
  | some r =>
    let t := max now_s r.used_s
    if SessionRow.live cfg r t then
      if r.used_s.toInt + cfg.touch_s < now_s.toInt then
        discard <| ref.replace { r with used_s := t }
      return some r.user
    else
      close ref id
      return none
  | none => return none

/-- Read-only check returning the user of an open, live session at `now_s` (marks nothing used and
closes nothing). Works in both `QueryM` and `TxnM`. -/
def holder {Db E : Type} [DbState Db] {eff : Effect} (cfg : Config) (ref : TableRef Db Int64 SessionRow)
    (id : Int64) (now_s : Int64) : DbM eff Db E (Option String) := do
  match ← ref.get id with
  | some r => return if SessionRow.live cfg r (max now_s r.used_s) then some r.user else none
  | none => return none

/-- A user's open sessions, at most `limit`, ordered by primary key (`id`). -/
def ofUser {Db E : Type} [DbState Db] {eff : Effect} (ref : TableRef Db Int64 SessionRow)
    (user : String) (limit : Nat)
    (hget : ∀ s, (ref.codec.toRow s).getD 1 .null = .text s.user := by intro s; rfl)
    (hset : ∀ s u, (ref.codec.toRow s).set 1 (.text u) =
      ref.codec.toRow { s with user := u } := by intro s u; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide) :
    DbM eff Db E (List SessionRow) :=
  ref.scanWhere ((colUser hget hset hvalid).eq user) .pk limit

def colStarted {K : Type} {t : TableCodec K SessionRow}
    (hget : ∀ s, (t.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (t.toRow s).set 2 (.int v) = t.toRow { s with started_s := v } := by
      intro s v; rfl)
    (hvalid : 2 < t.table.columns.length := by decide) : Column t Int64 :=
  Column.of t 2 "started_s" (·.started_s) (fun s v => { s with started_s := v }) hget hset hvalid

/-- Delete every session begun before `cutoff_s`. One begun `Config.absolute_s` or more before now
lets no one in, now or later (`SessionRow.live_eq_false_of_ended`). -/
def pruneBefore {Db E : Type} [DbState Db] (ref : TableRef Db Int64 SessionRow)
    (cutoff_s : Int64)
    (hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
      ref.codec.toRow { s with started_s := v } := by intro s v; rfl)
    (hvalid : 2 < ref.table.columns.length := by decide) : TxnM Db E Nat :=
  ref.deleteWhereCount ((colStarted hget hset hvalid).lt cutoff_s)

/-- Background pruner task (`App.Writes.prunes`) deleting the sessions begun more than
`cfg.absolute_s` ago: those that have ended whatever their use. Its retention is that
(`pruneTask_retention`), so at the cutoff the pruner runs it at (`PruneTask.cutoff?`) it never takes
a session that could still let someone in under `cfg` (`pruneTask_takes_ended`). Pass the `Config`
sessions are accepted under, and register the task as built: one rebuilt with a shorter
`retention_ms` loses this.
`PruneTask.run` receives `cutoff_ms` in milliseconds, converted to seconds via `cutoff_ms / 1000`. -/
def pruneTask {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
    (name : String := "prune.sessions") (interval_ms : Nat := 60_000)
    (hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
      ref.codec.toRow { s with started_s := v } := by intro s v; rfl)
    (hvalid : 2 < ref.table.columns.length := by decide) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := cfg.absolute_s * 1000
  run := fun cutoff_ms => pruneBefore ref (cutoff_ms / 1000) hget hset hvalid

/-- The prune runs `pruneBefore` at `cutoff_ms / 1000`. -/
@[simp] theorem pruneTask_run {S E : Type} [DbState S] (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (name : String) (interval_ms : Nat)
    (hget hset hvalid) (cutoff_ms : Int64) :
    (pruneTask (E := E) cfg ref name interval_ms hget hset hvalid).run cutoff_ms =
      pruneBefore ref (cutoff_ms / 1000) hget hset hvalid := rfl

/-- Bind the table and lifetime once. Reads, transactional touches, and scheduled cleanup
all use this configuration. A changed retention is a different task and does not satisfy
the registration theorem by construction. -/
structure Bound (S : Type) [DbState S] where
  limits : Config
  ref : TableRef S Int64 SessionRow
  hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl
  hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
    ref.codec.toRow { s with started_s := v } := by intro s v; rfl
  hvalid : 2 < ref.table.columns.length := by decide

namespace Bound

variable {S E : Type} [DbState S]

/-- Read-only lookup. The existing `holder` proof rules apply by reduction. -/
abbrev holder {eff : Effect} (b : Bound S) (id now_s : Int64) : DbM eff S E (Option String) :=
  Sessions.holder b.limits b.ref id now_s

/-- Check and touch the session in the same transaction as the protected write. -/
abbrev accepts (b : Bound S) (id now_s : Int64) : TxnM S E (Option String) :=
  Sessions.accepts b.limits b.ref id now_s

/-- Choose how often to run, leaving the retention fixed by the absolute lifetime. -/
abbrev pruneTask (b : Bound S) (interval_ms : Nat := 60_000) : PruneTask S E :=
  Sessions.pruneTask b.limits b.ref "prune.sessions" interval_ms b.hget b.hset b.hvalid

end Bound

end Sessions

namespace Failures

/-! ### Native `DbM` / `TableRef` API for `Failures` -/

abbrev tableCodec (cfg : Config) : TableCodec String AttemptsRow := table cfg

def readRow {Db E : Type} [DbState Db] {eff : Effect} (ref : TableRef Db String AttemptsRow)
    (user : String) : DbM eff Db E AttemptsRow := do
  return ((← ref.get user).map fun r => { r with user }).getD (AttemptsRow.of user {})

/-- Whether `user` is actively locked at `now_s`. Works in both `QueryM` and `TxnM`. -/
def locked {Db E : Type} [DbState Db] {eff : Effect} (cfg : Config) (ref : TableRef Db String AttemptsRow)
    (user : String) (now_s : Int64) : DbM eff Db E Bool := do
  return isLocked cfg (← readRow ref user) now_s

/-- Record a failed log-in at `now_s` and return the resulting attempt counter. -/
def failed {Db E : Type} [DbState Db] (cfg : Config) (ref : TableRef Db String AttemptsRow)
    (user : String) (now_s : Int64) : TxnM Db E Attempts := do
  let r := failRow cfg user (← readRow ref user) now_s
  discard <| ref.upsert r
  return r.attempts

/-- Record a successful log-in at `now_s`: resets unlocked or expired rows while keeping an active
lock intact. -/
def succeeded {Db E : Type} [DbState Db] (cfg : Config) (ref : TableRef Db String AttemptsRow)
    (user : String) (now_s : Int64) : TxnM Db E Unit := do
  let r ← readRow ref user
  let next := succeedRow cfg user r now_s
  if r != next then
    discard <| ref.upsert next

def unlock {Db E : Type} [DbState Db] (ref : TableRef Db String AttemptsRow) (user : String) :
    TxnM Db E Unit :=
  discard <| ref.upsert (AttemptsRow.of user Auth.Attempts.unlock)

end Failures

/-- OAuth callback states stored as rows so replay protection survives restarts and works across
instances (`OAuth.subRouter`, `OAuthStates.claim`). -/
structure OAuthStateRow where
  state : String
  expires_ms : Int64
  deriving DecidableEq, Repr, Hashable

namespace OAuthStates

structure Config where
  name : String := "oauth_states"

def table (cfg : Config := {}) : TableCodec String OAuthStateRow where
  table := { name := cfg.name, key := 1,
             columns := [{ name := "state", ty := .text }, { name := "expires_ms", ty := .int }] }
  toRow r := [.text r.state, .int r.expires_ms]
  ofRow
    | [.text state, .int expires_ms] => some { state, expires_ms }
    | _ => none
  ofRow_toRow _ := rfl
  toRow_of_ofRow {r s} h := by
    split at h
    · cases h; rfl
    · cases h
  encodeKey s := [.text s]
  decodeKey
    | [.text s] => some s
    | _ => none
  keyOf r := r.state
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

abbrev tableCodec (cfg : Config := {}) : TableCodec String OAuthStateRow := table cfg

def colExpires {K : Type} {t : TableCodec K OAuthStateRow}
    (hget : ∀ r, (t.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (t.toRow r).set 1 (.int ms) = t.toRow { r with expires_ms := ms } := by
      intro r ms; rfl)
    (hvalid : 1 < t.table.columns.length := by decide) : Column t Int64 :=
  Column.of t 1 "expires_ms" (·.expires_ms) (fun r ms => { r with expires_ms := ms }) hget hset hvalid

/-- Atomically claim `state` until `expires_ms`; returns `true` iff `state` was unclaimed. -/
def claim {Db E : Type} [DbState Db] (ref : TableRef Db String OAuthStateRow)
    (state : String) (expires_ms : Int64) : TxnM Db E Bool :=
  ref.insert { state, expires_ms }

/-- Delete expired OAuth callback state rows with `expires_ms < cutoff_ms`. -/
def pruneBefore {Db E : Type} [DbState Db] (ref : TableRef Db String OAuthStateRow)
    (cutoff_ms : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (ref.codec.toRow r).set 1 (.int ms) =
      ref.codec.toRow { r with expires_ms := ms } := by intro r ms; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide) : TxnM Db E Nat :=
  ref.deleteWhereCount ((colExpires hget hset hvalid).lt cutoff_ms)

/-- Background pruner task (`App.Writes.prunes`) deleting expired OAuth state rows. -/
def pruneTask {S E : Type} [DbState S] (ref : TableRef S String OAuthStateRow)
    (name : String := "prune.oauth_states") (interval_ms : Nat := 60_000)
    (retention_ms : Nat := 0)
    (hget : ∀ r, (ref.codec.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (ref.codec.toRow r).set 1 (.int ms) =
      ref.codec.toRow { r with expires_ms := ms } := by intro r ms; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := retention_ms
  run := fun cutoff_ms => pruneBefore ref cutoff_ms hget hset hvalid

/-- The prune runs `pruneBefore` at its cutoff. -/
@[simp] theorem pruneTask_run {S E : Type} [DbState S] (ref : TableRef S String OAuthStateRow)
    (name : String) (interval_ms retention_ms : Nat) (hget hset hvalid) (cutoff_ms : Int64) :
    (pruneTask (E := E) ref name interval_ms retention_ms hget hset hvalid).run cutoff_ms =
      pruneBefore ref cutoff_ms hget hset hvalid := rfl

end OAuthStates

/-! ## Single-use tokens with expiry -/

/-- A single-use token stored as a row until it is claimed or expires (`SingleUseTokens`).
Store a hash of the secret token (for example `Sha256.hexOf rawToken`) in `tokenHash` so a read of
the table cannot forge a claim. `purpose` separates token classes (such as `"password-reset"` and
`"email-verify"`), `subject` identifies the account or address, `payload` carries optional
application data, and `expiresAt_s` is the exclusive expiry timestamp in Unix seconds. -/
structure SingleUseTokenRow where
  tokenHash : String
  purpose : String
  subject : String
  payload : Option String := none
  expiresAt_s : Int64
  deriving DecidableEq, Repr, Hashable

namespace SingleUseTokens

structure Config where
  name : String := "single_use_tokens"

/-- Index on `expires_at_s` so `pruneBefore` can sweep expired rows without a full scan. -/
def byExpires : Sql.Index := { name := "by_expires", columns := [4] }

def table (cfg : Config := {}) : TableCodec String SingleUseTokenRow where
  table := { name := cfg.name, key := 1,
             columns := [{ name := "token_hash", ty := .text },
                         { name := "purpose", ty := .text },
                         { name := "subject", ty := .text },
                         { name := "payload", ty := .text, nullable := true },
                         { name := "expires_at_s", ty := .int }],
             indexes := [byExpires] }
  toRow r := [.text r.tokenHash, .text r.purpose, .text r.subject,
              r.payload.elim .null .text, .int r.expiresAt_s]
  ofRow
    | [.text tokenHash, .text purpose, .text subject, .null, .int expiresAt_s] =>
      some { tokenHash, purpose, subject, payload := none, expiresAt_s }
    | [.text tokenHash, .text purpose, .text subject, .text payload, .int expiresAt_s] =>
      some { tokenHash, purpose, subject, payload := some payload, expiresAt_s }
    | _ => none
  ofRow_toRow r := by rcases r with ⟨_, _, _, p, _⟩; cases p <;> rfl
  toRow_of_ofRow {r s} h := by
    split at h
    · cases h; rfl
    · cases h; rfl
    · cases h
  encodeKey k := [.text k]
  decodeKey
    | [.text k] => some k
    | _ => none
  keyOf r := r.tokenHash
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

abbrev tableCodec (cfg : Config := {}) : TableCodec String SingleUseTokenRow := table cfg

def colExpires {K : Type} {t : TableCodec K SingleUseTokenRow}
    (hget : ∀ r, (t.toRow r).getD 4 .null = .int r.expiresAt_s := by intro r; rfl)
    (hset : ∀ r s, (t.toRow r).set 4 (.int s) = t.toRow { r with expiresAt_s := s } := by
      intro r s; rfl)
    (hvalid : 4 < t.table.columns.length := by decide) : Column t Int64 :=
  Column.of t 4 "expires_at_s" (·.expiresAt_s) (fun r s => { r with expiresAt_s := s }) hget hset hvalid

/-- Issue a single-use token under `tokenHash` with exclusive expiry `expiresAt_s`.
Returns `true` if inserted, or `false` if a row with `tokenHash` already exists. -/
def issue {Db E : Type} [DbState Db] (ref : TableRef Db String SingleUseTokenRow)
    (tokenHash purpose subject : String) (expiresAt_s : Int64) (payload : Option String := none) :
    TxnM Db E Bool :=
  ref.insert { tokenHash, purpose, subject, payload, expiresAt_s }

/-- Atomically claim a single-use token matching `tokenHash` and `purpose` at `now_s`.
If the row exists, matches `purpose`, and `now_s < r.expiresAt_s`, deletes the row and returns
`some r`. If it matches `purpose` and has expired (`r.expiresAt_s ≤ now_s`), deletes the expired
row and returns `none`. If absent or for another `purpose`, leaves the table untouched and returns
`none`. -/
def claim {Db E : Type} [DbState Db] (ref : TableRef Db String SingleUseTokenRow)
    (tokenHash purpose : String) (now_s : Int64) : TxnM Db E (Option SingleUseTokenRow) := do
  match ← ref.get tokenHash with
  | none => return none
  | some r =>
    if r.purpose != purpose then
      return none
    else if now_s < r.expiresAt_s then
      discard <| ref.delete tokenHash
      return some r
    else
      discard <| ref.delete tokenHash
      return none

/-- Delete single-use token rows whose `expiresAt_s < cutoff_s`. -/
def pruneBefore {Db E : Type} [DbState Db] (ref : TableRef Db String SingleUseTokenRow)
    (cutoff_s : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 4 .null = .int r.expiresAt_s := by intro r; rfl)
    (hset : ∀ r s, (ref.codec.toRow r).set 4 (.int s) =
      ref.codec.toRow { r with expiresAt_s := s } := by intro r s; rfl)
    (hvalid : 4 < ref.table.columns.length := by decide) : TxnM Db E Nat :=
  ref.deleteWhereCount ((colExpires hget hset hvalid).lt cutoff_s)

/-- Background pruner task (`App.Writes.prunes`) deleting expired single-use token rows.
`PruneTask.run` receives `cutoff_ms` in milliseconds, converted to seconds via `cutoff_ms / 1000`. -/
def pruneTask {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (name : String := "prune.single_use_tokens") (interval_ms : Nat := 60_000)
    (retention_ms : Nat := 0)
    (hget : ∀ r, (ref.codec.toRow r).getD 4 .null = .int r.expiresAt_s := by intro r; rfl)
    (hset : ∀ r s, (ref.codec.toRow r).set 4 (.int s) =
      ref.codec.toRow { r with expiresAt_s := s } := by intro r s; rfl)
    (hvalid : 4 < ref.table.columns.length := by decide) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := retention_ms
  run := fun cutoff_ms => pruneBefore ref (cutoff_ms / 1000) hget hset hvalid

/-- The prune runs `pruneBefore` at `cutoff_ms / 1000`. -/
@[simp] theorem pruneTask_run {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (name : String) (interval_ms retention_ms : Nat) (hget hset hvalid) (cutoff_ms : Int64) :
    (pruneTask (E := E) ref name interval_ms retention_ms hget hset hvalid).run cutoff_ms =
      pruneBefore ref (cutoff_ms / 1000) hget hset hvalid := rfl

end SingleUseTokens

/-! ## Encrypted OAuth grants (`OAuthTokens`) -/

/-- Lifecycle state of a stored OAuth grant: `.active` grants may be used and refreshed; `.revoked`
grants have had their tokens cleared and cannot be resurrected by `OAuthTokens.rotate`. -/
inductive GrantState where
  | active
  | revoked
  deriving DecidableEq, Repr, Hashable

def GrantState.toText : GrantState → String
  | .active => "active"
  | .revoked => "revoked"

def GrantState.ofText? : String → Option GrantState
  | "active" => some .active
  | "revoked" => some .revoked
  | _ => none

theorem GrantState.toText_of_ofText? {s : String} {st : GrantState} (h : ofText? s = some st) :
    st.toText = s := by
  unfold ofText? at h
  split at h <;> cases h <;> rfl

/-- Outcome of a compare-and-swap update (`OAuthTokens.rotate`, `OAuthTokens.revoke`,
`OAuthTokens.releaseRefreshLease`). -/
inductive CasResult where
  /-- The row matched `expectedVersion` and was `.active`, so the update was applied. -/
  | applied
  /-- No grant row exists for `(provider, subject)`. -/
  | absent
  /-- The grant row is already `.revoked` (never resurrected or re-revoked). -/
  | revoked
  /-- A concurrent transaction already updated the row (`r.version ≠ expectedVersion`), so this
  stale update left the row untouched. -/
  | stale
  deriving DecidableEq, Repr, Hashable

/-- Per-(provider, subject) OAuth grant row. `refreshTokenEnc` and `accessTokenEnc` hold AEAD
ciphertexts produced by `OAuth.TokenCipher.encrypt` / `encryptWithNonce` (bound via AAD to
`(provider, subject, kind)`), never plaintext tokens. `version` increments monotonically on every
`store`, `claimRefresh`, `releaseRefreshLease`, `rotate`, and `revoke` for compare-and-swap
concurrency control. `refreshLeaseUntil_s` holds the exclusive Unix-second expiry of an in-flight
refresh lease (`0` when no refresh is in flight). -/
structure OAuthTokenRow where
  provider : String
  subject : String
  refreshTokenEnc : String
  accessTokenEnc : Option String := none
  expiresAt_s : Int64 := 0
  scope : Option String := none
  state : GrantState := .active
  updatedAt_s : Int64 := 0
  version : Int64 := 0
  refreshLeaseUntil_s : Int64 := 0
  deriving DecidableEq, Repr, Hashable

/-- Outcome of `OAuthTokens.claimRefresh`: acquiring a bounded durable lease before calling the
provider's token endpoint so only one caller/replica exchanges a rotating refresh token at a time. -/
inductive ClaimRefreshResult where
  /-- The lease was acquired (`refreshLeaseUntil_s := now_s + lease_s`, `version` incremented).
  The returned `row` carries the new `version` for the subsequent `rotate`, `revoke`, or
  `releaseRefreshLease` CAS. -/
  | claimed (row : OAuthTokenRow)
  /-- Another caller/replica currently holds an active refresh lease until `until_s`. -/
  | inFlight (until_s : Int64)
  /-- No grant row exists for `(provider, subject)`. -/
  | absent
  /-- The grant row is already `.revoked`. -/
  | revoked
  deriving DecidableEq, Repr, Hashable

namespace OAuthTokens

structure Config where
  name : String := "oauth_tokens"

def table (cfg : Config := {}) : TableCodec (String × String) OAuthTokenRow where
  table := {
    name := cfg.name
    key := 2
    columns := [
      { name := "provider", ty := .text },
      { name := "subject", ty := .text },
      { name := "refresh_token_enc", ty := .text },
      { name := "access_token_enc", ty := .text, nullable := true },
      { name := "expires_at_s", ty := .int },
      { name := "scope", ty := .text, nullable := true },
      { name := "state", ty := .text },
      { name := "updated_at_s", ty := .int },
      { name := "version", ty := .int },
      { name := "refresh_lease_until_s", ty := .int }
    ]
  }
  toRow r := [
    .text r.provider,
    .text r.subject,
    .text r.refreshTokenEnc,
    r.accessTokenEnc.elim .null .text,
    .int r.expiresAt_s,
    r.scope.elim .null .text,
    .text r.state.toText,
    .int r.updatedAt_s,
    .int r.version,
    .int r.refreshLeaseUntil_s
  ]
  ofRow
    | [.text provider, .text subject, .text refreshTokenEnc, accessVal,
       .int expiresAt_s, scopeVal, .text stateText, .int updatedAt_s, .int version,
       .int refreshLeaseUntil_s] =>
      match accessVal, scopeVal, GrantState.ofText? stateText with
      | .null, .null, some state =>
        some { provider, subject, refreshTokenEnc, accessTokenEnc := none,
               expiresAt_s, scope := none, state, updatedAt_s, version, refreshLeaseUntil_s }
      | .null, .text scope, some state =>
        some { provider, subject, refreshTokenEnc, accessTokenEnc := none,
               expiresAt_s, scope := some scope, state, updatedAt_s, version, refreshLeaseUntil_s }
      | .text access, .null, some state =>
        some { provider, subject, refreshTokenEnc, accessTokenEnc := some access,
               expiresAt_s, scope := none, state, updatedAt_s, version, refreshLeaseUntil_s }
      | .text access, .text scope, some state =>
        some { provider, subject, refreshTokenEnc, accessTokenEnc := some access,
               expiresAt_s, scope := some scope, state, updatedAt_s, version, refreshLeaseUntil_s }
      | _, _, _ => none
    | _ => none
  ofRow_toRow r := by
    rcases r with ⟨_, _, _, a, _, sc, st, _, _, _⟩
    cases a <;> cases sc <;> cases st <;> rfl
  toRow_of_ofRow {r row} h := by
    split at h
    · rename_i p sub ref acc exp sc st upd ver lease
      cases acc <;> cases sc <;> cases hst : GrantState.ofText? st <;> simp only [hst] at h
      all_goals cases h <;> simp [GrantState.toText_of_ofText? hst]
    · cases h
  encodeKey k := [.text k.1, .text k.2]
  decodeKey
    | [.text p, .text s] => some (p, s)
    | _ => none
  keyOf r := (r.provider, r.subject)
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by
    split at h
    · cases h; rfl
    · cases h
  encodeKey_keyOf _ := rfl

abbrev tableCodec (cfg : Config := {}) : TableCodec (String × String) OAuthTokenRow := table cfg

/-- Persist (insert or replace) an active OAuth grant row with encrypted tokens, advancing
`version` past any previous row so in-flight refreshes/revocations of an older grant become stale. -/
def store {Db E : Type} [DbState Db] (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject refreshTokenEnc : String)
    (accessTokenEnc : Option String) (expiresAt_s : Int64)
    (scope : Option String) (now_s : Int64) : TxnM Db E Unit := do
  let nextVersion := match ← ref.get (provider, subject) with
    | some prev => prev.version + 1
    | none => 0
  discard <| ref.upsert {
    provider, subject, refreshTokenEnc, accessTokenEnc, expiresAt_s, scope,
    state := .active, updatedAt_s := now_s, version := nextVersion,
    refreshLeaseUntil_s := 0
  }

/-- Read the stored OAuth grant row for `(provider, subject)`. Works in both `QueryM` and `TxnM`. -/
def get {Db E : Type} [DbState Db] {eff : Effect}
    (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) : DbM eff Db E (Option OAuthTokenRow) :=
  ref.get (provider, subject)

/-- Read the stored OAuth grant for `(provider, subject)` only if its state is `.active`. -/
def getActive {Db E : Type} [DbState Db] {eff : Effect}
    (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) : DbM eff Db E (Option OAuthTokenRow) := do
  match ← ref.get (provider, subject) with
  | some r => return if r.state == .active then some r else none
  | none => return none

/-- Atomically claim a bounded refresh lease (`lease_s` seconds from `now_s`) on an active grant
for `(provider, subject)`. When the row is `.active` and no active lease is held
(`r.refreshLeaseUntil_s ≤ now_s`), sets `refreshLeaseUntil_s := now_s + lease_s` and increments
`version`, returning `.claimed next` so the caller uses `next.version` for `rotate`, `revoke`, or
`releaseRefreshLease`. When an active lease is already held (`now_s < r.refreshLeaseUntil_s`),
returns `.inFlight r.refreshLeaseUntil_s` without modifying the row. -/
def claimRefresh {Db E : Type} [DbState Db] (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) (now_s lease_s : Int64) : TxnM Db E ClaimRefreshResult := do
  match ← ref.get (provider, subject) with
  | none => return .absent
  | some r =>
    if r.state != .active then
      return .revoked
    else if now_s < r.refreshLeaseUntil_s then
      return .inFlight r.refreshLeaseUntil_s
    else
      let next : OAuthTokenRow := {
        r with
        refreshLeaseUntil_s := now_s + lease_s
        version := r.version + 1
      }
      discard <| ref.replace next
      return .claimed next

/-- Compare-and-swap release of a refresh lease after a transient or rejected refresh failure: clears
`refreshLeaseUntil_s := 0` (leaving tokens and `state` intact) and increments `version` only when
the row is `.active` and `r.version == expectedVersion`. Returns `.stale` if another transaction
already updated the row. -/
def releaseRefreshLease {Db E : Type} [DbState Db]
    (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) : TxnM Db E CasResult := do
  match ← ref.get (provider, subject) with
  | none => return .absent
  | some r =>
    if r.state != .active then
      return .revoked
    else if r.version != expectedVersion then
      return .stale
    else
      let next : OAuthTokenRow := {
        r with
        refreshLeaseUntil_s := 0
        version := r.version + 1
      }
      discard <| ref.replace next
      return .applied

/-- Compare-and-swap update of an active grant after a successful token refresh: applies only when
the row is `.active` and `r.version == expectedVersion`, clearing `refreshLeaseUntil_s := 0` and
incrementing `version`. Returns `.applied` on success, `.absent` if missing, `.revoked` if already
revoked (never resurrects), or `.stale` if a concurrent transaction already updated the grant
(leaving it untouched). -/
def rotate {Db E : Type} [DbState Db] (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (newAccessTokenEnc : String) (newExpiresAt_s : Int64)
    (rotatedRefreshTokenEnc : Option String) (newScope : Option String)
    (now_s : Int64) : TxnM Db E CasResult := do
  match ← ref.get (provider, subject) with
  | none => return .absent
  | some r =>
    if r.state != .active then
      return .revoked
    else if r.version != expectedVersion then
      return .stale
    else
      let next : OAuthTokenRow := {
        r with
        refreshTokenEnc := rotatedRefreshTokenEnc.getD r.refreshTokenEnc
        accessTokenEnc := some newAccessTokenEnc
        expiresAt_s := newExpiresAt_s
        scope := newScope.orElse (fun _ => r.scope)
        updatedAt_s := now_s
        version := r.version + 1
        refreshLeaseUntil_s := 0
      }
      discard <| ref.replace next
      return .applied

/-- Compare-and-swap revocation of an active grant: applies only when the row is `.active` and
`r.version == expectedVersion`, wiping its encrypted tokens (`refreshTokenEnc := ""`,
`accessTokenEnc := none`, `expiresAt_s := 0`), clearing `refreshLeaseUntil_s := 0`, setting
`state := .revoked`, and incrementing `version`. Returns `.stale` (leaving a concurrently rotated
grant intact!) if `r.version ≠ expectedVersion`. -/
def revoke {Db E : Type} [DbState Db] (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) (now_s : Int64) : TxnM Db E CasResult := do
  match ← ref.get (provider, subject) with
  | none => return .absent
  | some r =>
    if r.state != .active then
      return .revoked
    else if r.version != expectedVersion then
      return .stale
    else
      let next : OAuthTokenRow := {
        r with
        refreshTokenEnc := ""
        accessTokenEnc := none
        expiresAt_s := 0
        state := .revoked
        updatedAt_s := now_s
        version := r.version + 1
        refreshLeaseUntil_s := 0
      }
      discard <| ref.replace next
      return .applied

/-- Delete the stored OAuth grant row for `(provider, subject)`. -/
def delete {Db E : Type} [DbState Db] (ref : TableRef Db (String × String) OAuthTokenRow)
    (provider subject : String) : TxnM Db E Bool :=
  ref.delete (provider, subject)

end OAuthTokens

end Lanes.Auth.Rows
