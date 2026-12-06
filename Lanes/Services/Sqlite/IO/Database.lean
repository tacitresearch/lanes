/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Store
public import Lanes.Services.Sqlite.IO.Session
public import Lanes.Lib.Net.IO.Pool
public import Lanes.Db.Ids
public import Lanes.Db.MigrationText
public import Lanes.Web.IO.Memory

/-!
SQLite as the store `main` chooses (`Http.WebStore`): `Sqlite.Database`, on a file or on a
database in memory (`:memory:`). It decides nothing: what is sent is
`Lanes/Services/Sqlite/Store.lean`'s and `Lanes/Services/Sqlite/Attempt.lean`'s, whether to try
again is `Retry.next`'s, which ids a call has is `Ids.Supply`'s, and connection pooling is the
proved `Lanes.Pool.Runner` (`Lanes/Lib/Net/IO/Pool.lean`).

- **Pooling & Threads.** Connections are managed by `Lanes.Pool.Runner` with explicit `connections`,
  `waiting_max`, and bounded `checkoutTimeout_ms` (no unbounded channel waits, no waiting-counter
  leaks, and no deficit deadlocks when a poisoned connection is discarded). On tasks, blocking
  SQLite work runs on Lean's shared task pool (`IO.asTask`) rather than spawning a `.dedicated` OS
  thread per attempt. On a core's loop it runs synchronously on an offload thread
  (`Cores.Seat.offload`). A `:memory:` database keeps one persistent connection so its contents
  survive across calls.
- **`start`** runs, in one `BEGIN IMMEDIATE` transaction, the migrations not yet run, each
  recorded with the hash of its text, and for a database in memory the program's tables not
  there. A migration that ran and has changed refuses the start, and nothing is run
  (`Store.migrationSteps`). Then it compares the program's tables with the file's
  (`Store.tablesDiff`), and refuses a program on any difference, or whose calls take more ids than
  a block.
- **Ids** come from `lanes_ids`, a block at a time, in a transaction of their own (`Store.take`),
  so a file gives no id twice in any of its lives. A database in memory begins at random below
  `Memory.begin_max` blocks of `Memory.block`, as the store in memory does.
-/

public section

namespace Lanes.Sqlite

open Std.Async Lanes.Db

/-- Every limit and wait of a database. -/
structure Config where
  /-- Connections to a file. `:memory:` has one. -/
  connections : Nat := 4
  /-- Maximum attempts waiting for a connection before answering `unavailable`. -/
  waiting_max : Nat := 1024
  /-- Maximum wait for a free connection from the pool before failing the attempt. -/
  checkoutTimeout_ms : Nat := 5000
  /-- How long a statement waits for a lock another connection holds. -/
  busy_ms : UInt32 := 5000
  /-- Attempts of one call, the first included. -/
  attempts_max : Nat := 5
  /-- The longest wait before the second attempt, doubled for each later one up to
  `backoffMax_ms` (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  /-- The ids `lanes_ids` gives at a time; no call may take more. -/
  block : Nat := 1024
  statements_max : Nat := 256
  /-- Accept extra nullable or defaulted columns during startup schema verification for rolling
  deploys. Defaults to `false` (strict). -/
  allowExtraColumns : Bool := false
  /-- The most live announcements kept for listeners behind; one further behind hears `lost`. -/
  heard_max : Nat := 1024
  /-- The most live listeners at once; one more is refused. -/
  listeners_max : Nat := 64

private structure PooledSession where
  session : Session
  reusable : IO.Ref Bool

private structure LiveState where
  commits : Nat := 0
  heard : Array (Nat × List Change) := #[]
  heardHead : Nat := 0

private def pushHeard (heard : Array (Nat × List Change)) (head cap : Nat)
    (entry : Nat × List Change) : Array (Nat × List Change) × Nat :=
  if cap == 0 then (#[], 0)
  else if heard.size < cap then (heard.push entry, 0)
  else (heard.setIfInBounds head entry, (head + 1) % cap)

/-- SQLite as an application's store. Every program started on it shares its pooled connections,
its source of ids, its live announcements, and its counts. -/
structure Database where
  private mk ::
  path : String
  cfg : Config
  migrations : List (String × String)
  counts : Option Counts
  private pool : Lanes.Pool.Runner PooledSession
  private supply : IO.Ref Ids.Supply
  /-- Where `lanes_ids` begins, if it holds no row. -/
  private first : Nat
  private live : IO.Ref LiveState
  private listeners : IO.Ref (Array (Nat × Std.CloseableChannel Unit))
  private nextListener : IO.Ref Nat

namespace Database

def memory (path : String) : Bool := path == ":memory:"

/-- A connection made ready: the pragmas of a file, each answered. -/
def connect (path : String) (cfg : Config) : IO Session := do
  let s ← Session.open path cfg.busy_ms cfg.statements_max
  for (sql, want) in Store.pragmas (memory path) do
    match ← s.exec (.statement { sql }), want with
    | .error message _, _ => throw (IO.userError s!"sqlite: {sql}: {message}")
    | .rows got, some want =>
      unless got == want do throw (IO.userError s!"sqlite: {sql}: answered {repr got.toList}")
    | .rows _, none => pure ()
  return s

/-- The database at `path`, or one in memory for `:memory:`, validating that it can be opened and
configuring its `Lanes.Pool.Runner`. Throws on an empty path or when the file cannot be opened.
`begin` is where a database in memory begins its ids, drawn at random unless given. -/
def «open» (path : String) (migrations : List (String × String) := []) (counts : Option Counts := none)
    (cfg : Config := {}) (begin : Option (Fin Memory.begin_max) := none) : IO Database := do
  if path.isEmpty then throw (IO.userError "sqlite: no path: give a file, or :memory:")
  let initial ← connect path cfg
  let prefetched ← IO.mkRef (some initial)
  let isMem := memory path
  let policy : Lanes.Pool.Config := {
    max := if isMem then 1 else max 1 cfg.connections
    waiting_max := cfg.waiting_max }
  let openConn : Async (Option PooledSession) := do
    if let some s ← prefetched.modifyGet fun cur => (cur, none) then
      return some { session := s, reusable := ← IO.mkRef true }
    if isMem then
      return none
    match ← Async.ofIOTask (IO.asTask (connect path cfg)) with
    | .ok s => return some { session := s, reusable := ← IO.mkRef true }
    | .error _ => return none
  let isReusable (ps : PooledSession) : BaseIO Bool :=
    if isMem then pure true else ps.reusable.get
  let pool ← Lanes.Pool.Runner.new policy openConn isReusable (fun _ => pure ())
  let first ← if isMem then
      pure (1 + (← match begin with | some b => pure b | none => Memory.Database.drawBegin).val * Memory.block)
    else pure 1
  return { path, cfg, migrations, counts, pool, supply := ← IO.mkRef {}, first,
           live := ← IO.mkRef {}, listeners := ← IO.mkRef #[], nextListener := ← IO.mkRef 0 }

/-- Open a SQLite database with typed `Migration`s (including `Migration.ofOps`), compiling them
to SQLite SQL in name-sorted order. -/
def openMigrations (path : String) (migrations : List Migration) (before : Schema := [])
    (counts : Option Counts := none) (cfg : Config := {})
    (begin : Option (Fin Memory.begin_max) := none) : IO Database :=
  «open» path (Store.migrationFiles migrations before) counts cfg begin

/-- Settle a session after `job` ran on it. A job that threw may leave a transaction open: roll it
back and mark a file-backed connection non-reusable if rollback does not restore autocommit, so
`Lanes.Pool.Runner` closes it and dials a fresh replacement automatically. A `:memory:` database
keeps its one connection. -/
private def finishSession {α : Type} (db : Database) (ps : PooledSession)
    (result : Except IO.Error α) : BaseIO (Option α) := do
  match result with
  | .ok a => return some a
  | .error _ =>
    discard <| (ps.session.exec .rollback).toBaseIO
    let ended ← (ps.session.conn.autocommit).toBaseIO
    match ended, memory db.path with
    | .ok true, _ | .ok false, true | .error _, true => pure ()
    | .ok false, false | .error _, false => ps.reusable.set false
    return none

/-- Run `job` on a pooled connection on Lean's shared task pool within `checkoutTimeout_ms`;
`none` if the pool is full, timed out, closed, or `job` threw. Always checks the session back in
via `try/finally`. -/
def onConnection {α : Type} (db : Database) (job : Session → IO α) : Async (Option α) := do
  match ← db.pool.checkout db.cfg.checkoutTimeout_ms with
  | .error _ => return none
  | .ok (connId, ps) =>
    let settled ← IO.mkRef false
    try
      let res ← Async.ofIOTask (IO.asTask (job ps.session))
      let out ← db.finishSession ps res
      settled.set true
      return out
    finally
      unless ← settled.get do
        unless memory db.path do ps.reusable.set false
      db.pool.checkin connId ps

/-- Run `job` on a pooled connection on this thread (for a core's offload thread), waiting up to
`checkoutTimeout_ms`; `none` if the pool is full, timed out, closed, or `job` threw. -/
def onConnectionHere {α : Type} (db : Database) (job : Session → IO α) : BaseIO (Option α) := do
  let checkedOut ← match ← (db.pool.checkout db.cfg.checkoutTimeout_ms).asTask.toBaseIO with
    | .error _ => return none
    | .ok task =>
      match ← IO.wait task with
      | .ok (.ok pair) => pure (some pair)
      | .ok (.error _) | .error _ => pure none
  let some (connId, ps) := checkedOut | return none
  let res ← (job ps.session).toBaseIO
  let out ← db.finishSession ps res
  match ← (db.pool.checkin connId ps).asTask.toBaseIO with
  | .ok t => discard <| IO.wait t
  | .error _ => pure ()
  return out

def count {Q : Type} (db : Database) (kind : Q → String) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := db.counts then c.count (kind q) f

/-- Record committed live changes strictly after SQLite `COMMIT` succeeds, advancing the commit
version and waking all listeners. -/
private def publish (db : Database) (liveTables : List String) (changes : List Change) :
    BaseIO Unit := do
  let filtered := if liveTables.isEmpty then changes else changes.filter fun c => liveTables.contains c.table
  if filtered.isEmpty then return
  db.live.modify fun ⟨commits, heard, heardHead⟩ =>
    let k := commits + 1
    let (heard, heardHead) := pushHeard heard heardHead db.cfg.heard_max (k, filtered)
    ⟨k, heard, heardHead⟩
  for (_, l) in ← db.listeners.get do discard <| l.trySend ()

/-- Listen from the commit after `cursor`: tell `hear` each commit kept since, or `lost` when some
were let go. -/
def catchUp (db : Database) (hear : Heard → BaseIO Unit) (cursor : Nat) : BaseIO Nat := do
  let target := (← db.live.get).commits
  let mut cursor := cursor
  for _ in [cursor:target] do
    let st ← db.live.get
    match st.heard[st.heardHead]? with
    | none => return max cursor st.commits
    | some (first, _) =>
      if cursor + 1 < first then
        hear (.lost (Version.ofCount st.commits))
        return st.commits
      let offset := cursor + 1 - first
      if offset < st.heard.size then
        match st.heard[(st.heardHead + offset) % st.heard.size]? with
        | none => return max cursor st.commits
        | some (k, cs) =>
          hear (.commit (Version.ofCount k) cs)
          cursor := k
      else return max cursor st.commits
  return cursor

/-- Tell `hear` `lost` with the version now, then each commit after it; or refuse past
`cfg.listeners_max`. What it returns stops it. -/
def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) := do
  let woken ← Std.CloseableChannel.new (some 1)
  let n ← db.nextListener.modifyGet fun n => (n, n + 1)
  let taken ← db.listeners.modifyGet fun ls =>
    if ls.size < db.cfg.listeners_max then (true, ls.push (n, woken)) else (false, ls)
  unless taken do throw (IO.userError s!"sqlite has {db.cfg.listeners_max} listeners already")
  let start := (← db.live.get).commits
  hear (.lost (Version.ofCount start))
  let ready ← IO.Promise.new
  let run : IO Unit := do
    ready.resolve ()
    let mut cursor := start
    repeat
      let some () ← woken.sync.recv | break
      cursor ← db.catchUp hear cursor
  discard <| IO.asTask run (prio := .dedicated)
  discard <| IO.wait ready.result?
  return do
    db.listeners.modify (·.filter (·.1 != n))
    discard woken.close.toBaseIO

/-- One attempt of `t`: a transaction with no operation takes no connection. -/
def attempt {A : Type} (db : Database) (query : Bool) (t : Txn A) : Async (Attempt A) := do
  match Stage.begin query t with
  | .done a => return a
  | .send request stage =>
    match ← db.onConnection (fun s => s.attempt (.send request stage)) with
    | some a => return a
    | none => return .dropped

/-- One live-tracked attempt of `t` (capturing `Change`s via `RETURNING`). -/
def attemptTracked {A : Type} (db : Database) (query : Bool) (t : Txn A) :
    Async (Attempt (A × List Change)) := do
  match TrackedStage.begin query t with
  | .done a => return a
  | .send request stage =>
    match ← db.onConnection (fun s => s.attemptTracked (.send request stage)) with
    | some a => return a
    | none => return .dropped

/-- The attempts of a transaction, each counted by `counted`, tried again as `Retry.next` says. -/
def attempts {A : Type} (db : Database) (query : Bool) (t : Txn A)
    (counted : Attempt A → BaseIO Unit := fun _ => pure ()) : Async (Result A) := do
  for n in [0:db.cfg.attempts_max] do
    let a ← db.attempt query t
    counted a
    if let some r := Retry.next db.cfg.attempts_max n a then return r
    -- Not `IO.rand`: calls that conflicted draw at once, and its generator is not drawn atomically.
    let jitter ← Random.randomNat 4
    Std.Async.sleep (.ofNat (Retry.backoff_ms db.cfg.backoff_ms db.cfg.backoffMax_ms n jitter))
  return .failed .unavailable

/-- The attempts of a live-tracked transaction, returning `(a, changes)` on commit. -/
def attemptsTracked {A : Type} (db : Database) (query : Bool) (t : Txn A)
    (counted : Attempt (A × List Change) → BaseIO Unit := fun _ => pure ()) :
    Async (Result (A × List Change)) := do
  for n in [0:db.cfg.attempts_max] do
    let a ← db.attemptTracked query t
    counted a
    if let some r := Retry.next db.cfg.attempts_max n a then return r
    let jitter ← Random.randomNat 4
    Std.Async.sleep (.ofNat (Retry.backoff_ms db.cfg.backoff_ms db.cfg.backoffMax_ms n jitter))
  return .failed .unavailable

/-- The first of `n` ids no other call is given, of a block the supply holds; `none` if it
holds none with `n` left. -/
def held (db : Database) (n : Nat) : BaseIO (Option Nat) :=
  if n = 0 then pure (some 0) else db.supply.modifyGet (·.take 1 n)

/-- The first of `n` ids, of the block `Store.take` gave, the rest of it held; `none` if no block
was taken. -/
def taken (db : Database) (n : Nat) (fresh : Bool := false) : Result Nat → BaseIO (Option Nat)
  | .committed first => do
    let used := if fresh then max 1 n else n
    db.supply.modify (·.refill 1 first db.cfg.block used)
    return some first
  | .failed _ | .unknown => return none

/-- The first of `n` ids no other call is given; `none` if no block could be taken. -/
def draw (db : Database) (n : Nat) (fresh : Bool := false) : Async (Option Nat) := do
  if !fresh then
    if let some first ← db.held n then return some first
  db.taken n fresh (← db.attempts false (Store.take db.cfg.block))

/-- A call's context at `now_ms`, of its first id and 8 random bytes; `none` if they could not be
read. -/
def contextAt (ids first now_ms : Nat) : BaseIO (Option (Handler.Ctx ids)) := do
  match ← Random.randomUInt64.toBaseIO with
  | .ok seed => return some (Ids.context { now_ms, seed } first ids)
  | .error _ => return none

/-- A call's context; `none` if no ids could be drawn, or 8 random bytes could not be read. -/
def context (db : Database) (ids : Nat) (fresh : Bool := false) : Async (Option (Handler.Ctx ids)) := do
  let some first ← db.draw ids fresh | return none
  let ctx ← contextAt ids first (← Clock.wallMs)
  return ctx.map fun c => if fresh then { c with order := first } else c

def call {Q A : Type} (db : Database) (p : Program Q A) (q : Q) : Async (Result A) := do
  db.count p.kind q (·.called)
  let trackLive := (p.queries q).isNone && (!p.liveTables.isEmpty || !(← db.listeners.get).isEmpty)
  let result ← match ← db.context p.handler.ids (p.ordered q) with
    | some c =>
      if trackLive then
        let counted := fun (a : Attempt (A × List Change)) => db.count p.kind q (·.attempted a)
        match ← db.attemptsTracked false (p.handler.txnAt c q) counted with
        | .committed (a, cs) =>
          db.publish p.liveTables cs
          pure (.committed a)
        | .failed why => pure (.failed why)
        | .unknown => pure .unknown
      else
        let counted := fun (a : Attempt A) => db.count p.kind q (·.attempted a)
        db.attempts (p.queries q).isSome (p.handler.txnAt c q) counted
    | none => pure (.failed .unavailable)
  db.count p.kind q (·.ended result)
  return result

/-- A live query's answer, with the version it read at and its spans; fails if `q` is not a live
query or reads a table not listed in `p.liveTables`. -/
def watch {Q A : Type} (db : Database) (p : Program Q A) (q : Q) :
    Async (Result (A × Version × List Span)) := do
  match p.queries q with
  | none => return .failed (.aborted "a live route's request is not a query")
  | some r =>
    if !p.live q then return .failed (.aborted "the program does not name this query live")
    db.count p.kind q (·.called)
    -- Read commit version strictly before BEGIN DEFERRED so the snapshot is at least this version.
    let ver := (← db.live.get).commits
    let counted := fun (a : Attempt (A × List Span)) => db.count p.kind q (·.attempted a)
    let raw ← db.attempts true r.val.withReads.txn counted
    let result := liveChecked p.liveTables (match raw with
      | .committed (a, spans) => .committed (a, Version.ofCount ver, spans)
      | .failed why => .failed why
      | .unknown => .unknown)
    db.count p.kind q (·.ended result)
    return result

private def sqliteLiveChecked {E α : Type} (liveTables : List String)
    (r : Outcome E (α × Version × List Span)) : Outcome E (α × Version × List Span) :=
  match r with
  | .ok (a, v, spans) =>
    if spans.all fun sp => liveTables.contains sp.table then .ok (a, v, spans)
    else .failed "a live query read a table that the program does not name live"
  | .aborted e => .aborted e
  | .failed why => .failed why
  | .unknown why => .unknown why

/-- Execute a typed `DbM` program on SQLite with `PRAGMA query_only = ON` on read-only runs,
lazy retry-memoized `freshId` (`IdMemo`), conflict retry/backoff, and live announcements. -/
def runDbM {eff : Effect} {S E α : Type} (db : Database) (query : Bool) (t : DbM eff S E α)
    (kind : String) (liveTables : List String) : Async (Outcome E (α × List Span)) := do
  if let some c := db.counts then c.count kind Tally.called
  let moment ← match ← Memory.Database.now.toBaseIO with
    | .ok m => pure m
    | .error _ =>
      if let some c := db.counts then c.count kind (Tally.ended (.failed .unavailable : Result α))
      return .failed (Outcome.failureMessage .unavailable)
  let memo ← IO.mkRef ({} : DbM.IdMemo)
  let drawOne : BaseIO (Option Int64) := do return (← db.held 1).map Int64.ofNat
  let trackLive := !query && (!liveTables.isEmpty || !(← db.listeners.get).isEmpty)
  let blockSize := max 1 db.cfg.block
  let maxRefills := 64
  let mut n := 0
  let mut refills := 0
  while n < db.cfg.attempts_max do
    let first := DbMStage.begin query trackLive moment t
    let outcome : DbMOutcome E α ← match first with
      | .done a => pure (.done a)
      | .needRefill => pure .needRefill
      | .needId .. | .send .. =>
        match ← db.onConnection (fun s =>
          if query then s.withQueryOnly (s.attemptDbM query trackLive moment memo drawOne first)
          else s.attemptDbM query trackLive moment memo drawOne first) with
        | some out => pure out
        | none => pure (.done .dropped)
    match outcome with
    | .needRefill =>
      if refills ≥ maxRefills then
        if let some c := db.counts then c.count kind (Tally.ended (.failed .unavailable : Result α))
        return .failed (Outcome.failureMessage .unavailable)
      refills := refills + 1
      match ← db.attempts false (Store.take blockSize) with
      | .committed firstId =>
        db.supply.modify (·.refill 1 firstId blockSize 0)
      | .failed _ | .unknown =>
        if let some c := db.counts then c.count kind (Tally.ended (.failed .unavailable : Result α))
        return .failed (Outcome.failureMessage .unavailable)
    | .done a =>
      if let some c := db.counts then c.count kind (Tally.attempted a.toAttempt)
      match a with
      | .committed (val, changes, spans) =>
        if trackLive then db.publish liveTables changes
        if let some c := db.counts then c.count kind (Tally.ended (.committed val))
        return .ok (val, spans)
      | .abortedE e =>
        if let some c := db.counts then c.count kind (Tally.ended (.failed (.aborted "aborted") : Result α))
        return .aborted e
      | .aborted why =>
        if let some c := db.counts then c.count kind (Tally.ended (.failed (.aborted why) : Result α))
        return .failed why
      | .error code =>
        let f := Failure.error code
        if let some c := db.counts then c.count kind (Tally.ended (.failed f : Result α))
        return .failed (Outcome.failureMessage f)
      | .unknown =>
        if let some c := db.counts then c.count kind (Tally.ended (.unknown : Result α))
        return .unknown "commit outcome unknown"
      | .conflict | .dropped =>
        match Retry.next db.cfg.attempts_max n a.toAttempt with
        | some (.committed (val, changes, spans)) =>
          if trackLive then db.publish liveTables changes
          if let some c := db.counts then c.count kind (Tally.ended (.committed val))
          return .ok (val, spans)
        | some (.failed why) =>
          if let some c := db.counts then c.count kind (Tally.ended (.failed why : Result α))
          return .failed (Outcome.failureMessage why)
        | some .unknown =>
          if let some c := db.counts then c.count kind (Tally.ended (.unknown : Result α))
          return .unknown "commit outcome unknown"
        | none =>
          let jitter ← Random.randomNat 4
          Std.Async.sleep (.ofNat (Retry.backoff_ms db.cfg.backoff_ms db.cfg.backoffMax_ms n jitter))
          n := n + 1
  if let some c := db.counts then c.count kind (Tally.ended (.failed .unavailable : Result α))
  return .failed (Outcome.failureMessage .unavailable)

/-- Execute a read-only `QueryME` on SQLite via `SqlOp` + `decode` under `PRAGMA query_only = ON`. -/
def runQuery {S E α : Type} (db : Database) (q : QueryME S E α) (kind : String := "query") :
    Async (Outcome E α) := do
  return (← db.runDbM true q kind []).map (·.1)

/-- Execute a write `TxnME` on SQLite via `SqlOp` + `decode` with lazy retry-memoized `freshId`
and live announcements. -/
def runTxn {S E α : Type} (db : Database) (t : TxnME S E α) (kind : String := "txn")
    (liveTables : List String := []) : Async (Outcome E α) := do
  return (← db.runDbM false t kind liveTables).map (·.1)

/-- Watch a live `QueryME` on SQLite, returning `(answer, version, spans)` checked against
`liveTables`. -/
def watchQuery {S E α : Type} (db : Database) (q : QueryME S E α) (liveTables : List String)
    (kind : String := "watch") : Async (Outcome E (α × Version × List Span)) := do
  -- Read commit version strictly before BEGIN DEFERRED so the snapshot is at least this version.
  let ver := (← db.live.get).commits
  return sqliteLiveChecked liveTables <|
    (← db.runDbM true q kind []).map fun (a, spans) => (a, Version.ofCount ver, spans)

/-- Execute a standalone read-only `RawQuery` on SQLite under `PRAGMA query_only = ON`. Kept
outside `DbM` so raw SQL can never be lifted into a writable `TxnM`. -/
def runRawQuery {S E α : Type} (db : Database) (q : RawQuery S E α)
    (kind : String := "rawQuery") : Async (Outcome E α) := do
  if let some c := db.counts then c.count kind Tally.called
  let op := q.toSqlOp
  unless op.valid do
    let out : Outcome E α := .failed "invalid raw SQL query"
    if let some c := db.counts then c.count kind (Tally.ended out.toTallyResult)
    return out
  let stmt := Sql.sqlOpStatement op false
  let mut n := 0
  while n < db.cfg.attempts_max do
    let a : Attempt α ← match ← db.onConnection (fun s => s.withQueryOnly do
        match Sql.classify (← s.exec (.begin true)) with
        | .rows _ =>
          let ans ← s.exec (.statement stmt)
          match Sql.replySqlOp op false ans with
          | .error ended =>
            discard <| s.exec .rollback
            return ended
          | .ok (res, _) =>
            match res with
            | .rows rs =>
              match q.decode rs with
              | .ok v =>
                let c := Sql.committed v (← s.exec .commit)
                match c with
                | .committed _ => return c
                | .aborted _ | .conflict | .dropped | .unknown | .error _ =>
                  discard <| s.exec .rollback
                  return c
              | .error why =>
                discard <| s.exec .rollback
                return .aborted why
            | .row _ | .count _ | .bool _ | .agg _ | .unit =>
              discard <| s.exec .rollback
              return .aborted "expected rows from rawRead"
        | .conflict => return .conflict
        | .dropped => return .dropped
        | .error code => return .error code) with
      | some a => pure a
      | none => pure .dropped
    if let some c := db.counts then c.count kind (Tally.attempted a)
    match Retry.next db.cfg.attempts_max n a with
    | some (.committed v) =>
      if let some c := db.counts then c.count kind (Tally.ended (.committed v))
      return .ok v
    | some (.failed why) =>
      if let some c := db.counts then c.count kind (Tally.ended (.failed why : Result α))
      return .failed (Outcome.failureMessage why)
    | some .unknown =>
      if let some c := db.counts then c.count kind (Tally.ended (.unknown : Result α))
      return .unknown "commit outcome unknown"
    | none =>
      let jitter ← Random.randomNat 4
      Std.Async.sleep (.ofNat (Retry.backoff_ms db.cfg.backoff_ms db.cfg.backoffMax_ms n jitter))
      n := n + 1
  if let some c := db.counts then c.count kind (Tally.ended (.failed .unavailable : Result α))
  return .failed (Outcome.failureMessage .unavailable)

/-- Watch a standalone read-only `RawQuery` on SQLite under `PRAGMA query_only = ON`, checking
its declared `tables` footprint against `liveTables`. -/
def watchRawQuery {S E α : Type} (db : Database) (q : RawQuery S E α) (liveTables : List String)
    (kind : String := "watchRaw") : Async (Outcome E (α × Version × List Span)) := do
  let ver := (← db.live.get).commits
  let spans := q.tables.map Span.wholeTable
  return sqliteLiveChecked liveTables <|
    (← db.runRawQuery q kind).map fun a => (a, Version.ofCount ver, spans)

/-- Build a typed `DbM` `TypedStoreE` backed by `db`. Call `db.prepareSchema schema` at startup
to run migrations, verify tables, and seed `lanes_ids`. -/
def typedStoreE (db : Database) {S E : Type} {Cmd : Type → Type}
    (handler : CmdHandlerE S E Cmd) (liveTables : List String := [])
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    TypedStoreE S E Cmd where
  lifetime := if memory db.path then .process else .durable
  query q := db.runQuery q
  exec cmd := db.runTxn (handler.run cmd) (cmdKind cmd) liveTables

/-- Build a typed `DbM` `TypedStore` backed by `db`. -/
def typedStore (db : Database) {S : Type} {Cmd : Type → Type}
    (handler : CmdHandler S Cmd) (liveTables : List String := [])
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    TypedStore S Cmd :=
  db.typedStoreE handler liveTables cmdKind

/-- Each statement of `sqls`, stopping at the first error. -/
def execAll (s : Session) (what : String) (sqls : List (String × Array Value)) : IO (List String) := do
  for (sql, params) in sqls do
    if let .error message code ← s.exec (.statement { sql, params }) then
      return [s!"{what}: {sql}: {message} ({code})"]
  return []

/-- In one `BEGIN IMMEDIATE` transaction: the table of migrations, the steps `Store.migrationSteps`
gives (the start refused if a migration that ran has changed), the table of ids, and for a database in memory the program's tables not there.
The errors, if any; a transaction with an error is rolled back. -/
def prepareTables (db : Database) (s : Session) (schema : Schema) : IO (List String) := do
  if let .error message _ ← s.exec (.begin false) then return [s!"BEGIN: {message}"]
  let steps ← match ← s.exec (.statement { sql := Store.migrationsCreate }), ← s.exec (.statement { sql := Store.hashColumnQuery }) with
    | .rows _, .rows answer =>
      match Store.hashColumn answer with
      | some column =>
        match ← s.exec (.statement { sql := Store.migrationsRead column }) with
        | .rows rows => pure (Store.migrationSteps column rows db.migrations)
        | .error message _ => pure (.error [s!"the migrations run: {message}"])
      | none => pure (.error ["the table of migrations: an answer not of its shape"])
    | .rows _, .error message _ | .error message _, .rows _ | .error message _, .error .. =>
      pure (.error [s!"the table of migrations: {message}"])
  let mut errors := match steps with
    | .ok _ => []
    | .error why => why
  if let .ok todo := steps then
    for (what, sql, params) in todo do
      if errors.isEmpty then errors ← execAll s what [(sql, params)]
  if errors.isEmpty then
    let made := (Sql.create Store.idsTable (ifAbsent := true))
      ++ (if memory db.path then schema.flatMap (Sql.create · (ifAbsent := true)) else [])
    errors ← execAll s "the store's tables" (made.map (·, #[]))
  if errors.isEmpty then
    if let .error message _ ← s.exec .commit then errors := [s!"COMMIT: {message}"]
  unless errors.isEmpty do discard <| s.exec .rollback
  return errors

/-- How the tables, indexes, and foreign keys `schema` declares differ from the file's. -/
def checkTables (s : Session) (schema : Schema) (allowExtraColumns : Bool := false) :
    IO (List String) := do
  match ← s.exec (.statement { sql := Store.catalogQuery }) with
  | .rows rows =>
    match Store.readCatalog rows with
    | some held =>
      match ← s.exec (.statement { sql := Store.collationsQuery }) with
      | .rows colls =>
        match ← s.exec (.statement { sql := Store.indexesQuery }) with
        | .rows idxRows =>
          match Store.readIndexes idxRows with
          | some idxs =>
            match ← s.exec (.statement { sql := Store.foreignKeysQuery }) with
            | .rows fkRows =>
              match Store.readForeignKeys fkRows with
              | some fks =>
                match ← s.exec (.statement { sql := Store.tableDefsQuery }) with
                | .rows defRows =>
                  match Store.readTables defRows with
                  | some defs =>
                    return Store.tablesDiff schema held allowExtraColumns
                      ++ (Store.collationsDiff schema colls ++ Store.tableDefsDiff schema defs).eraseDups
                      ++ Store.indexesDiff schema idxs
                      ++ Store.foreignKeysDiff schema fks
                  | none => return ["the catalog's table definitions: an answer not of its shape"]
                | .error message _ => return [s!"the catalog's table definitions: {message}"]
              | none => return ["the catalog's foreign keys: an answer not of its shape"]
            | .error message _ => return [s!"the catalog's foreign keys: {message}"]
          | none => return ["the catalog's indexes: an answer not of its shape"]
        | .error message _ => return [s!"the catalog's indexes: {message}"]
      | .error message _ => return [s!"the catalog's collations: {message}"]
    | none => return ["the catalog: an answer not of its shape"]
  | .error message _ => return [s!"the catalog: {message}"]

/-- Run pending migrations, verify `schema` (tables, indexes, foreign keys, collations, options),
and seed `lanes_ids`. Returns `[]` on success or the list of startup problems. -/
def prepareSchema (db : Database) (schema : Schema) : Async (List String) := do
  let prepared ← db.onConnection fun s => do
    let errors ← db.prepareTables s schema
    if !errors.isEmpty then return errors
    return (← checkTables s schema db.cfg.allowExtraColumns)
  let problems := prepared.getD ["no connection was free to prepare the tables"]
  unless problems.isEmpty do return problems
  match ← db.attempts false (Store.seed db.first) with
  | .committed () => return []
  | .failed _ | .unknown => return ["the source of ids could not be made"]

def tooManyIds {Q A : Type} (db : Database) (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store gives: {db.cfg.block}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  unless p.handler.ids ≤ db.cfg.block do return .error [db.tooManyIds p]
  let prepared ← db.onConnection fun s => do
    let errors ← db.prepareTables s p.schema
    if !errors.isEmpty then return errors
    return (← checkTables s p.schema db.cfg.allowExtraColumns)
  let problems := prepared.getD ["no connection was free to prepare the tables"]
  unless problems.isEmpty do return .error problems
  match ← db.attempts false (Store.seed db.first) with
  | .committed () => return .ok { call := db.call p, watch := some (db.watch p) }
  | .failed _ | .unknown => return .error ["the source of ids could not be made"]

/-! ## On a core's loop -/

/-- An attempt from `request` at `stage` on a free connection on this thread, written to `ran`;
`dropped` if it threw. The work an offload thread runs: it holds none of a core's state. -/
def attemptHere {A : Type} (db : Database) (request : Request) (stage : Stage A)
    (ran : IO.Ref (Attempt A)) : IO Unit := do
  ran.set ((← db.onConnectionHere (·.attempt (.send request stage))).getD .dropped)

/-- A live-tracked attempt run on a free connection on this thread. -/
def attemptTrackedHere {A : Type} (db : Database) (request : Request) (stage : TrackedStage A)
    (ran : IO.Ref (Attempt (A × List Change))) : IO Unit := do
  ran.set ((← db.onConnectionHere (·.attemptTracked (.send request stage))).getD .dropped)

/-- What one core holds of a database: its part of the counts, and the attempts that wait out
their backoff, each with when it is due. Made on the core's thread and used by no other. -/
structure Core (A : Type) where
  db : Database
  seat : Http.Cores.Seat A
  counts : Option Counts
  retries : IO.Ref (Array (Nat × BaseIO Unit × BaseIO Unit))

namespace Core

variable {A : Type}

def count {Q : Type} (core : Core A) (kind : Q → String) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := core.counts then c.count (kind q) f

/-- One attempt of `t`, off the core's thread, on a free connection; `ended` is told on the core's
thread how it ended (`Offloaded.classify`). A transaction with no operation takes no connection. -/
def attempt {B : Type} (core : Core A) (query : Bool) (t : Txn B) (ended : Attempt B → BaseIO Unit) :
    BaseIO Unit := do
  match Stage.begin query t with
  | .done a => ended a
  | .send request stage =>
    let ran ← IO.mkRef (Attempt.dropped : Attempt B)
    core.seat.offload (core.db.attemptHere request stage ran)
      fun told => do ended (Offloaded.classify (← ran.get) told)

/-- One live-tracked attempt of `t`, off the core's thread, on a free connection. -/
def attemptTracked {B : Type} (core : Core A) (query : Bool) (t : Txn B)
    (ended : Attempt (B × List Change) → BaseIO Unit) : BaseIO Unit := do
  match TrackedStage.begin query t with
  | .done a => ended a
  | .send request stage =>
    let ran ← IO.mkRef (Attempt.dropped : Attempt (B × List Change))
    core.seat.offload (core.db.attemptTrackedHere request stage ran)
      fun told => do ended (Offloaded.classify (← ran.get) told)

/-- Attempt `n` of `t` and the `left - 1` after it, tried again as `Retry.next` says once
`Retry.backoff_ms` has passed, each counted by `counted`; `done` is told the result. -/
def attempts {B : Type} (core : Core A) (query : Bool) (t : Txn B) (counted : Attempt B → BaseIO Unit)
    (done : Result B → BaseIO Unit) : (left n : Nat) → BaseIO Unit
  | 0, _ => done (.failed .unavailable)
  | left + 1, n => core.attempt query t fun a => do
    counted a
    match Retry.next core.db.cfg.attempts_max n a with
    | some r => done r
    | none =>
      let jitter := match ← (Random.randomNat 4).toBaseIO with
        | .ok j => j
        | .error _ => 0
      let cfg := core.db.cfg
      let due := (← core.seat.now_ms) + Retry.backoff_ms cfg.backoff_ms cfg.backoffMax_ms n jitter
      core.retries.modify (·.push (due, core.attempts query t counted done left (n + 1), done (.failed .unavailable)))

/-- Live-tracked attempts of `t` off the core's thread. -/
def attemptsTracked {B : Type} (core : Core A) (query : Bool) (t : Txn B)
    (counted : Attempt (B × List Change) → BaseIO Unit)
    (done : Result (B × List Change) → BaseIO Unit) : (left n : Nat) → BaseIO Unit
  | 0, _ => done (.failed .unavailable)
  | left + 1, n => core.attemptTracked query t fun a => do
    counted a
    match Retry.next core.db.cfg.attempts_max n a with
    | some r => done r
    | none =>
      let jitter := match ← (Random.randomNat 4).toBaseIO with
        | .ok j => j
        | .error _ => 0
      let cfg := core.db.cfg
      let due := (← core.seat.now_ms) + Retry.backoff_ms cfg.backoff_ms cfg.backoffMax_ms n jitter
      core.retries.modify (·.push (due, core.attemptsTracked query t counted done left (n + 1), done (.failed .unavailable)))

/-- The first of `n` ids no other call is given, held or of a block taken off the core's thread;
`done` is told it, or `none` if no block could be taken. -/
def draw (core : Core A) (n : Nat) (fresh : Bool) (done : Option Nat → BaseIO Unit) : BaseIO Unit := do
  if !fresh then
    if let some first ← core.db.held n then return ← done (some first)
  core.attempts false (Store.take core.db.cfg.block) (fun _ => pure ())
    (fun r => do done (← core.db.taken n fresh r)) core.db.cfg.attempts_max 0

def call {Q : Type} (core : Core A) (p : Program Q A) (c : Call Q) : BaseIO Unit := do
  core.count p.kind c.request (·.called)
  let finish := fun (result : Result A) => do
    core.count p.kind c.request (·.ended result)
    core.seat.reply { id := c.id, result }
  let trackLive := (p.queries c.request).isNone
    && (!p.liveTables.isEmpty || !(← core.db.listeners.get).isEmpty)
  core.draw p.handler.ids (p.ordered c.request) fun drawn => do
    let some first := drawn | finish (.failed .unavailable)
    let some ctx ← contextAt p.handler.ids first (← core.seat.wall_ms) | finish (.failed .unavailable)
    let ctx := if p.ordered c.request then { ctx with order := first } else ctx
    if trackLive then
      core.attemptsTracked false (p.handler.txnAt ctx c.request)
        (fun a => core.count p.kind c.request (·.attempted a))
        (fun r => do
          match r with
          | .committed (a, cs) =>
            core.db.publish p.liveTables cs
            finish (.committed a)
          | .failed why => finish (.failed why)
          | .unknown => finish .unknown)
        core.db.cfg.attempts_max 0
    else
      core.attempts (p.queries c.request).isSome (p.handler.txnAt ctx c.request)
        (fun a => core.count p.kind c.request (·.attempted a)) finish core.db.cfg.attempts_max 0

def watch {Q : Type} (core : Core A) (p : Program Q A) (c : Call Q) : BaseIO Unit := do
  match p.queries c.request with
  | none =>
    core.seat.watched { id := c.id, result := .failed (.aborted "a live route's request is not a query") }
  | some r =>
    if !p.live c.request then
      core.seat.watched { id := c.id, result := .failed (.aborted "the program does not name this query live") }
      return
    core.count p.kind c.request (·.called)
    let ver := (← core.db.live.get).commits
    core.attempts true r.val.withReads.txn
      (fun a => core.count p.kind c.request (·.attempted a))
      (fun raw => do
        let result := liveChecked p.liveTables (match raw with
          | .committed (a, spans) => .committed (a, Version.ofCount ver, spans)
          | .failed why => .failed why
          | .unknown => .unknown)
        core.count p.kind c.request (·.ended result)
        core.seat.watched { id := c.id, result })
      core.db.cfg.attempts_max 0

/-- The attempts whose backoff has passed are made. -/
def tick (core : Core A) : BaseIO Unit := do
  let now ← core.seat.now_ms
  let due ← core.retries.modifyGet (·.partition (·.1 ≤ now))
  for (_, retry, _) in due do retry

def wakeAt (core : Core A) : BaseIO (Option Nat) := do
  return (← core.retries.get).foldl (fun earliest (due, _, _) => some (min (earliest.getD due) due)) none

def stop (core : Core A) : BaseIO Unit := do
  let pending ← core.retries.modifyGet fun rs => (rs, #[])
  for (_, _, cancel) in pending do cancel

end Core

/-- Each core runs its calls' attempts off its thread (`Core`). -/
def backend {Q A : Type} (db : Database) (p : Program Q A) : Http.Cores.Backend Q A := fun seat => do
  let core : Core A := { db, seat, counts := ← db.counts.mapM (·.part), retries := ← IO.mkRef #[] }
  return {
    call := core.call p
    watch := some (core.watch p)
    ready := fun _ _ => pure ()
    tick := core.tick
    wakeAt := core.wakeAt
    stop := core.stop }

def loops {Q A : Type} (db : Database) (p : Program Q A) : Except String (Http.Loops p) :=
  if p.handler.ids ≤ db.cfg.block then .ok { backend := db.backend p }
  else .error (db.tooManyIds p)

/-- Close the database's connection pool so idle handles are released and waiting callers stop. -/
def close (db : Database) : IO Unit := do
  match ← db.pool.close.asTask.toBaseIO with
  | .ok t => discard <| IO.wait t
  | .error _ => pure ()

/-- Per-core `Http.Cores.EffectBackend` for SQLite running `QueryME`, `watchQuery`, and `TxnME`
through cancellable offload workers (SQLite's C API is blocking). -/
def effectBackendTxnME (db : Database) (S E : Type) (liveTables : List String := []) :
    Http.Cores.EffectBackend (QueryME S E) (TxnME S E) E where
  State := Http.Cores.Place × IO.Ref (Std.HashMap Http.ReqId (BaseIO Unit))
  openCore := fun place => do
    let cancels ← IO.mkRef ({} : Std.HashMap Http.ReqId (BaseIO Unit))
    return (place, cancels)
  driver := fun (place, cancels) => {
    query := fun id _ q onDone => do
      let outRef ← IO.mkRef (none : Option (Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let res ← IO.wait (← (db.runQuery q).asTask)
        match res with
        | .ok r => outRef.set (some r)
        | .error _ => outRef.set (some (.failed (Outcome.failureMessage .unavailable)))) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "query produced no result")
        | .failed => onDone (.failed "query failed")
        | .expired => onDone (.unknown "query timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    watchQuery := some fun id _ q onDone => do
      let outRef ← IO.mkRef (none : Option (Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let res ← IO.wait (← (db.watchQuery q liveTables).asTask)
        match res with
        | .ok r => outRef.set (some r)
        | .error _ => outRef.set (some (.failed (Outcome.failureMessage .unavailable)))) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "watchQuery produced no result")
        | .failed => onDone (.failed "watchQuery failed")
        | .expired => onDone (.unknown "watchQuery timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    txn := fun id _ t onDone => do
      let outRef ← IO.mkRef (none : Option (Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let res ← IO.wait (← (db.runTxn t "txn" liveTables).asTask)
        match res with
        | .ok r => outRef.set (some r)
        | .error _ => outRef.set (some (.failed (Outcome.failureMessage .unavailable)))) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "transaction produced no result")
        | .failed => onDone (.failed "transaction failed")
        | .expired => onDone (.unknown "transaction timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    cancel := fun id => do
      if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
    stop := do
      let all ← cancels.modifyGet fun m => (m.toList, {})
      for (_, fn) in all do fn
  }

/-- Per-core `Http.Cores.EffectBackend` for SQLite running `QueryM`, `watchQuery`, and `TxnM`
through cancellable offload workers (SQLite's C API is blocking). -/
def effectBackendTxnM (db : Database) (S : Type) (liveTables : List String := []) :
    Http.Cores.EffectBackend (QueryM S) (TxnM S) String :=
  db.effectBackendTxnME S String liveTables

/-- Per-core `Http.Cores.EffectBackend` for SQLite running `QueryME`, `watchQuery`, and a
`CmdHandlerE`. -/
def effectBackendE (db : Database) {S E : Type} {Cmd : Type → Type}
    (handler : CmdHandlerE S E Cmd) (liveTables : List String := [])
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Http.Cores.EffectBackend (QueryME S E) Cmd E where
  State := Http.Cores.Place × IO.Ref (Std.HashMap Http.ReqId (BaseIO Unit))
  openCore := fun place => do
    let cancels ← IO.mkRef ({} : Std.HashMap Http.ReqId (BaseIO Unit))
    return (place, cancels)
  driver := fun (place, cancels) => {
    query := fun id _ q onDone => do
      let outRef ← IO.mkRef (none : Option (Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let res ← IO.wait (← (db.runQuery q).asTask)
        match res with
        | .ok r => outRef.set (some r)
        | .error _ => outRef.set (some (.failed (Outcome.failureMessage .unavailable)))) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "query produced no result")
        | .failed => onDone (.failed "query failed")
        | .expired => onDone (.unknown "query timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    watchQuery := some fun id _ q onDone => do
      let outRef ← IO.mkRef (none : Option (Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let res ← IO.wait (← (db.watchQuery q liveTables).asTask)
        match res with
        | .ok r => outRef.set (some r)
        | .error _ => outRef.set (some (.failed (Outcome.failureMessage .unavailable)))) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "watchQuery produced no result")
        | .failed => onDone (.failed "watchQuery failed")
        | .expired => onDone (.unknown "watchQuery timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    txn := fun id _ cmd onDone => do
      let outRef ← IO.mkRef (none : Option (Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let res ← IO.wait (← (db.runTxn (handler.run cmd) (cmdKind cmd) liveTables).asTask)
        match res with
        | .ok r => outRef.set (some r)
        | .error _ => outRef.set (some (.failed (Outcome.failureMessage .unavailable)))) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "transaction produced no result")
        | .failed => onDone (.failed "transaction failed")
        | .expired => onDone (.unknown "transaction timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    cancel := fun id => do
      if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
    stop := do
      let all ← cancels.modifyGet fun m => (m.toList, {})
      for (_, fn) in all do fn
  }

/-- Per-core `Http.Cores.EffectBackend` for SQLite running `QueryM`, `watchQuery`, and a
`CmdHandler`. -/
def effectBackend (db : Database) {S : Type} {Cmd : Type → Type}
    (handler : CmdHandler S Cmd) (liveTables : List String := [])
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Http.Cores.EffectBackend (QueryM S) Cmd String :=
  db.effectBackendE handler liveTables cmdKind

end Database

instance : Http.WebStore Database where
  lifetime db := if Database.memory db.path then .process else .durable
  start db p := db.start p
  loops db p := db.loops p
  announcements db := some { listen := db.listen }
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Sqlite
