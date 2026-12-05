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

private structure PooledSession where
  session : Session
  reusable : IO.Ref Bool

/-- SQLite as an application's store. Every program started on it shares its pooled connections,
its source of ids and its counts. -/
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
  return { path, cfg, migrations, counts, pool, supply := ← IO.mkRef {}, first }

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

/-- One attempt of `t`: a transaction with no operation takes no connection. -/
def attempt {A : Type} (db : Database) (query : Bool) (t : Txn A) : Async (Attempt A) := do
  match Stage.begin query t with
  | .done a => return a
  | .send request stage =>
    match ← db.onConnection (fun s => s.attempt (.send request stage)) with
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
  let counted := fun (a : Attempt A) => db.count p.kind q (·.attempted a)
  let result ← match ← db.context p.handler.ids (p.ordered q) with
    | some c => db.attempts (p.queries q).isSome (p.handler.txnAt c q) counted
    | none => pure (.failed .unavailable)
  db.count p.kind q (·.ended result)
  return result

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

/-- How the tables and indexes `schema` declares differ from the file's. -/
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
            match ← s.exec (.statement { sql := Store.tableDefsQuery }) with
            | .rows defRows =>
              match Store.readTables defRows with
              | some defs =>
                return Store.tablesDiff schema held allowExtraColumns
                  ++ (Store.collationsDiff schema colls ++ Store.tableDefsDiff schema defs).eraseDups
                  ++ Store.indexesDiff schema idxs
              | none => return ["the catalog's table definitions: an answer not of its shape"]
            | .error message _ => return [s!"the catalog's table definitions: {message}"]
          | none => return ["the catalog's indexes: an answer not of its shape"]
        | .error message _ => return [s!"the catalog's indexes: {message}"]
      | .error message _ => return [s!"the catalog's collations: {message}"]
    | none => return ["the catalog: an answer not of its shape"]
  | .error message _ => return [s!"the catalog: {message}"]

def tooManyIds {Q A : Type} (db : Database) (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store gives: {db.cfg.block}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  unless p.liveTables.isEmpty do
    return .error ["sqlite does not support live tables"]
  unless p.handler.ids ≤ db.cfg.block do return .error [db.tooManyIds p]
  let prepared ← db.onConnection fun s => do
    let errors ← db.prepareTables s p.schema
    if !errors.isEmpty then return errors
    return (← checkTables s p.schema db.cfg.allowExtraColumns)
  let problems := prepared.getD ["no connection was free to prepare the tables"]
  unless problems.isEmpty do return .error problems
  match ← db.attempts false (Store.seed db.first) with
  | .committed () => return .ok { call := db.call p }
  | .failed _ | .unknown => return .error ["the source of ids could not be made"]

/-! ## On a core's loop -/

/-- An attempt from `request` at `stage` on a free connection on this thread, written to `ran`;
`dropped` if it threw. The work an offload thread runs: it holds none of a core's state. -/
def attemptHere {A : Type} (db : Database) (request : Request) (stage : Stage A)
    (ran : IO.Ref (Attempt A)) : IO Unit := do
  ran.set ((← db.onConnectionHere (·.attempt (.send request stage))).getD .dropped)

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
  core.draw p.handler.ids (p.ordered c.request) fun drawn => do
    let some first := drawn | finish (.failed .unavailable)
    let some ctx ← contextAt p.handler.ids first (← core.seat.wall_ms) | finish (.failed .unavailable)
    let ctx := if p.ordered c.request then { ctx with order := first } else ctx
    core.attempts (p.queries c.request).isSome (p.handler.txnAt ctx c.request)
      (fun a => core.count p.kind c.request (·.attempted a)) finish core.db.cfg.attempts_max 0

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
    ready := fun _ _ => pure ()
    tick := core.tick
    wakeAt := core.wakeAt
    stop := core.stop }

def loops {Q A : Type} (db : Database) (p : Program Q A) : Except String (Http.Loops p) :=
  if !p.liveTables.isEmpty then .error "sqlite does not support live tables"
  else if p.handler.ids ≤ db.cfg.block then .ok { backend := db.backend p }
  else .error (db.tooManyIds p)

/-- Close the database's connection pool so idle handles are released and waiting callers stop. -/
def close (db : Database) : IO Unit := do
  match ← db.pool.close.asTask.toBaseIO with
  | .ok t => discard <| IO.wait t
  | .error _ => pure ()

end Database

instance : Http.WebStore Database where
  lifetime db := if Database.memory db.path then .process else .durable
  start db p := db.start p
  loops db p := db.loops p
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Sqlite
