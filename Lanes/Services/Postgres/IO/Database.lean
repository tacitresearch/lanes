/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core

/-!
PostgreSQL as the store `main` chooses (`Http.WebStore`): `Database`. An application names the
store interface, and only its `main` names `Database`.

- `start` runs the migrations not yet run and compares the tables the program declares, and the
  sequence of the store's `Source`, with the database's (`Typed.prepare`). It refuses a program
  on any difference, and a program whose calls take more ids than a block of the source. It then
  runs the program's calls on tasks, with a driver (`Typed.Driver`) made of the program and the
  store.
- `loops` is when the program's calls can run on a core's loop (`Driver.backend`): PostgreSQL at
  one host, given as an address or a name, whatever kind of server it is (`address`), each
  core with an equal share of the pool, and so at most as many cores as the pool has
  connections.
- `metrics` is the counts of every program started on it, when it is given `Counts`.

Every program started on one `Database` shares its pool, its source of ids and its counts. It
decides nothing.
-/

public section

namespace Lanes.Postgres

open Std.Async Lanes.Db Lanes.Postgres.Typed

/-- A database on PostgreSQL, as the store of an application. -/
structure Database where
  pool : Pool
  /-- Each a file's name and its text, run once each, in the order of their names
  (`Typed.migrateOnce`). -/
  migrations : List (String × String) := []
  /-- Where every program started on it draws its ids, if any asks for them. A migration creates
  its sequence. -/
  source : Option Source := none
  /-- Where the calls of every program started on it are counted, if anywhere. -/
  counts : Option Counts := none
  /-- Attempts of one call, the first included. -/
  attempts_max : Nat := 5
  /-- How long a call waits for a connection of the pool. -/
  checkout_ms : Nat := 10000
  /-- The longest wait before the second attempt, doubled for each later one up to
  `backoffMax_ms` (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  /-- How each instance reads the commits' changes (`Live.Reader`). -/
  live : Live.Reader.Config := {}
  /-- Accept extra nullable or defaulted columns during startup schema verification for rolling
  deploys. Defaults to `false` (strict). -/
  allowExtraColumns : Bool := false

namespace Database

/-- Where a core's loop connects to, when a loop can reach PostgreSQL as `cfg` asks: an address
of 4 bytes or 16, or a name; else why not: PostgreSQL at one host, whatever kind of server it
is. -/
def address (cfg : Client.Config) : Except String Typed.Target :=
  if !cfg.moreHosts.isEmpty then .error "PostgreSQL has more than one host"
  else if cfg.targetSessionAttrs != .any then .error "a kind of PostgreSQL server is asked for"
  else
    match Address.of cfg.host with
    | .ip (.v4 n) => .ok (.address ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩)
    | .ip (.v6 n) => .ok (.address ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩)
    | .name name => .ok (.name name)

/-- The driver of `p`'s calls on the database. -/
def driver (db : Database) {Q A : Type} (p : Program Q A)
    (fits : p.handler.ids ≤ Source.block db.source)
    (announcedWrites : Option (IO.Ref Nat) := none) : Typed.Driver Q A :=
  { pool := db.pool, handler := p.handler, source := db.source, fits, queries := p.queries
    kind := p.kind, liveTables := p.liveTables, live := p.live, ordered := p.ordered, counts := db.counts, attempts_max := db.attempts_max
    checkout_ms := db.checkout_ms, backoff_ms := db.backoff_ms, backoffMax_ms := db.backoffMax_ms
    announced_max := db.live.announced_max, announcedWrites }

def tooManyIds (db : Database) {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store's source gives: \
    {Source.block db.source}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  if h : p.handler.ids ≤ Source.block db.source then
    let problems ← prepare db.pool.cfg p.schema db.migrations (db.source.map (·.sequence)).toList
      db.allowExtraColumns
    unless problems.isEmpty do return .error problems
    let announcedWrites ←
      if p.liveTables.isEmpty then pure none
      else
        let created ← db.pool.withSession db.checkout_ms fun s => do
          let began ← s.exec (.begin .readCommitted)
          unless (Sql.rowsOf began).isSome do return false
          let locked ← s.exec (.statement { sql := s!"SELECT pg_advisory_xact_lock({migrationsLock})" })
          unless (Sql.rowsOf locked).isSome do
            discard <| s.exec .rollback
            return false
          let made ← s.exec (.statement Live.create)
          let ended ← s.exec .commit
          return (Sql.rowsOf made).isSome && ended == .committed
        unless created matches .ok true do return .error [s!"cannot create {Live.table}"]
        pure (some (← IO.mkRef 0))
    let drv := db.driver p h announcedWrites
    return .ok { call := drv.call, watch := some drv.watch }
  else return .error [db.tooManyIds p]

/-- A statement's rows, on a session of the pool; none if it did not run. -/
def exec (db : Database) (st : Statement) : Async (Option (List (List (Option String)))) := do
  match ← db.pool.withSession db.checkout_ms (fun s => s.exec (.statement st)) with
  | .ok reply => return (Sql.rowsOf reply).map (·.rows)
  | .error _ => return none

/-- Read `Live.table` every `poll_ms` and tell what `Live.Reader.step` heard, on a thread of its
own; what stops it returns once its last read has been told. -/
def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) := do
  let stopped ← IO.mkRef false
  let run : IO Unit := do
    let mut r : Live.Reader := {}
    while !(← stopped.get) do
      -- Read before and after the statement so freshness and pruning bound the snapshot time.
      let began_ms ← IO.monoMsNow
      let rows ← match ← (do IO.wait (← (db.exec (r.read db.live)).asTask)).toBaseIO with
        | .ok (.ok rows) => pure (rows.bind Live.Reader.rows?)
        | .ok (.error _) | .error _ => pure none
      let finished_ms ← IO.monoMsNow
      let (r', heard, prune) := r.step db.live began_ms rows finished_ms
      r := r'
      for h in heard do hear h
      if let some st := prune then
        discard <| (do IO.wait (← (db.exec st).asTask)).toBaseIO
      IO.sleep db.live.poll_ms.toUInt32
  let task ← IO.asTask run (prio := .dedicated)
  return do
    stopped.set true
    discard <| IO.wait task

def loops (db : Database) {Q A : Type} (p : Program Q A) : Except String (Http.Loops p) :=
  if h : p.handler.ids ≤ Source.block db.source then
    (address db.pool.cfg).map fun addr =>
      { cores_max := some (max 1 db.pool.policy.max), backend := (db.driver p h).backend addr }
  else .error (db.tooManyIds p)

/-- Close the database's connection pool cleanly. -/
def close (db : Database) : Async Unit :=
  db.pool.close

end Database

instance : Http.WebStore Database where
  lifetime _ := .durable
  start db p := db.start p
  loops db p := db.loops p
  announcements db := some { listen := db.listen }
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Postgres
