/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core
public import Lanes.Services.Postgres.IO.Listen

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
decides nothing (rule 3.9).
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
  /-- Attempts of one call, the first included (rule 2.6). -/
  attempts_max : Nat := 5
  /-- How long a call waits for a connection of the pool. -/
  checkout_ms : Nat := 10000
  /-- The longest wait before the second attempt, doubled for each later one up to
  `backoffMax_ms` (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200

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
    (fits : p.handler.ids ≤ Source.block db.source) : Typed.Driver Q A :=
  { pool := db.pool, handler := p.handler, source := db.source, fits, queries := p.queries
    kind := p.kind, liveTables := p.liveTables, live := p.live, ordered := p.ordered, counts := db.counts, attempts_max := db.attempts_max
    checkout_ms := db.checkout_ms, backoff_ms := db.backoff_ms, backoffMax_ms := db.backoffMax_ms }

def tooManyIds (db : Database) {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store's source gives: \
    {Source.block db.source}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  if h : p.handler.ids ≤ Source.block db.source then
    let problems ← prepare db.pool.cfg p.schema db.migrations (db.source.map (·.sequence)).toList
    unless problems.isEmpty do return .error problems
    return .ok { call := (db.driver p h).call, watch := some (db.driver p h).watch }
  else return .error [db.tooManyIds p]

/-- The snapshot now, on a session of the pool; none if it could not be read. -/
def snapshot (db : Database) : Async (Option Version) := do
  match ← db.pool.withSession db.checkout_ms (fun s => s.exec (.statement Live.snapshot)) with
  | .ok reply =>
    match Sql.rowsOf reply with
    | some { rows := [[some text]], .. } => return Http.Live.version? text
    | some _ | none => return none
  | .error _ => return none

/-- The version after notifications may have been lost: the snapshot now, read again until it
reads, waiting longer each time up to `wait_max_ms`; or none once `stopped` holds. No version
stands in for one not read, since every version is at least the one that sees no commit. -/
def floor (db : Database) (stopped : IO.Ref Bool) (wait_max_ms : Nat := 1000) : BaseIO (Option Version) := do
  let mut wait_ms := 50
  repeat
    if ← stopped.get then return none
    match ← (do IO.wait (← db.snapshot.asTask)).toBaseIO with
    | .ok (.ok (some v)) => return some v
    | .ok (.ok none) | .ok (.error _) | .error _ =>
      IO.sleep wait_ms.toUInt32
      wait_ms := min wait_max_ms (2 * wait_ms)
  return none

/-- Listen on `Live.channel`: each commit announced, and `lost` with a snapshot read after each
`LISTEN` took effect. A payload that does not read is taken as a loss. The snapshot is read off
the listener's session, so that a pool slow to give one holds back no notification and no probe. -/
def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) := do
  let some channel := Listen.Channel.of? Live.channel | throw (IO.userError "the live channel's name")
  let stopped ← IO.mkRef false
  let lost : BaseIO Unit := discard <| IO.asTask do
    if let some v ← db.floor stopped then hear (.lost v)
  let heard (payload : String) : BaseIO Unit :=
    match Live.heard? payload with
    | some (k, cs) => hear (.commit k cs)
    | none => lost
  let l ← Listen.start { client := db.pool.cfg, channel, heard, listening := lost }
  return do
    stopped.set true
    match ← (do IO.wait (← l.stop.asTask)).toBaseIO with
    | .ok (.ok ()) | .ok (.error _) | .error _ => pure ()

def loops (db : Database) {Q A : Type} (p : Program Q A) : Except String (Http.Loops p) :=
  if h : p.handler.ids ≤ Source.block db.source then
    (address db.pool.cfg).map fun addr =>
      { cores_max := some (max 1 db.pool.policy.max), backend := (db.driver p h).backend addr }
  else .error (db.tooManyIds p)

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
