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
- `loops` is when the program's calls can run on a core's loop (`Driver.backend`): PostgreSQL in
  the clear at one host given as an address, whatever kind of server it is (`address`), each
  core with an equal share of the pool, and so at most as many cores as the pool has
  connections. The server has a half of its own (`Http.loopsServe`).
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

/-- Where a core's loop connects to, of 4 bytes or 16, when a loop can reach PostgreSQL as
`cfg` asks; else why not: PostgreSQL in the clear at one host given as an address, whatever kind
of server it is. -/
def address (cfg : Client.Config) : Except String ByteArray :=
  if cfg.sslmode != .disable then .error "PostgreSQL is reached with TLS"
  else if !cfg.moreHosts.isEmpty then .error "PostgreSQL has more than one host"
  else if cfg.targetSessionAttrs != .any then .error "a kind of PostgreSQL server is asked for"
  else
    match Address.of cfg.host with
    | .ip (.v4 n) => .ok ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩
    | .ip (.v6 n) => .ok ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩
    | .name _ => .error "PostgreSQL's host is a name"

/-- The driver of `p`'s calls on the database. -/
def driver (db : Database) {Q A : Type} (p : Program Q A)
    (fits : p.handler.ids ≤ Source.block db.source) : Typed.Driver Q A :=
  { pool := db.pool, handler := p.handler, source := db.source, fits, queries := p.queries
    kind := p.kind, counts := db.counts, attempts_max := db.attempts_max
    checkout_ms := db.checkout_ms, backoff_ms := db.backoff_ms, backoffMax_ms := db.backoffMax_ms }

def tooManyIds (db : Database) {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store's source gives: \
    {Source.block db.source}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  if h : p.handler.ids ≤ Source.block db.source then
    let problems ← prepare db.pool.cfg p.schema db.migrations (db.source.map (·.sequence)).toList
    unless problems.isEmpty do return .error problems
    return .ok { call := (db.driver p h).call }
  else return .error [db.tooManyIds p]

def loops (db : Database) {Q A : Type} {p : Program Q A} (_ : Calls p) :
    Except String (Http.Loops p) :=
  if h : p.handler.ids ≤ Source.block db.source then
    (address db.pool.cfg).map fun addr =>
      { cores_max := some (max 1 db.pool.policy.max), backend := (db.driver p h).backend addr }
  else .error (db.tooManyIds p)

end Database

instance : Http.WebStore Database where
  lifetime _ := .durable
  start db p := db.start p
  loops db _ calls := db.loops calls
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Postgres
