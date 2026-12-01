/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Services.Postgres.Conn
public import Lanes.Db.Store
public import Lanes.Web.Http.LiveWire

/-! # Live routes on PostgreSQL: a read's snapshot as its version, a commit's changes as a row of `table` written in its transaction, and an instance's reader of the rows each snapshot newly sees -/

@[expose] public section

namespace Lanes.Postgres.Live

open Lanes.Db

/-- The rows of the commits' changes, one a transaction, keyed by its transaction id. -/
def table : String := "lanes_announced"

def create : Statement :=
  { sql := s!"CREATE TABLE IF NOT EXISTS {table} (xid xid8 NOT NULL PRIMARY KEY, changes text NOT NULL)" }

/-- Sent with `BEGIN`: the transaction's snapshot. -/
def snapshot : Statement := { sql := "SELECT pg_current_snapshot()::text" }

/-- The most bytes of a row's changes. -/
def changes_max : Nat := 7900

/-- Changes that do not read, which a reader takes as a loss. -/
def unread : String := "-|?"

/-- The changes as a row carries them: each change, or, past `changes_max`, each table they name
with no cell known, which every span of the table meets; or, past it still, `unread`. -/
def changes (cs : List Change) : String :=
  let full := ";".intercalate (cs.map Http.Live.change)
  let tables := ";".intercalate ((cs.map (·.table)).eraseDups)
  if full.utf8ByteSize ≤ changes_max then full
  else if tables.utf8ByteSize ≤ changes_max then tables
  else unread

theorem changes_size (cs : List Change) : (changes cs).utf8ByteSize ≤ changes_max := by
  simp only [changes]
  split
  · assumption
  · split
    · assumption
    · decide

def changes? (row : String) : Option (List Change) :=
  ((row.splitOn ";").filter (!·.isEmpty)).mapM Http.Live.change?

/-- Sent before `COMMIT` by a transaction whose changes touch a live table: one row of its
transaction id and those changes. -/
def announcement (liveTables : List String) (cs : List Change) : Option Statement :=
  match cs.filter (liveTables.contains ·.table) with
  | [] => none
  | live =>
    some { sql := s!"INSERT INTO {table} (xid, changes) VALUES (pg_current_xact_id(), $1)"
           params := [some (changes live)] }

structure Reader.Config where
  /-- How often an instance reads `table`. -/
  poll_ms : Nat := 50
  /-- A row is kept at least this long. A reader whose last read is older than half of it may
  have missed rows another instance let go of, and hears `lost`. -/
  keep_ms : Nat := 10000
  /-- Rows a read takes; one that finds more hears `lost`. -/
  rows_max : Nat := 8192
  /-- Changes one read tells; past them it tells their tables. -/
  told_max : Nat := 4096

/-- What an instance's reader of `table` holds between reads. -/
structure Reader where
  /-- The snapshot of the last read, and when it was read; none before the first. -/
  last : Option (Version × Nat) := none
  /-- The `xmin` of a snapshot and when it was read: rows below it go once `keep_ms` has passed. -/
  mark : Option (Nat × Nat) := none

namespace Reader

/-- The snapshot now, and the changes of each row the last snapshot did not see and this one
does: a commit below the last `xmin` was seen by it. -/
def read (cfg : Config) (r : Reader) : Statement :=
  match r.last with
  | none => { sql := "SELECT pg_current_snapshot()::text, NULL::text" }
  | some (v, _) =>
    { sql := s!"WITH s AS (SELECT pg_current_snapshot() AS v) SELECT s.v::text, a.changes FROM s \
        LEFT JOIN (SELECT changes FROM {table} WHERE xid >= $1::xid8 \
        AND NOT pg_visible_in_snapshot(xid, $2::pg_snapshot) LIMIT {cfg.rows_max + 1}) a ON true"
      params := [some (toString v.xmin), some (Http.Live.version v)] }

/-- A read's rows as its snapshot and the changes of each row. -/
def rows? (rows : List (List (Option String))) : Option (Version × List String) :=
  match rows with
  | (some v :: _) :: _ =>
    (Http.Live.version? v).map fun v => (v, rows.filterMap fun | [_, some cs] => some cs | _ => none)
  | _ => none

def prune (xmin : Nat) : Statement :=
  { sql := s!"DELETE FROM {table} WHERE xid < $1::xid8", params := [some (toString xmin)] }

/-- The changes of one read, or past `told_max` their tables. -/
def told (cfg : Config) (cs : List Change) : List Change :=
  if cs.length ≤ cfg.told_max then cs
  else (cs.map (·.table)).eraseDups.map fun t => { table := t, cells := [] }

/-- What a read heard: at its first, after one older than half of `keep_ms`, past `rows_max`
rows or with a row that does not read, `lost` at its snapshot; else the rows' changes, which
every version at least its snapshot sees. -/
def heard (cfg : Config) (r : Reader) (now_ms : Nat) (v : Version) (rows : List String) : List Heard :=
  let fresh := r.last.any fun (_, at_ms) => now_ms ≤ at_ms + cfg.keep_ms / 2
  if !fresh || cfg.rows_max < rows.length then [.lost v]
  else match rows.mapM changes? with
    | none => [.lost v]
    | some css =>
      match css.flatten with
      | [] => []
      | cs => [.commit v (told cfg cs)]

/-- After a read: what it heard, and the rows to let go of, below a snapshot `keep_ms` old. A read
that failed changes nothing. -/
def step (cfg : Config) (r : Reader) (now_ms : Nat) : Option (Version × List String) →
    Reader × List Heard × Option Statement
  | none => (r, [], none)
  | some (v, rows) =>
    let (mark, prune) := match r.mark with
      | some (xmin, at_ms) =>
        if at_ms + cfg.keep_ms ≤ now_ms then (some (v.xmin, now_ms), some (Reader.prune xmin))
        else (r.mark, none)
      | none => (some (v.xmin, now_ms), none)
    ({ last := some (v, now_ms), mark }, heard cfg r now_ms v rows, prune)

end Reader

end Lanes.Postgres.Live
