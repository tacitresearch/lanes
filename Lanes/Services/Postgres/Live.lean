/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Services.Postgres.Conn
public import Lanes.Db.Store
public import Lanes.Db.LiveCodec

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

/-- Wire format version prefix of `lanes_announced.changes` rows, so future formats fail closed
(`lost`) instead of misparsing. -/
def changesVersion : String := "v1:"

/-- The changes as a row carries them: each change, or, past `changes_max`, each table they name
with no cell known, which every span of the table meets; or, past it still, `unread`. -/
def changes (cs : List Change) : String :=
  let full := changesVersion ++ ";".intercalate (cs.map Db.Live.change)
  let tables := changesVersion ++ ";".intercalate ((cs.map (·.table)).eraseDups)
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
  match row.toList with
  | 'v' :: '1' :: ':' :: rest =>
    ((Db.Live.splitChar (String.ofList rest) ';').filter (!·.isEmpty)).mapM Db.Live.change?
  | _ => none

/-- Sent before `COMMIT` by a transaction whose changes touch a live table: one row of its
transaction id and those changes. -/
def announcement (liveTables : List String) (cs : List Change) : Option Statement :=
  match cs.filter (liveTables.contains ·.table) with
  | [] => none
  | live =>
    some { sql := s!"INSERT INTO {table} (xid, changes) VALUES (pg_current_xact_id(), $1)"
           params := [some (changes live)] }

/-- Maximum rows retained in `table` when no listener runs; 4× the default `Reader.Config.rows_max`
so active readers within `rows_max` are unaffected while headless writers stay bounded. -/
def announced_max : Nat := 16384

/-- How many committed writes to live tables an instance makes between excess-row prunes that keep
`keep` rows: a quarter of `keep`, so a prune's walk past the `keep` newest rows costs a write a
constant share however large `keep` is, and the table holds at most `keep` and a quarter more rows
an instance. -/
def pruneEvery (keep : Nat) : Nat := max 1 (keep / 4)

/-- An instance's writer-side excess-row prune, one for all its cores: idle, or one prune in
flight; either way with the committed writes to live tables since the last prune began, at most
the interval. -/
inductive Pruner where
  | idle (writes : Nat)
  | pruning (writes : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Pruner

/-- The writes since the last prune began. -/
def writes : Pruner → Nat
  | .idle w | .pruning w => w

/-- A committed write to a live table: whether to begin a prune now, which is only when none is in
flight and `every` writes were made since the last began. -/
def wrote (every : Nat) : Pruner → Bool × Pruner
  | .idle w => if w + 1 < every then (false, .idle (w + 1)) else (true, .pruning 0)
  | .pruning w => (false, .pruning (min (w + 1) every))

/-- The prune in flight answered, failed, or was never sent. -/
def finished : Pruner → Pruner
  | .idle w | .pruning w => .idle w

end Pruner

/-- Snapshot-safe excess-row prune: deletes oldest rows past `keep` only when strictly below
`pg_snapshot_xmin(pg_current_snapshot())` (so no active snapshot or long-running transaction can
lose unseen rows) and atomically inserts an `unread` tombstone at `pg_current_xact_id()` whenever
any row is deleted so lagging readers observe `lost` instead of silently missing invalidations.
It skips the rows another prune holds (`FOR UPDATE SKIP LOCKED`), so prunes of several cores or
instances never wait on each other or deadlock; a row skipped stays, which loses nothing.
Must run outside any `SERIALIZABLE` transaction (in autocommit `READ COMMITTED`). -/
def pruneExcess (keep : Nat := announced_max) : Statement :=
  { sql :=
      s!"WITH over AS (SELECT 1 FROM {table} ORDER BY xid DESC OFFSET $1::bigint LIMIT 1), \
         doomed AS (DELETE FROM {table} WHERE xid IN (SELECT xid FROM {table} \
         WHERE EXISTS (SELECT 1 FROM over) \
         AND xid <= (SELECT xid FROM {table} ORDER BY xid DESC OFFSET GREATEST($1::bigint - 1, 0) LIMIT 1) \
         AND xid < pg_snapshot_xmin(pg_current_snapshot()) \
         FOR UPDATE SKIP LOCKED) \
         RETURNING xid) \
         INSERT INTO {table} (xid, changes) \
         SELECT pg_current_xact_id(), '{unread}' WHERE EXISTS (SELECT 1 FROM doomed)"
    params := [some (toString keep)]
    prepare := true }

/-- One row in `lanes_announced`, used to specify and prove snapshot-safe excess pruning. -/
structure AnnouncedRow where
  xid : Nat
  changes : String
  deriving DecidableEq, Repr

/-- Pure model of `pruneExcess`: when `rows.length > keep`, deletes only rows at or below the
`keep`-th newest `xid` that are strictly older than `snapXmin` and that no other transaction
holds (`held`, which `FOR UPDATE SKIP LOCKED` skips), and inserts an `unread` tombstone at
`curXid` whenever at least one row is deleted. -/
def pruneExcessModel (keep snapXmin curXid : Nat) (rows : List AnnouncedRow)
    (held : AnnouncedRow → Bool := fun _ => false) :
    List AnnouncedRow :=
  if rows.length ≤ keep then rows
  else
    let sorted := rows.mergeSort (fun a b => decide (a.xid ≥ b.xid))
    let cutoff? := sorted[keep - 1]?.map (·.xid)
    let isDoomed (r : AnnouncedRow) : Bool :=
      match cutoff? with
      | some cut => decide (r.xid ≤ cut) && decide (r.xid < snapXmin) && !held r
      | none => false
    let kept := rows.filter (!isDoomed ·)
    if rows.any isDoomed then kept ++ [{ xid := curXid, changes := unread }]
    else rows

structure Reader.Config where
  /-- How often an instance reads `table`. -/
  poll_ms : Nat := 50
  /-- A row is kept at least this long. A reader whose last read began longer ago than half of it
  may have missed rows another instance let go of, and hears `lost`. -/
  keep_ms : Nat := 10000
  /-- Rows a read takes; one that finds more hears `lost`. At `changes_max` bytes a row, a read
  stays far below a connection's `replyBytes_max` (64 MiB). -/
  rows_max : Nat := 4096
  /-- Bytes of changes one read tells; past them it tells their tables. -/
  told_max : Nat := 65536
  /-- Maximum rows kept in `table` by periodic writer pruning when no listener runs. -/
  announced_max : Nat := announced_max

/-- What an instance's reader of `table` holds between reads. -/
structure Reader where
  /-- The snapshot of the last read, and when it began; none before the first. -/
  last : Option (Version × Nat) := none
  /-- A snapshot and when its read began: the rows it saw go once `keep_ms` has passed. -/
  mark : Option (Version × Nat) := none

namespace Reader

/-- The snapshot now, in the first row, then the changes of each row the last snapshot did not
see and this one does: a commit below the last `xmin` was seen by it. -/
def read (cfg : Config) (r : Reader) : Statement :=
  match r.last with
  | none => { sql := "SELECT pg_current_snapshot()::text, NULL::text" }
  | some (v, _) =>
    { sql := s!"SELECT * FROM (SELECT pg_current_snapshot()::text AS v, NULL::text AS changes UNION ALL \
        (SELECT NULL, changes FROM {table} WHERE xid >= $1::xid8 \
        AND NOT pg_visible_in_snapshot(xid, $2::pg_snapshot) LIMIT {cfg.rows_max + 1})) u \
        ORDER BY v NULLS LAST"
      params := [some (toString v.xmin), some (Db.Live.version v)] }

/-- A read's rows as its snapshot and the changes of each row; a row of another form reads as
`unread`, which tells `lost`. -/
def rows? (rows : List (List (Option String))) : Option (Version × List String) :=
  match rows with
  | [some v, none] :: rest =>
    (Db.Live.version? v).map fun v => (v, rest.map fun
      | [none, some cs] => cs
      | [] | [_] | [some _, _] | [none, none] | _ :: _ :: _ :: _ => unread)
  | [] | [] :: _ | [_] :: _ | [none, _] :: _ | [some _, some _] :: _ | (_ :: _ :: _ :: _) :: _ => none

/-- Let go of the rows `v` saw: every version read after it sees them too. Rows another prune
holds are skipped (`FOR UPDATE SKIP LOCKED`), so instances' prunes never wait on each other. -/
def prune (v : Version) : Statement :=
  { sql := s!"DELETE FROM {table} WHERE xid IN (SELECT xid FROM {table} WHERE xid < $1::xid8 \
        AND pg_visible_in_snapshot(xid, $2::pg_snapshot) FOR UPDATE SKIP LOCKED)"
    params := [some (toString v.xmax), some (Db.Live.version v)] }

/-- The changes of one read, or past `told_max` bytes their tables. -/
def told (cfg : Config) (cs : List Change) : List Change :=
  if (cs.map fun c => (Db.Live.change c).utf8ByteSize).sum ≤ cfg.told_max then cs
  else (cs.map (·.table)).eraseDups.map fun t => { table := t, cells := [] }

/-- What a read that began at `now_ms` heard: at its first, after one that began more than half
of `keep_ms` before, past `rows_max` rows or with a row that does not read, `lost` at its
snapshot; else the rows' changes, which every version at least its snapshot sees. -/
def heard (cfg : Config) (r : Reader) (now_ms : Nat) (v : Version) (rows : List String) : List Heard :=
  let fresh := r.last.any fun (_, at_ms) => now_ms ≤ at_ms + cfg.keep_ms / 2
  if !fresh || cfg.rows_max < rows.length then [.lost v]
  else match rows.mapM changes? with
    | none => [.lost v]
    | some css =>
      match css.flatten with
      | [] => []
      | cs => [.commit v (told cfg cs)]

/-- After a read that ran during `[began_ms, finished_ms]`: what it heard, and the rows to let go
of, those a snapshot read `keep_ms` before saw. Freshness checks `finished_ms` against the last
read's `began_ms` (conservative against query stalls); pruning waits `keep_ms` after the mark's
`finished_ms` before `began_ms` (conservative against premature pruning). -/
def step (cfg : Config) (r : Reader) (began_ms : Nat) (rows : Option (Version × List String))
    (finished_ms : Nat := began_ms) :
    Reader × List Heard × Option Statement :=
  match rows with
  | none => (r, [], none)
  | some (v, rows) =>
    let (mark, prune) := match r.mark with
      | some (m, at_ms) =>
        if at_ms + cfg.keep_ms ≤ began_ms then (some (v, finished_ms), some (Reader.prune m))
        else (r.mark, none)
      | none => (some (v, finished_ms), none)
    ({ last := some (v, began_ms), mark }, heard cfg r finished_ms v rows, prune)

end Reader

end Lanes.Postgres.Live
