/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Services.Postgres.Conn
public import Lanes.Lib.Encoding.Base64

/-! # Live routes on PostgreSQL: a read's snapshot as its version, and a commit's announcement, its transaction id and its changes in one `NOTIFY` -/

@[expose] public section

namespace Lanes.Postgres.Live

open Lanes.Db

def channel : String := "lanes_live"

/-- Sent with `BEGIN`: the transaction's snapshot. -/
def snapshot : Statement := { sql := "SELECT pg_current_snapshot()::text" }

/-- A snapshot as PostgreSQL writes it, `xmin:xmax:xip,…`. -/
def version? (s : String) : Option Version :=
  match s.splitOn ":" with
  | [lo, hi, ip] => do
    let xmin ← lo.toNat?
    let xmax ← hi.toNat?
    let xip ← if ip.isEmpty then some [] else (ip.splitOn ",").mapM String.toNat?
    if xmin ≤ xmax && xip.all fun k => xmin ≤ k && k < xmax then some { xmin, xmax, xip } else none
  | _ => none

/-- The most bytes of a notification's payload; PostgreSQL refuses one of 8000. -/
def payload_max : Nat := 7900

def b64 (b : ByteArray) : String := Base64.encode .rawUrl b

def cell : Option Value → String
  | none => "-"
  | some .null => "n"
  | some (.int i) => s!"i{i.toInt}"
  | some (.bytes b) => "b" ++ b64 b
  | some (.text t) => "t" ++ b64 t.toUTF8
  | some (.bool true) => "T"
  | some (.bool false) => "F"

def cell? (s : String) : Option (Option Value) :=
  match s.toList with
  | ['-'] => some none
  | ['n'] => some (some .null)
  | ['T'] => some (some (.bool true))
  | ['F'] => some (some (.bool false))
  | 'i' :: rest => (String.ofList rest).toInt?.map fun i => some (.int (Int64.ofInt i))
  | 'b' :: rest => (Base64.decode .rawUrl (String.ofList rest)).map fun b => some (.bytes b)
  | 't' :: rest => do some (some (.text (← String.fromUTF8? (← Base64.decode .rawUrl (String.ofList rest)))))
  | _ => none

def change (c : Change) : String := "|".intercalate (c.table :: c.cells.map cell)

def change? (s : String) : Option Change :=
  match s.splitOn "|" with
  | table :: cells => do some { table, cells := ← cells.mapM cell? }
  | [] => none

/-- Changes that do not read, which a listener takes as a loss. -/
def unread : String := "-|?"

/-- The changes as the payload carries them after the transaction id: each change, or, past
`payload_max`, each table they name with no cell known, which every span of the table meets; or,
past it still, `unread`. -/
def changes (cs : List Change) : String :=
  let full := ";".intercalate (cs.map change)
  let tables := ";".intercalate ((cs.map (·.table)).eraseDups)
  if full.utf8ByteSize ≤ payload_max then full
  else if tables.utf8ByteSize ≤ payload_max then tables
  else unread

theorem changes_size (cs : List Change) : (changes cs).utf8ByteSize ≤ payload_max := by
  simp only [changes]
  split
  · assumption
  · split
    · assumption
    · decide

/-- A notification's payload: the transaction id that `pg_current_xact_id` gave, and the changes. -/
def heard? (payload : String) : Option (Nat × List Change) :=
  match payload.splitOn ";" with
  | xid :: rest => do some (← xid.toNat?, ← (rest.filter (!·.isEmpty)).mapM change?)
  | [] => none

/-- Sent before `COMMIT` by a transaction whose changes touch a live table: one notification of
its transaction id and those changes. Table names and the encoding hold no `'`. -/
def announcement (liveTables : List String) (cs : List Change) : Option Statement :=
  match cs.filter (liveTables.contains ·.table) with
  | [] => none
  | live =>
    some { sql := s!"SELECT pg_notify('{channel}', pg_current_xact_id()::text || ';' || $1)"
           params := [some (changes live)] }

end Lanes.Postgres.Live
