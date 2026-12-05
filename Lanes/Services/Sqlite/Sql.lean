/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Basic
public import Lanes.Db.Retry

/-!
# The typed store in SQLite's SQL

The query subset of `Lanes/Db/Query.lean` as SQLite statements with parameters, and what their
answers mean, pure, so that the driver decides nothing.

- **Tables.** `create` gives a table's `CREATE TABLE … STRICT, WITHOUT ROWID` and its
  `CREATE INDEX` statements. A `STRICT` table refuses a value of another type. Integers are
  `INTEGER`, bytes `BLOB`, text `TEXT COLLATE BINARY`, which compares the UTF-8 bytes as
  `Value.compare` does, and booleans `INT` holding 0 or 1, so that the catalog tells them from
  integers. `NOT NULL` unless the column is nullable, then the primary key, then each index.
- **Values.** A parameter is SQLite's value of the same kind, a boolean 0 or 1, and reads back
  from its column (`decode_param`).
- **Writes never fail**, as on PostgreSQL: an insert first reads that its key is free, and an
  insert, an update and an upsert that no row of another key has its values in a unique index.
  Each answers a row when it wrote. One writer runs at a time (`BEGIN IMMEDIATE`), so what a
  statement reads is what it writes against.
- **Replies.** `classify` says what an answer means: rows; a conflict (`SQLITE_BUSY`: another
  connection holds the lock past the wait), which is tried again; dropped,
  which is tried again, when the file could not be read or written now (`SQLITE_IOERR`,
  `SQLITE_FULL`, `SQLITE_NOMEM`, `SQLITE_CANTOPEN`, `SQLITE_PROTOCOL`); or another error, with
  its extended code in decimal, which ends the call.
- **`COMMIT`.** `committed` says how an attempt ended by the answer to its `COMMIT`: committed;
  a conflict for `SQLITE_BUSY`, after which SQLite keeps the transaction open
  and the driver rolls it back (`committed_retried`); else unknown, since a write that failed
  while committing may be on the disk.
- **How an attempt begins.** `start` says what is sent first: nothing for a transaction with no
  operation, which ends as it runs on any database (`start_committed`, `start_aborted`), else
  `BEGIN` and then the first operation's statement (`start_first`).
-/

@[expose] public section

namespace Lanes.Sqlite.Sql

open Lanes.Db

def quote (name : String) : String := "\"" ++ name.replace "\"" "\"\"" ++ "\""

def tySql : Ty → String
  | .int => "INTEGER"
  | .bytes => "BLOB"
  | .text => "TEXT COLLATE BINARY"
  | .bool => "INT"

/-- What `pragma table_info` names a column's type. -/
def catalogType : Ty → String
  | .int => "INTEGER"
  | .bytes => "BLOB"
  | .text => "TEXT"
  | .bool => "INT"

/-! ## Values -/

def param : Db.Value → Sqlite.Value
  | .null => .null
  | .int i => .int i
  | .bytes b => .blob b
  | .text s => .text s
  | .bool b => .int (if b then 1 else 0)

/-- A value of a column, from SQLite's; `none` if it is not one. -/
def decode (c : Db.Column) : Sqlite.Value → Option Db.Value
  | .null => if c.nullable then some .null else none
  | .int i =>
    match c.ty with
    | .int => some (.int i)
    | .bool => if i == 0 then some (.bool false) else if i == 1 then some (.bool true) else none
    | _ => none
  | .blob b => if c.ty == .bytes then some (.bytes b) else none
  | .text s => if c.ty == .text && !s.toList.contains '\x00' then some (.text s) else none

def decodeRow (t : Table) (r : Array Sqlite.Value) : Option Row :=
  if r.size = t.columns.length then (t.columns.zip r.toList).mapM fun (c, v) => decode c v else none

def decodeCols (t : Table) (cols : List Nat) (r : Array Sqlite.Value) : Option Row :=
  if r.size = cols.length then (cols.zip r.toList).mapM fun (n, v) => t.columns[n]?.bind (decode · v)
  else none

/-! ## Statements -/

/-- A statement being written: its parameters so far. -/
abbrev Build := StateM (Array Sqlite.Value)

def arg (v : Db.Value) : Build String := do
  modify (·.push (param v))
  return s!"?{(← get).size}"

def colName (t : Table) (n : Nat) : String := quote ((t.columns[n]?.map (·.name)).getD "")

def columnList (t : Table) : String := ", ".intercalate (t.columns.map (quote ·.name))

def keyCols (t : Table) : List Nat := List.range t.key

/-- `"c" = ?n AND …` for the columns `cols` and the values `vals`, prefixed by `pre`. -/
def eqs (t : Table) (pre : String) (cols : List Nat) (vals : Row) : Build String := do
  let parts ← (cols.zip vals).mapM fun (n, v) => do return s!"{pre}{colName t n} = {← arg v}"
  return " AND ".intercalate parts

def condSql (t : Table) : Nat × Cond → Build String
  | (n, .mem vs) => do
    if vs.isEmpty then return "0 = 1"
    let ps ← vs.mapM arg
    return s!"{colName t n} IN ({", ".intercalate ps})"
  | (n, c) => do
    let (op, v) := match c with
      | .eq v => ("=", v) | .gt v => (">", v) | .ge v => (">=", v)
      | .lt v => ("<", v) | .le v => ("<=", v) | .mem _ => ("=", .null)
    return s!"{colName t n} {op} {← arg v}"

def whereClause (parts : List String) : String :=
  if parts.isEmpty then "" else " WHERE " ++ " AND ".intercalate parts

/-- `NOT EXISTS` a row of another key with the values of `row` in the unique index `i` of `t`. -/
def noClashIn (t : Table) (row : Row) (i : Index) : Build String := do
  let sameKey ← eqs t "o." (keyCols t) (t.keyOf row)
  return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({← eqs t "o." i.columns (i.project row)}))"

/-- `NOT EXISTS` a row of another key with the values of `row` in each unique index of `t`. -/
def noClash (t : Table) (row : Row) : Build (List String) :=
  (t.indexes.filter (·.unique)).mapM (noClashIn t row)

def selectSql (t : Table) (conds : List String) (suffix : String) : String :=
  s!"SELECT {columnList t} FROM {quote t.name}{whereClause conds}{suffix}"

def argNat (n : Nat) : Build String :=
  arg (.int (Int64.ofNat (min n (2 ^ 63 - 1))))

def scanOrderSql (s : Scan) : Build String := do
  let dir := match s.order with | .asc => "ASC" | .desc => "DESC"
  let order := (s.columns ++ keyCols s.table).map fun n => s!"{colName s.table n} {dir}"
  let lim ← argNat s.limit
  return s!" ORDER BY {", ".intercalate order} LIMIT {lim}"

def scanSql (s : Scan) : Build String := do
  let conds ← s.conds.mapM (condSql s.table)
  return selectSql s.table conds (← scanOrderSql s)

def values (row : Row) : Build (List String) := row.mapM arg

def opSql : Op → Build String
  | .get t k | .getForUpdate t k => do return selectSql t [← eqs t "" (keyCols t) k] ""
  | .scan s => scanSql s
  | .count s => do
    let conds ← s.conds.mapM (condSql s.table)
    return s!"SELECT COUNT(*) FROM {quote s.table.name}{whereClause conds}"
  | .scanCols s cols => do
    let conds ← s.conds.mapM (condSql s.table)
    let proj := ", ".intercalate (cols.map (colName s.table))
    return s!"SELECT {proj} FROM {quote s.table.name}{whereClause conds}{← scanOrderSql s}"
  | .insert t r => do
    let vals ← values r
    let free := s!"NOT EXISTS (SELECT 1 FROM {quote t.name} WHERE {← eqs t "" (keyCols t) (t.keyOf r)})"
    let guards ← noClash t r
    return s!"INSERT INTO {quote t.name} ({columnList t}) SELECT {", ".intercalate vals}{whereClause (free :: guards)} RETURNING 1"
  | .update t r => do
    let cols := (List.range t.columns.length).drop t.key
    let sets ← if cols.isEmpty then pure [s!"{colName t 0} = {colName t 0}"]
      else cols.mapM fun n => do return s!"{colName t n} = {← arg (r.getD n .null)}"
    let key ← eqs t "" (keyCols t) (t.keyOf r)
    let guards ← noClash t r
    return s!"UPDATE {quote t.name} SET {", ".intercalate sets}{whereClause (key :: guards)} RETURNING 1"
  | .upsert t r => do
    let vals ← values r
    let guards ← noClash t r
    let sets := t.columns.map fun c => s!"{quote c.name} = excluded.{quote c.name}"
    let keys := ", ".intercalate ((keyCols t).map (colName t))
    return s!"INSERT INTO {quote t.name} ({columnList t}) SELECT {", ".intercalate vals}{whereClause guards} ON CONFLICT ({keys}) DO UPDATE SET {", ".intercalate sets} RETURNING 1"
  | .delete t k => do return s!"DELETE FROM {quote t.name}{whereClause [← eqs t "" (keyCols t) k]} RETURNING 1"

/-- A statement's text, its parameters, and whether the session should cache its prepared handle. -/
structure Statement where
  sql : String
  params : Array Sqlite.Value := #[]
  prepare : Bool := true
  deriving Inhabited

/-- The statement a valid operation is sent as. -/
def statement (o : Op) : Statement :=
  let (sql, params) := (opSql o).run #[]
  { sql, params, prepare := !o.hasMem }

/-- A table's `CREATE TABLE`, then a `CREATE INDEX` for each of its indexes; with `ifAbsent`, each
made only if it is not there. -/
def create (t : Table) (ifAbsent : Bool := false) : List String :=
  let absent := if ifAbsent then "IF NOT EXISTS " else ""
  let cols := t.columns.map fun c =>
    let check := if c.ty == .bool then s!" CHECK ({quote c.name} IN (0, 1))" else ""
    s!"{quote c.name} {tySql c.ty}{if c.nullable then "" else " NOT NULL"}{check}"
  let key := s!"PRIMARY KEY ({", ".intercalate ((keyCols t).map (colName t))})"
  s!"CREATE TABLE {absent}{quote t.name} ({", ".intercalate (cols ++ [key])}) STRICT, WITHOUT ROWID" ::
    t.indexes.map fun i =>
      s!"CREATE {if i.unique then "UNIQUE " else ""}INDEX {absent}{quote (t.name ++ "_" ++ i.name)} ON {quote t.name} ({", ".intercalate (i.columns.map (colName t))})"

/-- Full SQLite DDL for a schema, suitable for writing a migration file. -/
def ddl (schema : Schema) (ifAbsent : Bool := false) : String :=
  let stmts := schema.flatMap (create · ifAbsent)
  if stmts.isEmpty then "" else "\n".intercalate (stmts.map (· ++ ";")) ++ "\n"

/-! ## Answers -/

/-- What an answer to an operation's statement means; `none` if it is not one that statement
gives. -/
def answer : (o : Op) → Array (Array Sqlite.Value) → Option o.Ret
  | .get t _, rows | .getForUpdate t _, rows =>
    match rows.toList with
    | [] => some none
    | [row] => (decodeRow t row).map some
    | _ :: _ :: _ => none
  | .scan s, rows => if rows.size ≤ s.limit then rows.toList.mapM (decodeRow s.table) else none
  | .count _, rows =>
    match rows.toList with
    | [row] =>
      match row.toList with
      | [.int i] => if 0 ≤ i.toInt then some i.toInt.toNat else none
      | [] | [.null] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | [] | _ :: _ :: _ => none
  | .scanCols s cols, rows =>
    if rows.size ≤ s.limit then rows.toList.mapM (decodeCols s.table cols) else none
  | .insert .., rows | .update .., rows | .upsert .., rows | .delete .., rows =>
    match rows.toList with
    | [] => some false
    | [_] => some true
    | _ :: _ :: _ => none

/-- Another connection holds the lock past the wait: tried again. -/
def busy (code : UInt32) : Bool := primary code == SQLITE_BUSY

/-- The file could not be read or written now. -/
def unavailable (code : UInt32) : Bool :=
  let p := primary code
  p == SQLITE_IOERR || p == SQLITE_FULL || p == SQLITE_NOMEM || p == SQLITE_CANTOPEN
    || p == SQLITE_PROTOCOL

/-- What an answer to a statement of an attempt means. -/
inductive Verdict where
  | rows (rows : Array (Array Sqlite.Value))
  | conflict
  | dropped
  | error (code : String)

def classify : Answer → Verdict
  | .rows r => .rows r
  | .error _ code =>
    if busy code then .conflict
    else if unavailable code then .dropped
    else .error (toString code.toNat)

/-- How an attempt goes on after the answer to an operation's statement: the operation's
answer, or how the attempt ends. -/
def reply {A : Type} (o : Op) (r : Answer) : Except (Attempt A) o.Ret :=
  match classify r with
  | .rows rows =>
    match answer o rows with
    | some ret => .ok ret
    | none => .error (.error "")
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

/-- How an attempt begins. -/
inductive Start (A : Type) where
  /-- The transaction has no operation: nothing is sent, and the attempt ends so. -/
  | done (attempt : Attempt A)
  /-- `BEGIN` is sent, then the statement of `o`, whose answer `k` takes. -/
  | first (o : Op) (k : o.Ret → Txn A)

def start {A : Type} : Txn A → Start A
  | .pure a => .done (.committed a)
  | .abort why => .done (.aborted why)
  | .op o k =>
    if o.valid then .first o k
    else .done (.aborted s!"an operation on {o.table.name} that the schema does not admit")

/-- How an attempt whose transaction answered `a` ended, by the answer to its `COMMIT`. -/
def committed {A : Type} (a : A) : Answer → Attempt A
  | .rows _ => .committed a
  | .error _ code => if busy code then .conflict else .unknown

/-- An attempt whose `COMMIT` was sent is tried again only when SQLite answered it busy. -/
theorem committed_retried {A : Type} {a : A} {r : Answer} {attempts_max n : Nat}
    (h : Retry.next attempts_max n (committed a r) = none) :
    ∃ message code, r = .error message code ∧ busy code = true := by
  cases r with
  | rows _ => simp [committed, Retry.next] at h
  | error message code =>
    refine ⟨message, code, rfl, ?_⟩
    simp only [committed] at h
    split at h
    · assumption
    · simp [Retry.next] at h

/-! ## An attempt that sends nothing -/

/-- An attempt that sends nothing ends committed or aborted. -/
theorem start_done {A : Type} {t : Txn A} {a : Attempt A} (h : start t = .done a) :
    (∃ x, a = .committed x) ∨ ∃ why, a = .aborted why := by
  cases t with
  | pure x => exact .inl ⟨x, by simpa [start] using h.symm⟩
  | abort why => exact .inr ⟨why, by simpa [start] using h.symm⟩
  | op o k =>
    simp only [start] at h
    split at h
    · cases h
    · exact .inr ⟨_, by simpa using h.symm⟩

/-- An attempt that sends nothing and commits is the transaction's run on any database, which
it leaves as it was. -/
theorem start_committed {A : Type} {t : Txn A} {a : A} (h : start t = .done (.committed a))
    (db : Db) : t.run db = .ok (a, db) := by
  cases t with
  | pure x => simp only [start, Start.done.injEq, Attempt.committed.injEq] at h; simp [Txn.run, h]
  | abort why => simp [start] at h
  | op o k => simp only [start] at h; split at h <;> simp at h

/-- An attempt that sends nothing and aborts is the transaction's run on any database. -/
theorem start_aborted {A : Type} {t : Txn A} {why : String} (h : start t = .done (.aborted why))
    (db : Db) : t.run db = .error why := by
  cases t with
  | pure x => simp [start] at h
  | abort w => simp only [start, Start.done.injEq, Attempt.aborted.injEq] at h; simp [Txn.run, h]
  | op o k =>
    simp only [start] at h
    split at h
    · cases h
    · rename_i hv
      simp only [Start.done.injEq, Attempt.aborted.injEq] at h
      simp [Txn.run, Op.apply, hv, h]

/-- An attempt sends a statement first only for the transaction's first operation, and only if
the schema admits it. -/
theorem start_first {A : Type} {t : Txn A} {o : Op} {k : o.Ret → Txn A}
    (h : start t = .first o k) : t = .op o k ∧ o.valid = true := by
  cases t with
  | pure x => simp [start] at h
  | abort why => simp [start] at h
  | op o' k' =>
    simp only [start] at h
    split at h
    · rename_i hv
      cases h
      exact ⟨rfl, hv⟩
    · cases h

/-! ## A value reads back from its parameter -/

theorem decode_param (c : Db.Column) (v : Db.Value) (h : c.admits v = true) :
    decode c (param v) = some v := by
  cases v with
  | null => simpa [param, decode, Db.Column.admits] using h
  | int i => cases hc : c.ty <;> simp_all [param, decode, Db.Column.admits, Db.Value.hasTy]
  | bytes b => cases hc : c.ty <;> simp_all [param, decode, Db.Column.admits, Db.Value.hasTy]
  | text s => cases hc : c.ty <;> simp_all [param, decode, Db.Column.admits, Db.Value.hasTy]
  | bool b => cases hc : c.ty <;> cases b <;> simp_all [param, decode, Db.Column.admits, Db.Value.hasTy]

theorem mapM_decode (cs : List Db.Column) (r : Row) (hlen : r.length = cs.length)
    (h : (cs.zip r).all (fun (c, v) => c.admits v) = true) :
    (cs.zip (r.map param)).mapM (fun (c, v) => decode c v) = some r := by
  induction cs generalizing r with
  | nil => cases r <;> simp_all
  | cons c cs ih =>
    cases r with
    | nil => simp at hlen
    | cons v r =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      simp [List.map_cons, List.zip_cons_cons, List.mapM_cons, decode_param c v h.1,
        ih r (by simpa using hlen) h.2]

theorem decodeRow_param (t : Table) (r : Row) (h : t.admits r = true) :
    decodeRow t (r.map param).toArray = some r := by
  simp only [Table.admits, Bool.and_eq_true, beq_iff_eq] at h
  simp [decodeRow, h.1.1, mapM_decode t.columns r h.1.1 h.1.2]

end Lanes.Sqlite.Sql
