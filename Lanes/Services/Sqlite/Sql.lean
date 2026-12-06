/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Basic
public import Lanes.Db.Ddl
public import Lanes.Db.Footprint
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

/-- A table's `CREATE TABLE` (with any foreign keys), then a `CREATE INDEX` for each of its
indexes; with `ifAbsent`, each made only if it is not there. -/
def create (t : Table) (ifAbsent : Bool := false) : List String :=
  Db.Ddl.sqliteTableStmts t ifAbsent

/-- Full SQLite DDL for a schema, suitable for writing a migration file. -/
def ddl (schema : Schema) (ifAbsent : Bool := false) : String :=
  Db.Ddl.sqliteSchemaDdl schema ifAbsent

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

/-! ## Live `Op` statement (`RETURNING` on `DELETE`) -/

/-- Like `statement`, except `DELETE` returns the full deleted row so live announcements capture
exact secondary-index values without blind-write coarsening. -/
def statementForLive (o : Op) : Statement :=
  match o with
  | .delete t k =>
    let (sql, params) := (do
      return s!"DELETE FROM {quote t.name}{whereClause [← eqs t "" (keyCols t) k]} RETURNING {columnList t}").run #[]
    { sql, params, prepare := true }
  | .get .. | .getForUpdate .. | .scan _ | .count _ | .scanCols ..
  | .insert .. | .update .. | .upsert .. => statement o

/-- Decode the answer to `statementForLive o`, returning `(ret, oldRows?)` where `oldRows?` is
`some [deletedRow]` for a live `DELETE` that removed a row. -/
def replyLive {A : Type} : (o : Op) → Answer → Except (Attempt A) (o.Ret × Option (List Row))
  | .delete t _, r =>
    match classify r with
    | .rows rows =>
      match rows.toList with
      | [] => .ok (false, some [])
      | [row] =>
        match decodeRow t row with
        | some decoded => .ok (true, some [decoded])
        | none => .error (.error "")
      | _ :: _ :: _ => .error (.error "")
    | .conflict => .error .conflict
    | .dropped => .error .dropped
    | .error code => .error (.error code)
  | o, r => (reply o r).map (·, none)

/-! ## Rich v0.1 `SqlOp` compilation and decoding -/

/-- Translate a SQL `LIKE` pattern (`%` / `_`, all other chars literal) into a case-sensitive
SQLite `GLOB` pattern (`*` / `?`, escaping `*`, `?`, `[`). -/
def likeToGlob (pat : String) : String :=
  String.ofList <| pat.toList.flatMap fun c =>
    match c with
    | '%' => ['*']
    | '_' => ['?']
    | '*' => ['[', '*', ']']
    | '?' => ['[', '?', ']']
    | '[' => ['[', '[', ']']
    | c => [c]

def sqlCondSql (t : Table) (pre : String) : Nat × SqlCond → Build String
  | (n, .isNull) => return s!"{pre}{colName t n} IS NULL"
  | (n, .isNotNull) => return s!"{pre}{colName t n} IS NOT NULL"
  | (n, .eq v) => return s!"{pre}{colName t n} = {← arg v}"
  | (n, .ne v) => return s!"{pre}{colName t n} != {← arg v}"
  | (n, .gt v) => return s!"{pre}{colName t n} > {← arg v}"
  | (n, .ge v) => return s!"{pre}{colName t n} >= {← arg v}"
  | (n, .lt v) => return s!"{pre}{colName t n} < {← arg v}"
  | (n, .le v) => return s!"{pre}{colName t n} <= {← arg v}"
  | (n, .like pat) => return s!"{pre}{colName t n} GLOB {← arg (.text (likeToGlob pat))}"
  | (n, .ilike pat) => return s!"lower({pre}{colName t n}) GLOB {← arg (.text (likeToGlob pat.toLower))}"
  | (n, .anyOf vs) => do
    if vs.isEmpty then return "0 = 1"
    let ps ← vs.mapM arg
    return s!"{pre}{colName t n} IN ({", ".intercalate ps})"

/-- Lower `SqlWhere` to SQLite boolean SQL, wrapping `NOT` in `COALESCE(..., 0)` so SQL's
three-valued `NULL` logic matches Lean's two-valued `!(w.holds r)`. -/
def sqlWhereSql (t : Table) (pre : String) : SqlWhere → Build String
  | .true_ => return "1 = 1"
  | .atom col cond => sqlCondSql t pre (col, cond)
  | .and a b => do return s!"({← sqlWhereSql t pre a} AND {← sqlWhereSql t pre b})"
  | .or a b => do return s!"({← sqlWhereSql t pre a} OR {← sqlWhereSql t pre b})"
  | .not w => do return s!"NOT COALESCE(({← sqlWhereSql t pre w}), 0)"

def keysetSql (t : Table) (pre : String) (kb : KeysetBound) : Build String := do
  let op := match kb.order, kb.inclusive with
    | .asc, false => ">"
    | .asc, true => ">="
    | .desc, false => "<"
    | .desc, true => "<="
  match kb.columns, kb.values with
  | [c], [v] => return s!"{pre}{colName t c} {op} {← arg v}"
  | cs, vs =>
    let lhs := ", ".intercalate (cs.map fun n => s!"{pre}{colName t n}")
    let rhs := ", ".intercalate (← vs.mapM arg)
    return s!"({lhs}) {op} ({rhs})"

def richWhereParts (t : Table) (pre : String) (conds : List (Nat × SqlCond))
    (extraWhere : SqlWhere) (keyset : Option KeysetBound := none) : Build (List String) := do
  let mut parts ← conds.mapM (sqlCondSql t pre)
  if extraWhere != .true_ then
    parts := parts ++ [← sqlWhereSql t pre extraWhere]
  if let some kb := keyset then
    parts := parts ++ [← keysetSql t pre kb]
  return parts

def richOrderSql (s : RichScan) : Build String := do
  let specs := s.orderBy.map fun sp =>
    let dir := match sp.order with | .asc => "ASC NULLS FIRST" | .desc => "DESC NULLS LAST"
    s!"{colName s.table sp.column} {dir}"
  let pkTie := (keyCols s.table).map fun n => s!"{colName s.table n} ASC NULLS FIRST"
  let lim ← argNat s.limit
  return s!" ORDER BY {", ".intercalate (specs ++ pkTie)} LIMIT {lim}"

/-- Deduplicate column assignments keeping the last write per column (matching `applySets`). -/
def dedupSets (sets : List (Nat × Db.Value)) : List (Nat × Db.Value) :=
  sets.foldl (fun acc (n, v) => (acc.filter (·.1 != n)) ++ [(n, v)]) []

def noClashPatch (t : Table) (k : Row) (eff : List (Nat × Db.Value)) : Build (List String) :=
  let touched := t.indexes.filter fun i => i.unique && i.columns.any fun n => eff.any (·.1 == n)
  touched.mapM fun i => do
    let sameKey ← eqs t "o." (keyCols t) k
    let colEqs ← i.columns.mapM fun n => do
      match eff.lookup n with
      | some v => return s!"o.{colName t n} = {← arg v}"
      | none => return s!"o.{colName t n} = {quote t.name}.{colName t n}"
    return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({" AND ".intercalate colEqs}))"

def noClashUpdateWhere (t : Table) (conds : List (Nat × SqlCond)) (extraWhere : SqlWhere)
    (eff : List (Nat × Db.Value)) : Build (List String) :=
  let touched := t.indexes.filter fun i => i.unique && i.columns.any fun n => eff.any (·.1 == n)
  touched.mapM fun i => do
    let sameKey := " AND ".intercalate ((keyCols t).map fun n => s!"o1.{colName t n} = o2.{colName t n}")
    let p1 ← richWhereParts t "o1." conds extraWhere
    let p2 ← richWhereParts t "o2." conds extraWhere
    let w1 := if p1.isEmpty then "1 = 1" else " AND ".intercalate p1
    let w2 := if p2.isEmpty then "1 = 1" else " AND ".intercalate p2
    let colEqs ← i.columns.mapM fun n => do
      match eff.lookup n with
      | some v =>
        let v1 ← arg v
        let v2 ← arg v
        return s!"(CASE WHEN ({w1}) THEN {v1} ELSE o1.{colName t n} END) = (CASE WHEN ({w2}) THEN {v2} ELSE o2.{colName t n} END)"
      | none => return s!"o1.{colName t n} = o2.{colName t n}"
    return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o1 JOIN {quote t.name} AS o2 ON NOT ({sameKey}) WHERE (({w1}) OR ({w2})) AND ({" AND ".intercalate colEqs}))"

def sqlWhereHasAnyOf : SqlWhere → Bool
  | .true_ => false
  | .atom _ (.anyOf _) => true
  | .atom _ _ => false
  | .and a b | .or a b => sqlWhereHasAnyOf a || sqlWhereHasAnyOf b
  | .not w => sqlWhereHasAnyOf w

def sqlOpHasAnyOf : SqlOp → Bool
  | .scan s | .count s | .exists_ s | .aggregate s _ _ =>
    s.conds.any (·.2 matches .anyOf _) || sqlWhereHasAnyOf s.where_
  | .updateWhere _ conds _ _ extra | .deleteWhere _ conds _ extra =>
    conds.any (·.2 matches .anyOf _) || sqlWhereHasAnyOf extra
  | .get .. | .getForUpdate .. | .insert .. | .upsert .. | .update .. | .patch .. | .delete ..
  | .rawRead .. => false

def sqlOpSql (o : SqlOp) (trackLive : Bool := false) : Build String :=
  match o with
  | .get t k | .getForUpdate t k _ => do
    return selectSql t [← eqs t "" (keyCols t) k] ""
  | .scan s => do
    let parts ← richWhereParts s.table "" s.conds s.where_ s.keyset
    return selectSql s.table parts (← richOrderSql s)
  | .count s => do
    let parts ← richWhereParts s.table "" s.conds s.where_ s.keyset
    return s!"SELECT COUNT(*) FROM {quote s.table.name}{whereClause parts}"
  | .exists_ s => do
    let parts ← richWhereParts s.table "" s.conds s.where_ s.keyset
    return s!"SELECT EXISTS(SELECT 1 FROM {quote s.table.name}{whereClause parts})"
  | .aggregate s fn col => do
    let parts ← richWhereParts s.table "" s.conds s.where_ s.keyset
    let colS := colName s.table col
    let sel := match fn with
      | .sum => s!"COALESCE(SUM({colS}), 0)"
      | .min => s!"MIN({colS})"
      | .max => s!"MAX({colS})"
      | .avg => s!"SUM({colS}), COUNT({colS})"
    return s!"SELECT {sel} FROM {quote s.table.name}{whereClause parts}"
  | .insert t r => opSql (.insert t r)
  | .upsert t r => opSql (.upsert t r)
  | .update t r returning => do
    let cols := (List.range t.columns.length).drop t.key
    let sets ← if cols.isEmpty then pure [s!"{colName t 0} = {colName t 0}"]
      else cols.mapM fun n => do return s!"{colName t n} = {← arg (r.getD n .null)}"
    let key ← eqs t "" (keyCols t) (t.keyOf r)
    let guards ← noClash t r
    let retClause := if returning then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate sets}{whereClause (key :: guards)} RETURNING {retClause}"
  | .patch t k sets returning => do
    let eff := dedupSets sets
    let setClauses ← eff.mapM fun (n, v) => do return s!"{colName t n} = {← arg v}"
    let key ← eqs t "" (keyCols t) k
    let guards ← noClashPatch t k eff
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate setClauses}{whereClause (key :: guards)} RETURNING {retClause}"
  | .updateWhere t conds sets returning extraWhere => do
    let eff := dedupSets sets
    let setClauses ← eff.mapM fun (n, v) => do return s!"{colName t n} = {← arg v}"
    let parts ← richWhereParts t "" conds extraWhere
    let guards ← noClashUpdateWhere t conds extraWhere eff
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate setClauses}{whereClause (parts ++ guards)} RETURNING {retClause}"
  | .delete t k returning => do
    let key ← eqs t "" (keyCols t) k
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"DELETE FROM {quote t.name}{whereClause [key]} RETURNING {retClause}"
  | .deleteWhere t conds returning extraWhere => do
    let parts ← richWhereParts t "" conds extraWhere
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"DELETE FROM {quote t.name}{whereClause parts} RETURNING {retClause}"
  | .rawRead _ sql params => do
    for v in params do discard <| arg v
    return sql

/-- Compiled SQLite statement for a valid `SqlOp`. -/
def sqlOpStatement (o : SqlOp) (trackLive : Bool := false) : Statement :=
  let (sql, params) := (sqlOpSql o trackLive).run #[]
  { sql, params, prepare := !sqlOpHasAnyOf o }

def sortByPk (t : Table) (rows : List Row) : List Row :=
  rows.mergeSort fun a b => compareRows (t.keyOf a) (t.keyOf b) != .gt

/-- Decode SQLite rows for `sqlOpStatement o trackLive`, returning `(SqlResult, returnedRows)`. -/
def decodeSqlOp (o : SqlOp) (trackLive : Bool) (rows : Array (Array Sqlite.Value)) :
    Option (SqlResult × List Row) :=
  match o with
  | .get t _ | .getForUpdate t _ _ =>
    match rows.toList with
    | [] => some (.row none, [])
    | [row] => (decodeRow t row).map fun r => (.row (some r), [r])
    | _ :: _ :: _ => none
  | .scan s =>
    if rows.size ≤ s.limit then
      (rows.toList.mapM (decodeRow s.table)).map fun rs => (.rows rs, rs)
    else none
  | .count _ =>
    match rows.toList with
    | [row] =>
      match row.toList with
      | [.int i] => if 0 ≤ i.toInt then some (.count i.toInt.toNat, []) else none
      | [] | [.null] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | [] | _ :: _ :: _ => none
  | .exists_ _ =>
    match rows.toList with
    | [row] =>
      match row.toList with
      | [.int i] => some (.bool (i != 0), [])
      | [] | [.null] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | [] | _ :: _ :: _ => none
  | .aggregate _ fn _ =>
    match fn, rows.toList with
    | .sum, [row] =>
      match row.toList with
      | [.int s] => some (.agg (.sum s), [])
      | [] | [.null] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | .min, [row] | .max, [row] =>
      match row.toList with
      | [.null] => some (.agg (.opt none), [])
      | [.int v] => some (.agg (.opt (some v)), [])
      | [] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | .avg, [row] =>
      match row.toList with
      | [.null, .int c] => if c == 0 then some (.agg (.avg none), []) else none
      | [.int s, .int c] => if 0 < c.toInt then some (.agg (.avg (some (s, c.toInt.toNat))), []) else none
      | _ => none
    | _, _ => none
  | .insert .. | .upsert .. =>
    match rows.toList with
    | [] => some (.bool false, [])
    | [_] => some (.bool true, [])
    | _ :: _ :: _ => none
  | .update t _ true =>
    match rows.toList with
    | [] => some (.row none, [])
    | [row] => (decodeRow t row).map fun r => (.row (some r), [r])
    | _ :: _ :: _ => none
  | .update _ _ false =>
    match rows.toList with
    | [] => some (.bool false, [])
    | [_] => some (.bool true, [])
    | _ :: _ :: _ => none
  | .patch t _ _ true | .delete t _ true =>
    match rows.toList with
    | [] => some (.row none, [])
    | [row] => (decodeRow t row).map fun r => (.row (some r), [r])
    | _ :: _ :: _ => none
  | .patch t _ _ false | .delete t _ false =>
    if trackLive then
      match rows.toList with
      | [] => some (.bool false, [])
      | [row] => (decodeRow t row).map fun r => (.bool true, [r])
      | _ :: _ :: _ => none
    else
      match rows.toList with
      | [] => some (.bool false, [])
      | [_] => some (.bool true, [])
      | _ :: _ :: _ => none
  | .updateWhere t _ _ true _ | .deleteWhere t _ true _ =>
    (rows.toList.mapM (decodeRow t)).map fun rs =>
      let sorted := sortByPk t rs
      (.rows sorted, sorted)
  | .updateWhere t _ _ false _ | .deleteWhere t _ false _ =>
    if trackLive then
      (rows.toList.mapM (decodeRow t)).map fun rs => (.count rs.length, sortByPk t rs)
    else
      some (.count rows.size, [])
  | .rawRead .. =>
    let decoded := rows.toList.map fun row =>
      row.toList.map fun
        | .null => Db.Value.null
        | .int i => Db.Value.int i
        | .blob b => Db.Value.bytes b
        | .text s => Db.Value.text s
    some (.rows decoded, [])

/-- Classify and decode a SQLite answer for a `SqlOp`. -/
def replySqlOp {A : Type} (o : SqlOp) (trackLive : Bool) (r : Answer) :
    Except (Attempt A) (SqlResult × List Row) :=
  match classify r with
  | .rows rows =>
    match decodeSqlOp o trackLive rows with
    | some pair => .ok pair
    | none => .error (.error "")
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

/-- Update `Seen` after a `SqlOp` completes. -/
def seenAfterSqlOp (s : Seen) (o : SqlOp) (res : SqlResult) (retRows : List Row) : Seen :=
  match o with
  | .get t _ | .getForUpdate t _ _ =>
    match res with
    | .row (some r) => (Seen.entry t r :: s).take Seen.seen_max
    | .row none | .rows _ | .count _ | .bool _ | .agg _ | .unit => s
  | .scan sc =>
    match res with
    | .rows rs => (rs.map (Seen.entry sc.table) ++ s).take Seen.seen_max
    | .row _ | .count _ | .bool _ | .agg _ | .unit => s
  | .insert t r | .upsert t r =>
    if res == .bool true then (Seen.entry t r :: s).take Seen.seen_max else s
  | .update t r _ =>
    match res with
    | .bool true | .row (some _) => (Seen.entry t r :: s).take Seen.seen_max
    | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => s
  | .patch t _ _ _ =>
    match retRows with
    | r :: _ => (Seen.entry t r :: s).take Seen.seen_max
    | [] => s
  | .updateWhere t _ _ _ _ =>
    (retRows.map (Seen.entry t) ++ s).take Seen.seen_max
  | .count _ | .exists_ _ | .aggregate .. | .delete .. | .deleteWhere .. | .rawRead .. => s

/-- Exact live `Change`s produced by one `SqlOp` given `seen` and its decoded `RETURNING` rows. -/
def sqlOpChanges (seen : Seen) (o : SqlOp) (res : SqlResult) (retRows : List Row) : List Change :=
  match o with
  | .get .. | .getForUpdate .. | .scan _ | .count _ | .exists_ _ | .aggregate .. | .rawRead .. => []
  | .insert t r => if res == .bool true then [Change.ofRow t r] else []
  | .upsert t r =>
    if res == .bool true then [Change.ofRow t r, Change.before t (seen.change t (t.keyOf r)) (t.keyOf r)]
    else []
  | .update t r _ =>
    match res with
    | .bool true | .row (some _) =>
      [Change.ofRow t r, Change.before t (seen.change t (t.keyOf r)) (t.keyOf r)]
    | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => []
  | .patch t k _ _ =>
    match retRows with
    | r :: _ => [Change.ofRow t r, Change.before t (seen.change t k) k]
    | [] =>
      match res with
      | .bool true | .row (some _) => [Change.before t (seen.change t k) k]
      | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => []
  | .updateWhere t _ _ _ _ =>
    if retRows.isEmpty then []
    else if t.indexes.isEmpty then retRows.map (Change.ofRow t)
    else retRows.map (Change.ofRow t) ++ retRows.map fun r => Change.ofKey t (t.keyOf r)
  | .delete t k _ =>
    match retRows with
    | old :: _ => [Change.ofRow t old]
    | [] =>
      match res with
      | .bool true | .row (some _) => [Change.before t (seen.change t k) k]
      | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => []
  | .deleteWhere t _ _ _ =>
    retRows.map (Change.ofRow t)

def simpleSqlCond : SqlCond → Option Cond
  | .eq v => some (.eq v)
  | .gt v => some (.gt v)
  | .ge v => some (.ge v)
  | .lt v => some (.lt v)
  | .le v => some (.le v)
  | .anyOf vs => some (.mem vs)
  | .ne _ | .isNull | .isNotNull | .like _ | .ilike _ => none

def simpleSqlWhere : SqlWhere → Option (List (Nat × Cond))
  | .true_ => some []
  | .atom n c => (simpleSqlCond c).map fun c' => [(n, c')]
  | .and a b => do return (← simpleSqlWhere a) ++ (← simpleSqlWhere b)
  | .or .. | .not _ => none

/-- Read footprint `Span`s covered by a read `SqlOp` (for live query watching). -/
def sqlOpSpans : SqlOp → List Span
  | .get t k | .getForUpdate t k _ => [.key t.name k]
  | .scan s | .count s =>
    match s.keyset, s.conds.mapM (fun (n, c) => (simpleSqlCond c).map (n, ·)), simpleSqlWhere s.where_ with
    | none, some cs1, some cs2 => [.range s.table.name (cs1 ++ cs2)]
    | _, _, _ => [.wholeTable s.table.name]
  | .exists_ s | .aggregate s _ _ => [.wholeTable s.table.name]
  | .rawRead tables _ _ => tables.map Span.wholeTable
  | .insert .. | .upsert .. | .update .. | .patch .. | .updateWhere ..
  | .delete .. | .deleteWhere .. => []

end Lanes.Sqlite.Sql
