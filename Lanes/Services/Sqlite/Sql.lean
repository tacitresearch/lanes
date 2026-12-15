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
open Lanes.Db.Sql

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

def param : Db.Sql.Value → Sqlite.Value
  | .null => .null
  | .int i => .int i
  | .bytes b => .blob b
  | .text s => .text s
  | .bool b => .int (if b then 1 else 0)

/-- A value of a column, from SQLite's; `none` if it is not one. -/
def decode (c : Db.Sql.Column) : Sqlite.Value → Option Db.Sql.Value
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

private def arg (v : Db.Sql.Value) : Build String := do
  modify (·.push (param v))
  return s!"?{(← get).size}"

private def colName (t : Table) (n : Nat) : String := quote ((t.columns[n]?.map (·.name)).getD "")

private def columnList (t : Table) : String := ", ".intercalate (t.columns.map (quote ·.name))

private def keyCols (t : Table) : List Nat := List.range t.key

/-- `"c" = ?n AND …` for the columns `cols` and the values `vals`, prefixed by `pre`. -/
private def eqs (t : Table) (pre : String) (cols : List Nat) (vals : Row) : Build String := do
  let parts ← (cols.zip vals).mapM fun (n, v) => do return s!"{pre}{colName t n} = {← arg v}"
  return " AND ".intercalate parts

private def whereClause (parts : List String) : String :=
  if parts.isEmpty then "" else " WHERE " ++ " AND ".intercalate parts

/-- `NOT EXISTS` a row of another key with the values of `row` in the unique index `i` of `t`. -/
private def noClashIn (t : Table) (row : Row) (i : Index) : Build String := do
  let sameKey ← eqs t "o." (keyCols t) (t.keyOf row)
  return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({← eqs t "o." i.columns (i.project row)}))"

/-- `NOT EXISTS` a row of another key with the values of `row` in each unique index of `t`. -/
private def noClash (t : Table) (row : Row) : Build (List String) :=
  (t.indexes.filter (·.unique)).mapM (noClashIn t row)

private def selectSql (t : Table) (conds : List String) (suffix : String) : String :=
  s!"SELECT {columnList t} FROM {quote t.name}{whereClause conds}{suffix}"

private def argNat (n : Nat) : Build String :=
  arg (.int (Int64.ofNat (min n (2 ^ 63 - 1))))

@[no_expose] def values (row : Row) : Build (List String) := row.mapM arg

/-- A statement's text, its parameters, and whether the session should cache its prepared handle. -/
structure Statement where
  sql : String
  params : Array Sqlite.Value := #[]
  prepare : Bool := true
  deriving Inhabited

/-- A table's `CREATE TABLE`, then a `CREATE INDEX` for each of its
indexes; with `ifAbsent`, each made only if it is not there. -/
def create (t : Table) (ifAbsent : Bool := false) : List String :=
  Db.Ddl.sqliteTableStmts t ifAbsent

/-- Full SQLite DDL for a schema, suitable for writing a migration file. -/
def ddl (schema : Schema) (ifAbsent : Bool := false) : String :=
  Db.Ddl.sqliteSchemaDdl schema ifAbsent

/-! ## Answers -/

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

/-- How an attempt whose transaction answered `a` ended, by the answer to its `COMMIT`. -/
def committed {E A : Type} (a : A) : Answer → Attempt E A
  | .rows _ => .committed a
  | .error _ code => if busy code then .conflict else .unknown

/-- An attempt whose `COMMIT` was sent is tried again only when SQLite answered it busy. -/
theorem committed_retried {E A : Type} {a : A} {r : Answer} {attempts_max n : Nat}
    (h : Retry.next attempts_max n (committed (E := E) a r) = none) :
    ∃ message code, r = .error message code ∧ busy code = true := by
  cases r with
  | rows _ => simp [committed, Retry.next] at h
  | error message code =>
    refine ⟨message, code, rfl, ?_⟩
    simp only [committed] at h
    split at h
    · assumption
    · simp [Retry.next] at h

/-! ## A value reads back from its parameter -/

theorem decode_param (c : Db.Sql.Column) (v : Db.Sql.Value) (h : c.admits v = true) :
    decode c (param v) = some v := by
  cases v with
  | null => simpa [param, decode, Db.Sql.Column.admits] using h
  | int i => cases hc : c.ty <;> simp_all [param, decode, Db.Sql.Column.admits, Db.Sql.Value.hasTy]
  | bytes b => cases hc : c.ty <;> simp_all [param, decode, Db.Sql.Column.admits, Db.Sql.Value.hasTy]
  | text s => cases hc : c.ty <;> simp_all [param, decode, Db.Sql.Column.admits, Db.Sql.Value.hasTy]
  | bool b => cases hc : c.ty <;> cases b <;> simp_all [param, decode, Db.Sql.Column.admits, Db.Sql.Value.hasTy]

theorem mapM_decode (cs : List Db.Sql.Column) (r : Row) (hlen : r.length = cs.length)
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

/-! ## Rich v0.1 `Sql.Op` compilation and decoding -/

/-- Translate a SQL `LIKE` pattern (`%` / `_`, all other chars literal) into a case-sensitive
SQLite `GLOB` pattern (`*` / `?`, escaping `*`, `?`, `[`). -/
private def likeToGlob (pat : String) : String :=
  String.ofList <| pat.toList.flatMap fun c =>
    match c with
    | '%' => ['*']
    | '_' => ['?']
    | '*' => ['[', '*', ']']
    | '?' => ['[', '?', ']']
    | '[' => ['[', '[', ']']
    | c => [c]

private def sqlCondSql (t : Table) (pre : String) : Nat × Sql.Cond → Build String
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

/-- Lower `Sql.Where` to SQLite boolean SQL, wrapping `NOT` in `COALESCE(..., 0)` so SQL's
three-valued `NULL` logic matches Lean's two-valued `!(w.holds r)`. -/
private def sqlWhereSql (t : Table) (pre : String) : Sql.Where → Build String
  | .true_ => return "1 = 1"
  | .atom col cond => sqlCondSql t pre (col, cond)
  | .and a b => do return s!"({← sqlWhereSql t pre a} AND {← sqlWhereSql t pre b})"
  | .or a b => do return s!"({← sqlWhereSql t pre a} OR {← sqlWhereSql t pre b})"
  | .not w => do return s!"NOT COALESCE(({← sqlWhereSql t pre w}), 0)"

/-- Lower `Sql.Filter` to two-valued SQLite boolean SQL. -/
private def sqlFilterSql (t : Table) : Sql.Filter → Build String
  | .base w => sqlWhereSql t "" w
  | .inSubquery col sub => do
    let innerWhere ← match sub.where_ with
      | .true_ => pure ""
      | w => do pure s!" WHERE {← sqlWhereSql sub.table "" w}"
    return s!"COALESCE({colName t col} IN (SELECT {colName sub.table sub.col} FROM {quote sub.table.name}{innerWhere}), 0)"
  | .and a b => do return s!"({← sqlFilterSql t a} AND {← sqlFilterSql t b})"
  | .or a b => do return s!"({← sqlFilterSql t a} OR {← sqlFilterSql t b})"
  | .not f => do return s!"NOT COALESCE(({← sqlFilterSql t f}), 0)"

private def keysetSql (t : Table) (pre : String) (kb : KeysetBound) : Build String := do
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

private def richWhereParts (t : Table) (pre : String)
    (where_ : Sql.Where) (keyset : Option KeysetBound := none) : Build (List String) := do
  let mut parts : List String := []
  if where_ != .true_ then
    parts := parts ++ [← sqlWhereSql t pre where_]
  if let some kb := keyset then
    parts := parts ++ [← keysetSql t pre kb]
  return parts

private def richFilterParts (t : Table) (where_ : Sql.Where) (keyset : Option KeysetBound)
    (filter : Sql.Filter) : Build (List String) := do
  let base ← richWhereParts t "" where_ keyset
  match filter with
  | .base .true_ => return base
  | f => return base ++ [← sqlFilterSql t f]

private def richOrderSql (s : Sql.Scan) : Build String := do
  let specs := s.orderBy.map fun sp =>
    let dir := match sp.order with | .asc => "ASC NULLS FIRST" | .desc => "DESC NULLS LAST"
    s!"{colName s.table sp.column} {dir}"
  let pkTie := (keyCols s.table).map fun n => s!"{colName s.table n} ASC NULLS FIRST"
  let lim ← argNat s.limit
  return s!" ORDER BY {", ".intercalate (specs ++ pkTie)} LIMIT {lim}"

/-- Deduplicate column assignments keeping the last write per column (matching `applySets`). -/
private def dedupSets (sets : List (Nat × Db.Sql.Value)) : List (Nat × Db.Sql.Value) :=
  sets.foldl (fun acc (n, v) => (acc.filter (·.1 != n)) ++ [(n, v)]) []

private def noClashPatch (t : Table) (k : Row) (eff : List (Nat × Db.Sql.Value)) : Build (List String) :=
  let touched := t.indexes.filter fun i => i.unique && i.columns.any fun n => eff.any (·.1 == n)
  touched.mapM fun i => do
    let sameKey ← eqs t "o." (keyCols t) k
    let colEqs ← i.columns.mapM fun n => do
      match eff.lookup n with
      | some v => return s!"o.{colName t n} = {← arg v}"
      | none => return s!"o.{colName t n} = {quote t.name}.{colName t n}"
    return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({" AND ".intercalate colEqs}))"

private def noClashUpdateWhere (t : Table) (where_ : Sql.Where)
    (eff : List (Nat × Db.Sql.Value)) : Build (List String) :=
  let touched := t.indexes.filter fun i => i.unique && i.columns.any fun n => eff.any (·.1 == n)
  touched.mapM fun i => do
    let sameKey := " AND ".intercalate ((keyCols t).map fun n => s!"o1.{colName t n} = o2.{colName t n}")
    let p1 ← richWhereParts t "o1." where_
    let p2 ← richWhereParts t "o2." where_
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

private def sqlWhereHasAnyOf : Sql.Where → Bool
  | .true_ => false
  | .atom _ (.anyOf _) => true
  | .atom _ _ => false
  | .and a b | .or a b => sqlWhereHasAnyOf a || sqlWhereHasAnyOf b
  | .not w => sqlWhereHasAnyOf w

private def sqlFilterHasAnyOf : Sql.Filter → Bool
  | .base w => sqlWhereHasAnyOf w
  | .inSubquery _ sub => sqlWhereHasAnyOf sub.where_
  | .and a b | .or a b => sqlFilterHasAnyOf a || sqlFilterHasAnyOf b
  | .not f => sqlFilterHasAnyOf f

private def sqlOpHasAnyOf : Sql.Op → Bool
  | .scan s | .count s | .exists_ s | .aggregate s _ _ | .countBy s _ _ => sqlWhereHasAnyOf s.where_
  | .scanFilter s f | .countFilter s f | .existsFilter s f =>
    sqlWhereHasAnyOf s.where_ || sqlFilterHasAnyOf f
  | .updateWhere _ _ _ where_ | .deleteWhere _ _ where_ => sqlWhereHasAnyOf where_
  | .get .. | .insert .. | .upsert .. | .update .. | .patch .. | .delete .. => false

private def sqlOpSql (o : Sql.Op) (trackLive : Bool := false) : Build String :=
  match o with
  | .get t k => do
    return selectSql t [← eqs t "" (keyCols t) k] ""
  | .scan s => do
    let parts ← richWhereParts s.table "" s.where_ s.keyset
    return selectSql s.table parts (← richOrderSql s)
  | .count s => do
    let parts ← richWhereParts s.table "" s.where_ s.keyset
    return s!"SELECT COUNT(*) FROM {quote s.table.name}{whereClause parts}"
  | .exists_ s => do
    let parts ← richWhereParts s.table "" s.where_ s.keyset
    return s!"SELECT EXISTS(SELECT 1 FROM {quote s.table.name}{whereClause parts})"
  | .scanFilter s f => do
    let parts ← richFilterParts s.table s.where_ s.keyset f
    return selectSql s.table parts (← richOrderSql s)
  | .countFilter s f => do
    let parts ← richFilterParts s.table s.where_ s.keyset f
    return s!"SELECT COUNT(*) FROM {quote s.table.name}{whereClause parts}"
  | .existsFilter s f => do
    let parts ← richFilterParts s.table s.where_ s.keyset f
    return s!"SELECT EXISTS(SELECT 1 FROM {quote s.table.name}{whereClause parts})"
  | .aggregate s fn col => do
    let parts ← richWhereParts s.table "" s.where_ s.keyset
    let colS := colName s.table col
    -- SQLite's SUM fails when a running sum in its scan order leaves Int64; the halves summed
    -- apart give the exact sum below 2^31 matching rows.
    let halves := s!"COALESCE(SUM({colS} >> 32), 0), COALESCE(SUM({colS} & 4294967295), 0)"
    let sel := match fn with
      | .sum => halves
      | .min => s!"MIN({colS})"
      | .max => s!"MAX({colS})"
      | .avg => s!"{halves}, COUNT({colS})"
    return s!"SELECT {sel} FROM {quote s.table.name}{whereClause parts}"
  | .countBy s col order => do
    let parts ← richWhereParts s.table "" s.where_ s.keyset
    let tbl := quote s.table.name
    let c := s!"{tbl}.{colName s.table col}"
    let grp := if s.table.columns[col]?.any (·.ty == .text) then s!"{c} COLLATE BINARY" else c
    let ord := match order with
      | .keyAsc => s!"{grp} ASC NULLS FIRST"
      | .keyDesc => s!"{grp} DESC NULLS LAST"
      | .countDesc => s!"COUNT(*) DESC, {grp} ASC NULLS FIRST"
      | .countAsc => s!"COUNT(*) ASC, {grp} ASC NULLS FIRST"
    let lim ← argNat s.limit
    return s!"SELECT {c}, COUNT(*) FROM {tbl}{whereClause parts} GROUP BY {grp} ORDER BY {ord} LIMIT {lim}"
  | .insert t r => do
    let vals ← values r
    let free := s!"NOT EXISTS (SELECT 1 FROM {quote t.name} WHERE {← eqs t "" (keyCols t) (t.keyOf r)})"
    let guards ← noClash t r
    return s!"INSERT INTO {quote t.name} ({columnList t}) SELECT {", ".intercalate vals}{whereClause (free :: guards)} RETURNING 1"
  | .upsert t r => do
    let vals ← values r
    let guards ← noClash t r
    let sets := t.columns.map fun c => s!"{quote c.name} = excluded.{quote c.name}"
    let keys := ", ".intercalate ((keyCols t).map (colName t))
    return s!"INSERT INTO {quote t.name} ({columnList t}) SELECT {", ".intercalate vals}{whereClause guards} ON CONFLICT ({keys}) DO UPDATE SET {", ".intercalate sets} RETURNING 1"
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
  | .updateWhere t sets returning where_ => do
    let eff := dedupSets sets
    let setClauses ← eff.mapM fun (n, v) => do return s!"{colName t n} = {← arg v}"
    let parts ← richWhereParts t "" where_
    let guards ← noClashUpdateWhere t where_ eff
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate setClauses}{whereClause (parts ++ guards)} RETURNING {retClause}"
  | .delete t k returning => do
    let key ← eqs t "" (keyCols t) k
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"DELETE FROM {quote t.name}{whereClause [key]} RETURNING {retClause}"
  | .deleteWhere t returning where_ => do
    let parts ← richWhereParts t "" where_
    let retClause := if returning || trackLive then columnList t else "1"
    return s!"DELETE FROM {quote t.name}{whereClause parts} RETURNING {retClause}"

/-- Compiled SQLite statement for a valid `Sql.Op`. -/
@[no_expose] def sqlOpStatement (o : Sql.Op) (trackLive : Bool := false) : Statement :=
  let (sql, params) := (sqlOpSql o trackLive).run #[]
  { sql, params, prepare := !sqlOpHasAnyOf o }

private def sortByPk (t : Table) (rows : List Row) : List Row :=
  rows.mergeSort fun a b => compareRows (t.keyOf a) (t.keyOf b) != .gt

/-- The sum of the high and low halves of `Sql.Op.aggregate`'s SQL, or `none` past `Int64` (where
`Sql.Op.exec` fails with `Sql.Op.overflows`). -/
def exactSum (hi lo : Int64) : Option Int64 :=
  let s := hi.toInt * 2 ^ 32 + lo.toInt
  if fitsInt64 s then some (Int64.ofInt s) else none

/-- Decode SQLite rows for `sqlOpStatement o trackLive`, returning `(Sql.Result, returnedRows)`. -/
@[no_expose] def decodeSqlOp (o : Sql.Op) (trackLive : Bool) (rows : Array (Array Sqlite.Value)) :
    Option (Sql.Result × List Row) :=
  match o with
  | .get t _ =>
    match rows.toList with
    | [] => some (.row none, [])
    | [row] => (decodeRow t row).map fun r => (.row (some r), [r])
    | _ :: _ :: _ => none
  | .scan s | .scanFilter s _ =>
    if rows.size ≤ s.limit then
      (rows.toList.mapM (decodeRow s.table)).map fun rs => (.rows rs, rs)
    else none
  | .count _ | .countFilter _ _ =>
    match rows.toList with
    | [row] =>
      match row.toList with
      | [.int i] => if 0 ≤ i.toInt then some (.count i.toInt.toNat, []) else none
      | [] | [.null] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | [] | _ :: _ :: _ => none
  | .exists_ _ | .existsFilter _ _ =>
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
      | [.int hi, .int lo] => (exactSum hi lo).map fun s => (.agg (.sum s), [])
      | _ => none
    | .min, [row] | .max, [row] =>
      match row.toList with
      | [.null] => some (.agg (.opt none), [])
      | [.int v] => some (.agg (.opt (some v)), [])
      | [] | [.text _] | [.blob _] | _ :: _ :: _ => none
    | .avg, [row] =>
      match row.toList with
      | [.int hi, .int lo, .int c] =>
        if c == 0 then some (.agg (.avg none), [])
        else if 0 < c.toInt then
          (exactSum hi lo).map fun s => (.agg (.avg (some (s, c.toInt.toNat))), [])
        else none
      | _ => none
    | _, _ => none
  | .countBy s col _ =>
    if rows.size ≤ s.limit then
      match s.table.columns[col]? with
      | none => none
      | some c =>
        (rows.toList.mapM fun (row : Array Sqlite.Value) =>
          match row.toList with
          | [vRaw, .int i] =>
            if 0 ≤ i.toInt then
              (decode c vRaw).map fun v => (v, i.toInt.toNat)
            else none
          | _ => none).map fun gs => (.groupCounts gs, [])
    else none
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
  | .updateWhere t _ true _ | .deleteWhere t true _ =>
    (rows.toList.mapM (decodeRow t)).map fun rs =>
      let sorted := sortByPk t rs
      (.rows sorted, sorted)
  | .updateWhere t _ false _ | .deleteWhere t false _ =>
    if trackLive then
      (rows.toList.mapM (decodeRow t)).map fun rs => (.count rs.length, sortByPk t rs)
    else
      some (.count rows.size, [])

/-- Classify and decode a SQLite answer for a `Sql.Op`. -/
def replySqlOp {E A : Type} (o : Sql.Op) (trackLive : Bool) (r : Answer) :
    Except (Attempt E A) (Sql.Result × List Row) :=
  match classify r with
  | .rows rows =>
    match decodeSqlOp o trackLive rows with
    | some pair => .ok pair
    | none => .error (.error "")
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

end Lanes.Sqlite.Sql
