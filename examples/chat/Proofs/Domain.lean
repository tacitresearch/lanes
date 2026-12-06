import Lanes.Proofs
import Chat.Web

/-!
Theorems for `Chat`. Nothing executable imports this file: `lake test` builds `Proofs.Axioms`
with warnings as errors so any `sorry` or non-standard axiom fails the run.

- `preserves`: every `Op` (`recent`, `after`, `say`) keeps every stored line within `line_max`
  bytes with no line break (`ValidDb`).
- `say_visible`: immediate read-your-writes — when `sayLine line` commits with `row`, `row` is
  immediately stored at `row.id` in the resulting `ChatDb`.
- `first_keeps`: the empty `ChatDb` satisfies `ValidDb` and represents `Db.empty ChatDb.schema`.
- `op_sql_sound`: every `Op` is SQL-sound under `ChatDb.linesRef.Represents`.
- `valid_always`: end-to-end SQL store-level all-runs preservation via `DbM.Store.invariant_sql`.
-/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

/-- Every `Op` (`recent`, `after`, `say`) preserves `ValidDb`. -/
theorem preserves {R : Type} (op : Op R) : DbM.Preserves (cmdHandler.run op) ValidDb := by
  cases op with
  | recent =>
    intro m db hinv
    unfold cmdHandler
    db_wp
    exact QueryM.preserves_all recentLines ValidDb m db hinv
  | after cursor limit =>
    intro m db hinv
    unfold cmdHandler
    db_wp
    exact QueryM.preserves_all (linesAfter cursor limit) ValidDb m db hinv
  | say line =>
    intro m db hinv
    unfold cmdHandler sayLine
    db_wp
    intro hok k l hget
    generalize nextLineId ((ChatDb.linesRef.scanWhereOp WhereClause.true_ lines.col.id.desc 1).eval db) = nextId at hget
    simp only [ChatDb.linesRef, ChatDb_codec_0, lines.codec, lines.key.keyOf_eq,
      TableMap.get_insert_snd] at hget
    cases hcon : db.lines.contains nextId
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte] at hget
      cases hkeq : (k == nextId)
      · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hinv k l hget
      · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact line.property
    · simp only [hcon, ↓reduceIte] at hget
      exact hinv k l hget

/-- **Immediate read-your-writes**: whenever `sayLine line` commits with `row`, `row` is
immediately present at `row.id` in the post-state `db'`. -/
theorem say_visible (line : Line) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : ChatDb} {row : ChatLine} {i' : Nat}
    (h : (sayLine line).run m ids i db = .ok (row, db', i')) :
    db'.lines.get row.id = some row := by
  have hwp : (sayLine line).wp (fun r d => d.lines.get r.id = some r) m db := by
    unfold sayLine
    db_wp
    intro hok
    generalize nextLineId ((ChatDb.linesRef.scanWhereOp WhereClause.true_ lines.col.id.desc 1).eval db) = nextId at hok ⊢
    simp only [ChatDb.linesRef, ChatDb_codec_0, lines.codec, lines.key.keyOf_eq,
      TableMap.insert] at hok ⊢
    by_cases hcon : db.lines.contains nextId = true <;> simp [hcon, TableMap.get_upsert] at hok ⊢
  exact DbM.wp_sound _ _ _ _ hwp ids i row db' i' h

/-- **Initial schema satisfies the invariant**: the empty `ChatDb` satisfies `ValidDb` and
represents `Db.empty ChatDb.schema`. -/
theorem first_keeps :
    ValidDb ChatDb.empty ∧
    ChatDb.linesRef.Represents ChatDb.empty (Db.Db.empty ChatDb.schema) := by
  refine ⟨fun k l h => by
    simp [ChatDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h, ?_⟩
  exact {
    holds := by decide
    keysMatch := fun kv h => by
      simp [ChatDb.empty, EmptyCollection.emptyCollection, TableMap.empty] at h
    rowsPerm := by
      simp [ChatDb.empty, EmptyCollection.emptyCollection, TableMap.empty,
        ChatDb.schema, Db.Db.empty, Db.Db.rows, ChatDb.linesRef]
  }

private theorem insertOp_valid (id : Int64) (line : Line) :
    (ChatDb.linesRef.insertOp { id, body := line.val }).sql.valid = true := by
  have htab : ChatDb.linesRef.table.valid = true := by decide
  have hcols : ChatDb.linesRef.table.columns =
      [{ name := "id", ty := .int }, { name := "body", ty := .text }] := by decide
  have hkey : ChatDb.linesRef.table.key = 1 := rfl
  have hidx : ChatDb.linesRef.table.indexes = [] := rfl
  have hrow : ChatDb.linesRef.codec.of.toRow { id, body := line.val } =
      [.int id, .text line.val] := rfl
  have hlen : line.val.utf8ByteSize ≤ 500 := by simpa [line_max] using line.property.1
  have hadm : ChatDb.linesRef.table.admits [.int id, .text line.val] = true := by
    simp [Table.admits, Table.fitsBounds, Table.rowBytes, Table.keyOf, hcols, hkey, hidx,
      Column.admits, Value.hasTy, Value.wireBytes, Value.indexBytes, Table.indexBytes,
      Table.rowBytes_max, Table.indexBytes_max, line.property.2.2]
    omega
  simp [TableRef.insertOp, SqlOp.valid, htab, hrow, hadm]

private theorem scanKeysetOp_valid (cursor : Int64) (limit : Nat) :
    (ChatDb.linesRef.scanKeysetOp .true_ lines.col.id.asc
      (some (KeysetCursor.of1 lines.col.id cursor .asc)) (min limit shown_max)).sql.valid = true := by
  have htab : ChatDb.linesRef.table.valid = true := by decide
  have hcols : ChatDb.linesRef.table.columns =
      [{ name := "id", ty := .int }, { name := "body", ty := .text }] := by decide
  have hlim : min limit shown_max ≤ Scan.limit_max := by
    have := Nat.min_le_right limit shown_max
    simp only [shown_max, Scan.limit_max] at this ⊢; omega
  simp [TableRef.scanKeysetOp, SqlOp.valid, RichScan.valid, htab, hcols, hlim,
    KeysetCursor.of1, WhereClause.true_, SqlWhere.valid, SqlWhere.values,
    ColOf.asc, lines.col.id, ColOf.of, Column.admits, Value.hasTy,
    Value.wireBytes, Table.rowBytes_max]

/-- Every `Op` (`recent`, `after`, `say`) is SQL-sound under `ChatDb.linesRef.Represents`. -/
theorem op_sql_sound {R : Type} (op : Op R) :
    (cmdHandler.run op).AllSqlSound ChatDb.linesRef.Represents := by
  cases op with
  | recent =>
    apply DbM.allSqlSound_liftQuery
    unfold recentLines
    refine DbM.allSqlSound_bind
      ⟨ChatDb.linesRef.scanWhere_sql_sound .true_ lines.col.id.desc shown_max (by decide),
        fun _ => trivial⟩ ?_
    intro _
    exact DbM.allSqlSound_pure _
  | after cursor limit =>
    apply DbM.allSqlSound_liftQuery
    unfold linesAfter
    exact ⟨ChatDb.linesRef.scanKeyset_sql_sound .true_ lines.col.id.asc
      (some (KeysetCursor.of1 lines.col.id cursor .asc)) (min limit shown_max)
      (scanKeysetOp_valid cursor limit),
      fun _ => trivial⟩
  | say line =>
    unfold cmdHandler sayLine
    refine DbM.allSqlSound_bind
      ⟨ChatDb.linesRef.scanWhere_sql_sound .true_ lines.col.id.desc 1 (by decide),
        fun _ => trivial⟩ fun latest => ?_
    refine DbM.allSqlSound_bind
      ⟨(ChatDb.linesRef.insert_sql_sound _ (insertOp_valid _ line)).toSqlSound, fun _ => trivial⟩ fun ok => ?_
    split
    · exact DbM.allSqlSound_pure _
    · exact DbM.allSqlSound_abort _

/-- **Every stored line stays valid across all runs**: in EVERY raw SQL database state reachable
by `DbM.Store.sqlSpec` across arbitrary concurrency, retries, typed aborts, lost `COMMIT`s, and
crashes/restarts, every line in `lines` fits within `line_max` bytes with no line break. -/
theorem valid_always :
    (DbM.Store.sqlSpec cmdHandler (Db.Db.empty ChatDb.schema)).Invariant
      (fun w => ∃ db : ChatDb, ChatDb.linesRef.Represents db w.db ∧ ValidDb db) :=
  DbM.Store.invariant_sql first_keeps.2 first_keeps.1
    (fun op => preserves op)
    (fun op => op_sql_sound op)

end Chat
