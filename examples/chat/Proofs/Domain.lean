import Lanes.Proofs
import Chat.Web

/-! Every command of the room keeps its lines valid, in every database the store may hold, and a line said is stored. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

theorem preserves {R : Type} (cmd : Cmd R) : DbM.Preserves (cmdHandler.run cmd) ValidDb := by
  cases cmd with
  | say line =>
    intro m db hinv
    unfold cmdHandler sayLine
    db_wp
    intro _
    unfold ValidDb
    rw [TableMap.every_iff_get]
    intro k l hget
    generalize nextLineId ((ChatDb.linesRef.scanWhereOp WhereClause.true_ lines.col.id.desc 1).eval db) = nextId at hget
    simp only [ChatDb.linesRef_getMap, ChatDb.linesRef_setMap, ChatDb.linesRef_codec,
      ChatDb.linesCodec, lines.keyOf_eq, TableMap.get_insert_snd] at hget
    cases hcon : db.lines.contains nextId
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte] at hget
      cases hkeq : (k == nextId)
      · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hget
        exact TableMap.get_of_every hinv hget
      · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact line.property
    · simp only [hcon, ↓reduceIte] at hget
      exact TableMap.get_of_every hinv hget

/-- **A line said is stored.** When `sayLine line` commits with `row`, the database it leaves
holds `row` at `row.id`. -/
theorem say_visible (line : Line) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : ChatDb} {row : ChatLine} {i' : Nat}
    (h : (sayLine line).run m ids i db = .ok (row, db', i')) :
    db'.lines.get row.id = some row := by
  have hwp : (sayLine line).wp (fun r d => d.lines.get r.id = some r) m db := by
    unfold sayLine
    db_wp
    intro hok
    generalize nextLineId ((ChatDb.linesRef.scanWhereOp WhereClause.true_ lines.col.id.desc 1).eval db) = nextId at hok ⊢
    simp only [ChatDb.linesRef_getMap, ChatDb.linesRef_setMap, ChatDb.linesRef_codec,
      ChatDb.linesCodec, lines.keyOf_eq, TableMap.insert] at hok ⊢
    by_cases hcon : db.lines.contains nextId = true <;> simp [hcon, TableMap.get_upsert] at hok ⊢
  exact DbM.wp_sound _ _ _ _ hwp ids i row db' i' h

theorem first_keeps : ValidDb ChatDb.empty := TableMap.every_empty _

/-- **Every stored line is valid in SQL.** In every database `DbM.Semantics.sqlSpec` reaches running
every transaction the room writes with (`spec`) as SQL, with retries, aborts, commits not answered and crashes, the tables
hold a `ChatDb` whose lines are all valid. -/
theorem valid_always :
    (DbM.Semantics.sqlSpec spec.alphabet (Db.Sql.State.empty ChatDb.schema)).Invariant
      (fun w => ∃ db : ChatDb, DbState.Stores w.db db ∧ ValidDb db) :=
  App.Spec.invariant_sql ChatDb.stores_empty first_keeps (.of_commands rfl rfl fun op => preserves op)

end Chat
