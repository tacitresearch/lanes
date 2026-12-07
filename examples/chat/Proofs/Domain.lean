import Lanes.Proofs
import Chat.Web

/-!
Theorems for `Chat`. Nothing executable imports this file: `lake test` builds `Proofs.Axioms`
with warnings as errors so any `sorry` or non-standard axiom fails the run.

- `preserves`: every `Op` (`recent`, `after`, `say`) keeps every stored line within `line_max`
  bytes with no line break (`ValidDb`).
- `say_visible`: immediate read-your-writes — when `sayLine line` commits with `row`, `row` is
  immediately stored at `row.id` in the resulting `ChatDb`.
- `first_keeps`: the empty `ChatDb` satisfies `ValidDb`.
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

/-- The empty `ChatDb` satisfies `ValidDb`. -/
theorem first_keeps : ValidDb ChatDb.empty := fun k l h => by
  simp [ChatDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h

/-- **Every stored line stays valid across all runs**: in EVERY raw SQL database state reachable
by `DbM.Store.sqlSpec` across arbitrary concurrency, retries, typed aborts, lost `COMMIT`s, and
crashes/restarts, every line in `lines` fits within `line_max` bytes with no line break. -/
theorem valid_always :
    (DbM.Store.sqlSpec cmdHandler (Db.Db.empty ChatDb.schema)).Invariant
      (fun w => ∃ db : ChatDb, Tables.Rep db w.db ∧ ValidDb db) :=
  DbM.Store.invariant_sql ChatDb.rep_empty first_keeps (fun op => preserves op)

end Chat
