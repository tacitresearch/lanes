import Lanes.Proofs
import Chat.Migrations
import Chat.Web

/-! Every command of the room keeps its lines valid, in every database the store may hold, a line said is stored, and saying one commits when its id is free. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

/-- Every command keeps every stored line valid. -/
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
    generalize nextLineId (db.lines.scanInOrder WhereClause.true_.eval
      lines.col.id.desc.before 1) = nextId at hget
    simp only [TableMap.get_insert_snd] at hget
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
    generalize nextLineId (db.lines.scanInOrder WhereClause.true_.eval
      lines.col.id.desc.before 1) = nextId at hok ⊢
    simp only [TableMap.insert] at hok ⊢
    by_cases hcon : db.lines.contains nextId = true <;> simp [hcon, TableMap.get_upsert] at hok ⊢
  exact DbM.wp_sound _ _ _ _ hwp ids i row db' i' h

/-- **A line is said when its id is free.** When no stored line has the id `sayLine` picks, it
commits, answers the row with that id and `line`'s text, stores it, and leaves every other line as
it was. -/
theorem say_commits (line : Line) {m : Moment} {db : ChatDb}
    (hfree : db.lines.contains
      (nextLineId ((ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db)) = false) :
    (sayLine line).wpTotal (fun r db' =>
      r = { id := nextLineId ((ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db),
            body := line.val } ∧
      db'.lines.get r.id = some r ∧
      ∀ k, k ≠ r.id → db'.lines.get k = db.lines.get k) m db := by
  have hscan : (ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db =
      db.lines.scanInOrder WhereClause.true_.eval lines.col.id.desc.before 1 := rfl
  unfold sayLine
  db_wp
  simp only [hscan, TableMap.insert] at hfree ⊢
  simp +contextual [hfree, TableMap.get_upsert]

/-- **A line parsed is the text given, and not empty.** `Line.parse` answers a line only for a
text that is not empty, and the line is that text. -/
theorem parse_ok {text : String} {line : Line} (h : Line.parse text = .ok line) :
    line.val = text ∧ text.isEmpty = false := by
  unfold Line.parse at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals simp_all

/-- **The id picked is one above the latest line's.** Unless the latest line has the last id of
`Int64`, the next id is its id plus one as integers: it does not wrap, and is not the latest's. -/
theorem nextLineId_above (last : ChatLine) (rest : List ChatLine) {bound : Int64}
    (hlt : last.id < bound) : (nextLineId (last :: rest)).toInt = last.id.toInt + 1 :=
  Int64.toInt_add_one_of_lt hlt

/-- The empty database, which the room starts from, has every line valid. -/
theorem first_keeps : ValidDb ChatDb.empty := TableMap.every_empty _

/-- **Every stored line is valid in SQL.** In every database `DbM.Semantics.sqlSpec` reaches running
every transaction the room writes with (`writes`) as SQL, with retries, aborts, commits not answered and crashes, the tables
hold a `ChatDb` whose lines are all valid. -/
theorem valid_always : writes.Always ValidDb :=
  App.Writes.always ChatDb.stores_empty first_keeps (.of_commands rfl rfl fun op => preserves op)

/-- Day-1 SQL rows in `lines`: two columns, valid body text. -/
def ValidV1Sql (db : Db.Sql.State) : Prop :=
  ∀ r ∈ db.rows "lines", r.length = 2 ∧ ∃ s, r[1]? = some (.text s) ∧ ValidText s

/-- Day-2 SQL rows in `lines`: three columns, valid body text, and `"general"` channel. -/
def ValidV2Sql (db : Db.Sql.State) : Prop :=
  ∀ r ∈ db.rows "lines",
    r.length = 3 ∧ (∃ s, r[1]? = some (.text s) ∧ ValidText s) ∧ r[2]? = some (.text "general")

/-- **Day-2 migration preserves valid lines.** Adding `channel` defaulted to `"general"` keeps
every existing valid line body intact and populates the new column. It speaks of the raw rows of
`lines` before and after the migration only: it is not composed with `valid_always`, which starts
from the empty database, so a database upgraded from Day 1 has no end-to-end theorem. Composing
them (`App.Writes.invariant_sql_after_migration`) needs the Day-1 tables as a typed schema with
their `App.Writes`, which chat no longer keeps. -/
theorem migration_0002_keeps : migration0002.Keeps ValidV1Sql ValidV2Sql := by
  intro db hb r hr
  rw [show "lines" = linesV1.name from rfl, migration0002, Migration.rows_addColumn] at hr
  obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hlen, s, hbody, hvalid⟩ := hb r0 h0
  refine ⟨by simp [hlen], ⟨s, ?_, hvalid⟩, ?_⟩
  · rw [List.getElem?_append_left (by omega)]
    exact hbody
  · rw [List.getElem?_append_right (by omega), hlen]
    rfl

/-- No two routes answer one request or share a name, and the sub-router's name is its own: what a
server checks before it starts, proved, so a route or a sub-router copied under a name already
there does not build. -/
theorem router_routesDisjoint (origin : String) : (Web.router origin).routesDisjoint = true := rfl

end Chat
