import Lanes.Proofs
import Chat.Domain
import Chat.Migrations

/-! The theorems of the room's store: every command keeps the room `Valid`, a line said is stored
above every other, a line is said while an id is left, and migration `0002` keeps every line
valid. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

/-- The cutoff `id - config.kept` does not wrap around in `Int64`. -/
private theorem cutoff_toInt (config : Config) (id : LineId) :
    (id.val - Int64.ofNat config.kept.val).toInt = id.val.toInt - config.kept.val := by
  have hpos := Int64.lt_iff_toInt_lt.mp id.property
  have hhi := Int64.toInt_lt id.val
  have hk := config.kept.property
  simp only [Int64.toInt_zero] at hpos
  rw [Int64.toInt_sub, Int64.toInt_ofNat_of_lt (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The latest line, the first the scan by `id` descending returns, has the greatest id. -/
theorem latest_greatest {db : ChatDb} {last : ChatLine} {rest : List ChatLine}
    (hscan : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1 = last :: rest)
    {k : LineId} {l : ChatLine} (hget : db.lines.get k = some l) :
    l.id.val.toInt ≤ last.id.val.toInt := by
  exact (Sql.Value.compare_int_ne_lt last.id.val l.id.val).mp
    (Column.desc_before _ (lines.col.id.desc.scanInOrder_head hscan hget rfl))

/-- The id after a line's is one more, as integers: it does not wrap around. -/
theorem nextLineId_some {last : ChatLine} {id : LineId} (h : nextLineId (some last) = some id) :
    id.val.toInt = last.id.val.toInt + 1 := by
  simp only [nextLineId] at h
  by_cases hlt : last.id.val < Int64.maxValue
  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact Int64.toInt_add_one_of_lt hlt
  · simp [hlt] at h

/-- Every line already in `db` has an id strictly below `nextLineId` of the latest line. -/
private theorem below_nextLineId {db : ChatDb} {id : LineId}
    (hid : nextLineId (db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1).head? = some id)
    {k : LineId} {l : ChatLine} (hget : db.lines.get k = some l) :
    l.id.val.toInt < id.val.toInt := by
  cases hs : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
    lines.col.id.desc.before 1 with
  | nil => exact absurd hs (TableMap.scanInOrder_ne_nil hget rfl _ (by decide))
  | cons last rest =>
    rw [hs] at hid
    have := nextLineId_some hid
    have := latest_greatest hs hget
    omega

/-- After pruning `id ≤ new - config.kept` and upserting `new`, every key lies in
`(new - config.kept, new]`, so the room holds at most `config.kept` lines. -/
private theorem size_after_prune_upsert {config : Config} {db : ChatDb} {id : LineId}
    (hkeyed : db.lines.EveryEntry fun k l => l.id = k)
    (hbelow : ∀ k l, db.lines.get k = some l → l.id.val.toInt < id.val.toInt)
    (row : ChatLine) :
    ((db.lines.deleteWhere (lines.col.id.le (id.val - Int64.ofNat config.kept.val)).eval).2.upsert
      id row).size ≤ config.kept.val := by
  apply TableMap.size_le_of_int64_window _ (id.val.toInt - config.kept.val + 1) config.kept.val
  intro kv hkv
  have hget : ((db.lines.deleteWhere (lines.col.id.le (id.val - Int64.ofNat config.kept.val)).eval).2.upsert
      id row).get kv.1 = some kv.2 := (TableMap.get_some_iff_mem _ _ _).mpr hkv
  rw [TableMap.get_upsert] at hget
  split at hget
  · next heq =>
    have hkeq : kv.1 = id := eq_of_beq heq
    subst hkeq
    have := config.kept.property.1
    simp only [Int64Scalar.toInt64_subtype, Int64Scalar.toInt64_int64]
    omega
  · obtain ⟨hget0, hnotdel⟩ := TableMap.get_deleteWhere_mem hget
    have hkid : kv.2.id = kv.1 := (TableMap.everyEntry_iff_get _ _).mp hkeyed kv.1 kv.2 hget0
    have hlt := hbelow kv.1 kv.2 hget0
    have hle : (lines.col.id.le (id.val - Int64.ofNat config.kept.val)).eval kv.2 =
        decide (kv.2.id.val ≤ id.val - Int64.ofNat config.kept.val) := rfl
    rw [hle, decide_eq_false_iff_not, Int64.le_iff_toInt_le, cutoff_toInt] at hnotdel
    rw [hkid] at hlt hnotdel
    simp only [Int64Scalar.toInt64_subtype, Int64Scalar.toInt64_int64]
    omega

/-- **A say shrinks an over-bound room back to `config.kept`.** In any keyed room (even one
holding more than `config.kept` lines after `CHAT_LINES_KEPT` was lowered), when `sayLine`
commits, the room it leaves holds at most `config.kept` lines. -/
theorem say_shrinks (config : Config) (line : Line) (m : Moment) (db : ChatDb)
    (hkeyed : db.lines.EveryEntry fun id l => l.id = id) :
    (sayLine config line).wp (fun _ db' => db'.lines.size ≤ config.kept.val) m db := by
  unfold sayLine
  db_wp
  generalize hn : nextLineId _ = nid
  cases nid with
  | none => db_wp
  | some id =>
    db_wp
    exact size_after_prune_upsert hkeyed (fun _ _ h => below_nextLineId hn h) _

/-- Every command keeps every stored line valid text under its own id, and the room within
`config.kept` lines. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Valid config) := by
  intro _ cmd m db hinv
  cases cmd <;> unfold cmdHandler
  -- A command that reads and writes nothing keeps the room as it found it.
  all_goals try (db_wp; exact hinv)
  case say line =>
    obtain ⟨hvalid, hkeyed, _⟩ := hinv
    unfold sayLine
    db_wp
    generalize hn : nextLineId _ = nid
    cases nid with
    | none => db_wp
    | some id =>
      db_wp
      refine ⟨?_, ?_, size_after_prune_upsert hkeyed (fun _ _ h => below_nextLineId hn h) _⟩
      · refine TableMap.every_upsert (TableMap.every_of_get fun k l h => ?_) line.property
        exact TableMap.get_of_every hvalid (TableMap.get_deleteWhere_mem h).1
      · rw [TableMap.everyEntry_iff_get] at hkeyed ⊢
        intro k l hget
        rw [TableMap.get_upsert] at hget
        split at hget
        · next heq => cases hget; exact (eq_of_beq heq).symm
        · exact hkeyed k l (TableMap.get_deleteWhere_mem hget).1

/-- **A line said is stored above every other.** When `sayLine line` commits with `row`, the
database it leaves holds `row` at its id, and every other line in it has a smaller id. -/
theorem say_above (config : Config) (line : Line) (m : Moment) (db : ChatDb) :
    (sayLine config line).wp (fun r db' => db'.lines.get r.id = some r ∧
      ∀ k l, db'.lines.get k = some l → k ≠ r.id → l.id.val.toInt < r.id.val.toInt) m db := by
  unfold sayLine
  db_wp
  generalize hn : nextLineId _ = nid
  cases nid with
  | none => db_wp
  | some id =>
    db_wp
    refine ⟨by simp, fun k l hget hne => ?_⟩
    have hne' : (k == id) = false := beq_eq_false_iff_ne.mpr hne
    simp only [TableMap.get_upsert, hne', Bool.false_eq_true, ↓reduceIte] at hget
    exact below_nextLineId hn (TableMap.get_deleteWhere_mem hget).1

/-- What a say leaves of every other line: every line with `id ≤ new - config.kept` is deleted,
and every line above `new - config.kept` keeps its row as it was. -/
def KeptWindow (config : Config) (db db' : ChatDb) (id k : LineId) : Prop :=
  k ≠ id →
    if k.val.toInt ≤ id.val.toInt - config.kept.val then db'.lines.get k = none
    else db'.lines.get k = db.lines.get k

/-- An empty room, or one whose every stored line has id below `Int64.maxValue`, always has a
next line id. -/
theorem nextLineId_some_of_empty_or_lt_max {db : ChatDb}
    (hroom : ∀ k l, db.lines.get k = some l → l.id.val < Int64.maxValue) :
    ∃ id, nextLineId ((ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db).head? =
      some id := by
  have hscan : (ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db =
      db.lines.scanInOrder WhereClause.true_.eval lines.col.id.desc.before 1 := rfl
  rw [hscan]
  cases hs : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1 with
  | nil => exact ⟨⟨1, by decide⟩, rfl⟩
  | cons last rest =>
    obtain ⟨⟨k, hget⟩, _⟩ := TableMap.mem_scanInOrder (hs ▸ List.mem_cons_self ..)
    have hlt : last.id.val < Int64.maxValue := hroom k last hget
    refine ⟨⟨last.id.val + 1, ?_⟩, by simp [nextLineId, hlt]⟩
    have hpos := Int64.lt_iff_toInt_lt.mp last.id.property
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_add_one_of_lt hlt]
    simp only [Int64.toInt_zero] at hpos ⊢
    omega

/-- **A line is said while an id is left.** In a `Valid` room whose every stored line is below the
greatest `Int64` (including the empty room), `sayLine line` commits, answers the line with the id
after the latest's and `line`'s text, and stores it at that id. Every line at or below
`id - config.kept` is deleted; every other line keeps its row. -/
theorem say_commits (config : Config) (line : Line) {m : Moment} {db : ChatDb}
    (hinv : Valid config db)
    (hroom : ∀ k l, db.lines.get k = some l → l.id.val < Int64.maxValue) :
    (sayLine config line).wpTotal (fun r db' =>
      nextLineId ((ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db).head? = some r.id ∧
      r = { id := r.id, body := line.val } ∧
      db'.lines.get r.id = some r ∧ ∀ k, KeptWindow config db db' r.id k) m db := by
  obtain ⟨id, hid⟩ := nextLineId_some_of_empty_or_lt_max hroom
  have hscan : (ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db =
      db.lines.scanInOrder WhereClause.true_.eval lines.col.id.desc.before 1 := rfl
  have hid' := hid
  rw [hscan] at hid'
  unfold sayLine
  db_wp
  rw [hid']
  db_wp
  refine ⟨hid, by simp, fun k hk => ?_⟩
  have hne : (k == id) = false := beq_eq_false_iff_ne.mpr hk
  simp only [TableMap.get_upsert, hne, Bool.false_eq_true, ↓reduceIte, TableMap.get_deleteWhere_snd]
  cases hget : db.lines.get k with
  | none => split <;> rfl
  | some v =>
    have hkid : v.id = k := (TableMap.everyEntry_iff_get _ _).mp hinv.2.1 k v hget
    have hle : (lines.col.id.le (id.val - Int64.ofNat config.kept.val)).eval v =
        decide (v.id.val ≤ id.val - Int64.ofNat config.kept.val) := rfl
    simp only [Option.bind_some, hle, hkid, decide_eq_true_eq, Int64.le_iff_toInt_le, cutoff_toInt]
    split <;> simp_all

/-- **A room with no id left refuses a line.** When the latest line has the greatest `Int64`,
`sayLine` aborts with `full` and commits nothing: an id past it would wrap. -/
theorem say_refused_full (config : Config) (line : Line) {m : Moment} {db : ChatDb}
    {last : ChatLine} {rest : List ChatLine}
    (hscan : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1 = last :: rest)
    (hmax : last.id.val = Int64.maxValue) :
    (sayLine config line).wpResult (fun _ _ => False) (· = .full) m db := by
  unfold sayLine
  db_wp
  simp [hscan, nextLineId, hmax]

/-- **A line parsed is the text given, and not empty.** -/
theorem parse_ok {text : String} {line : Line} (h : Line.parse text = .ok line) :
    line.val = text ∧ text ≠ "" := by
  have hval : line.val = text := by
    unfold Line.parse at h
    repeat' split at h
    all_goals first | cases h | skip
    all_goals simp_all
  exact ⟨hval, hval ▸ line.property.1⟩

/-- The empty database, which the room starts from, is `Valid`. -/
theorem first_keeps (config : Config) : Valid config ChatDb.empty :=
  ⟨TableMap.every_empty _, (fun _ h => nomatch h), Nat.zero_le _⟩

/-- **Every stored line is valid in SQL.** In every database `DbM.Semantics.sqlSpec` reaches running
every transaction the room writes with (`writes`) as SQL, with retries, aborts, commits not
answered and crashes, the tables hold a `ChatDb` whose lines are all valid text under their own
ids, at most `config.kept` of them. -/
theorem valid_always (config : Config) : (writes config).Always (Valid config) :=
  App.Writes.always ChatDb.stores_empty (first_keeps config)
    (.of_commands rfl rfl (cmd_preserves config))

/-- Day-1 SQL rows in `lines`: two columns, valid body text. -/
def ValidV1Sql (db : Db.Sql.State) : Prop :=
  ∀ r ∈ db.rows "lines", r.length = 2 ∧ ∃ s, r[1]? = some (.text s) ∧ ValidText s

/-- Day-2 SQL rows in `lines`: three columns, valid body text, and the `general` channel. -/
def ValidV2Sql (db : Db.Sql.State) : Prop :=
  ∀ r ∈ db.rows "lines",
    r.length = 3 ∧ (∃ s, r[1]? = some (.text s) ∧ ValidText s) ∧ r[2]? = some (.text "general")

/-- **Migration `0002` keeps every line valid.** Adding `channel` keeps every stored line's text
and puts each line in the `general` channel. It speaks of the raw rows of `lines` before and after
the migration: the room keeps no Day-1 commands to run before it, so this is not composed with
`valid_always`. Composed, with a Day-1 application, it is `App.Writes.invariant_sql_after_migration`,
as `LanesTests/Migration.lean` does for a table of notes. -/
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

end Chat
