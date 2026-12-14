import Lanes.Proofs
import Chat.Domain
import Chat.Migrations

/-! The theorems of the room's store: every command keeps the room `Valid`, a line said is stored
above every other, a line is said while an id is left, and migration `0002` keeps every line
valid. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

/-- A line stored under its own id in a room below `config.kept` keeps it `Valid`. -/
theorem valid_upsert {config : Config} {lines : TableMap LineId ChatLine}
    (hvalid : lines.Every fun l => ValidText l.body) (hkeyed : lines.EveryEntry fun id l => l.id = id)
    (hsize : lines.size < config.kept.val) (id : LineId) (line : Line) :
    Valid config { lines := lines.upsert id { id, body := line.val } } := by
  refine ⟨TableMap.every_upsert hvalid line.property, ?_, ?_⟩
  · rw [TableMap.everyEntry_iff_get] at hkeyed ⊢
    intro k l hget
    rw [TableMap.get_upsert] at hget
    split at hget
    · next heq => cases hget; exact (eq_of_beq heq).symm
    · exact hkeyed k l hget
  · show (lines.upsert id _).size ≤ config.kept.val
    have := TableMap.size_upsert_le lines id { id, body := line.val }
    omega

/-- Every command keeps every stored line valid text under its own id, and the room within
`config.kept` lines. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Valid config) := by
  intro _ cmd m db hinv
  cases cmd <;> unfold cmdHandler
  -- A command that reads and writes nothing keeps the room as it found it.
  all_goals try (db_wp; exact hinv)
  obtain ⟨hvalid, hkeyed, hsize⟩ := hinv
  have hcount : db.lines.countWhere (WhereClause.true_ (t := ChatDb.linesCodec)).eval =
      db.lines.size :=
    TableMap.countWhere_true _
  case say line =>
    unfold sayLine
    db_wp
    generalize nextLineId _ = nid
    cases nid with
    | none => db_wp
    | some id =>
      db_wp
      split
      · next oldest _ hscan =>
        db_wp
        refine ⟨fun _ => ?_, fun hlt => valid_upsert hvalid hkeyed (by omega) id line⟩
        obtain ⟨⟨k, hget⟩, _⟩ := TableMap.mem_scanInOrder (hscan ▸ List.mem_cons_self ..)
        have hk : oldest.id = k := (TableMap.everyEntry_iff_get _ _).mp hkeyed k oldest hget
        subst hk
        have hlt := TableMap.size_delete_lt
          ((TableMap.contains_iff_exists_get _ _).mpr ⟨oldest, hget⟩)
        refine valid_upsert (TableMap.every_delete hvalid _) ?_ (by show (db.lines.delete _).size < config.kept.val; omega) id line
        rw [TableMap.everyEntry_iff_get] at hkeyed ⊢
        intro k l hget'
        rw [TableMap.get_delete] at hget'
        split at hget'
        · cases hget'
        · exact hkeyed k l hget'
      · next hnone =>
        db_wp
        refine ⟨fun hge => ?_, fun hlt => valid_upsert hvalid hkeyed (by omega) id line⟩
        have hlen := TableMap.length_scanInOrder db.lines
          (WhereClause.true_ (t := ChatDb.linesCodec)).eval lines.col.id.asc.before 1
        cases hs : db.lines.scanInOrder WhereClause.true_.eval lines.col.id.asc.before 1 with
        | nil =>
          rw [hs, hcount] at hlen
          rw [hcount] at hge
          have := config.kept.property.1
          simp at hlen
          omega
        | cons oldest tail => exact (hnone oldest tail hs).elim

/-- The scan by `id` descending puts a line before another when its id is not smaller. -/
theorem desc_before (a b : ChatLine) :
    lines.col.id.desc.before a b = decide (b.id.val.toInt ≤ a.id.val.toInt) := by
  simp only [OrderBy.before]
  show ((flipOrder (Sql.Value.compare (.int a.id.val) (.int b.id.val))).then
    (Sql.compareRows [.int a.id.val] [.int b.id.val]) != .gt) = _
  simp only [Sql.compareRows, Sql.Value.compare]
  rcases Int.lt_trichotomy a.id.val.toInt b.id.val.toInt with h | h | h
  · have hc : compare a.id.val.toInt b.id.val.toInt = .lt := by
      simp [compare, compareOfLessAndEq, h]
    simp [hc, flipOrder, Int.not_le.mpr h]
  · simp [h, flipOrder]
  · have hc : compare a.id.val.toInt b.id.val.toInt = .gt := by
      simp [compare, compareOfLessAndEq, Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h]
    simp [hc, flipOrder, Int.le_of_lt h]

/-- The latest line, the first the scan by `id` descending returns, has the greatest id. -/
theorem latest_greatest {db : ChatDb} {last : ChatLine} {rest : List ChatLine}
    (hscan : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1 = last :: rest)
    {k : LineId} {l : ChatLine} (hget : db.lines.get k = some l) :
    l.id.val.toInt ≤ last.id.val.toInt := by
  have h := TableMap.scanInOrder_head_before (cmp := lines.col.id.desc.before)
    (fun a b c hab hbc => by simp only [desc_before, decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [desc_before]; by_cases a.id.val.toInt ≤ b.id.val.toInt <;> simp <;> omega)
    hscan hget rfl
  simpa [desc_before] using h

/-- The id after a line's is one more, as integers: it does not wrap around. -/
theorem nextLineId_some {last : ChatLine} {id : LineId} (h : nextLineId (some last) = some id) :
    id.val.toInt = last.id.val.toInt + 1 := by
  simp only [nextLineId] at h
  by_cases hlt : last.id.val < Int64.maxValue
  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact Int64.toInt_add_one_of_lt hlt
  · simp [hlt] at h

/-- **A line said is stored above every other.** When `sayLine line` commits with `row`, the
database it leaves holds `row` at its id, and every other line in it has a smaller id. -/
theorem say_above (config : Config) (line : Line) (m : Moment) (db : ChatDb) :
    (sayLine config line).wp (fun r db' => db'.lines.get r.id = some r ∧
      ∀ k l, db'.lines.get k = some l → k ≠ r.id → l.id.val.toInt < r.id.val.toInt) m db := by
  have hbelow : ∀ id, nextLineId (db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1).head? = some id →
      ∀ k l, db.lines.get k = some l → l.id.val.toInt < id.val.toInt := by
    intro id hid k l hget
    cases hs : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.desc.before 1 with
    | nil => exact absurd hs (TableMap.scanInOrder_ne_nil hget rfl _ (by decide))
    | cons last rest =>
      rw [hs] at hid
      have := nextLineId_some hid
      have := latest_greatest hs hget
      omega
  have hpost : ∀ (id : LineId) (lines' : TableMap LineId ChatLine),
      (∀ k l, lines'.get k = some l → db.lines.get k = some l) →
      (∀ k l, db.lines.get k = some l → l.id.val.toInt < id.val.toInt) →
      (lines'.upsert id { id, body := line.val }).get id = some { id, body := line.val } ∧
      ∀ k l, (lines'.upsert id { id, body := line.val }).get k = some l → k ≠ id →
        l.id.val.toInt < id.val.toInt := by
    intro id lines' hsub hlt
    refine ⟨by simp, fun k l hget hne => hlt k l (hsub k l ?_)⟩
    have hne' : (k == id) = false := beq_eq_false_iff_ne.mpr hne
    simpa only [TableMap.get_upsert, hne', Bool.false_eq_true, ↓reduceIte] using hget
  unfold sayLine
  db_wp
  generalize hn : nextLineId _ = nid
  cases nid with
  | none => db_wp
  | some id =>
    have hb := hbelow id hn
    db_wp
    split
    · refine ⟨fun _ => hpost id _ (fun k l h => ?_) hb, fun _ => hpost id _ (fun _ _ h => h) hb⟩
      simp at h
      exact h.2
    · exact ⟨fun _ => hpost id _ (fun _ _ h => h) hb, fun _ => hpost id _ (fun _ _ h => h) hb⟩

/-- The scan by `id` ascending puts a line before another when its id is not larger. -/
theorem asc_before (a b : ChatLine) :
    lines.col.id.asc.before a b = decide (a.id.val.toInt ≤ b.id.val.toInt) := by
  simp only [OrderBy.before]
  show ((Sql.Value.compare (.int a.id.val) (.int b.id.val)).then
    (Sql.compareRows [.int a.id.val] [.int b.id.val]) != .gt) = _
  simp only [Sql.compareRows, Sql.Value.compare]
  rcases Int.lt_trichotomy a.id.val.toInt b.id.val.toInt with h | h | h
  · have hc : compare a.id.val.toInt b.id.val.toInt = .lt := by
      simp [compare, compareOfLessAndEq, h]
    simp [hc, Int.le_of_lt h]
  · simp [h]
  · have hc : compare a.id.val.toInt b.id.val.toInt = .gt := by
      simp [compare, compareOfLessAndEq, Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h]
    simp [hc, Int.not_le.mpr h]

/-- The oldest line, the first the scan by `id` ascending returns, has the least id. -/
theorem oldest_least {db : ChatDb} {oldest : ChatLine} {rest : List ChatLine}
    (hscan : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
      lines.col.id.asc.before 1 = oldest :: rest)
    {k : LineId} {l : ChatLine} (hget : db.lines.get k = some l) :
    oldest.id.val.toInt ≤ l.id.val.toInt := by
  have h := TableMap.scanInOrder_head_before (cmp := lines.col.id.asc.before)
    (fun a b c hab hbc => by simp only [asc_before, decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [asc_before]; by_cases a.id.val.toInt ≤ b.id.val.toInt <;> simp <;> omega)
    hscan hget rfl
  simpa [asc_before] using h

/-- What a say leaves of every other line: its row as it was, or, when the room held
`config.kept` lines, nothing at the oldest line, whose id is the least of the lines stored. -/
def KeepsOthers (config : Config) (db db' : ChatDb) (id k : LineId) : Prop :=
  k ≠ id → db'.lines.get k = db.lines.get k ∨
    (db'.lines.get k = none ∧ config.kept.val ≤ db.lines.size ∧
      ∃ l, db.lines.get k = some l ∧ ∀ k' l', db.lines.get k' = some l' → l.id.val.toInt ≤ l'.id.val.toInt)

/-- A say in a room that held `config.kept` lines deletes the oldest: a line stored at `k`, whose
id is the least of the lines stored, is not in the room it leaves. -/
def DeletesOldest (config : Config) (db db' : ChatDb) : Prop :=
  config.kept.val ≤ db.lines.size → ∃ k l, db.lines.get k = some l ∧
    (∀ k' l', db.lines.get k' = some l' → l.id.val.toInt ≤ l'.id.val.toInt) ∧ db'.lines.get k = none

/-- **A line is said while an id is left.** In a `Valid` room whose latest line is below the
greatest `Int64`, or that has none, `sayLine line` commits, answers the line with the id after the
latest's and `line`'s text, and stores it at that id. When the room held `config.kept` lines, the
oldest is deleted; every other line keeps its row. -/
theorem say_commits (config : Config) (line : Line) {m : Moment} {db : ChatDb} {id : LineId}
    (hinv : Valid config db) (hid : nextLineId ((ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db).head?
      = some id) :
    (sayLine config line).wpTotal (fun r db' => r = { id, body := line.val } ∧
      db'.lines.get id = some r ∧ (∀ k, KeepsOthers config db db' id k) ∧
      DeletesOldest config db db') m db := by
  have hscan : (ChatDb.linesRef.scanWhereOp .true_ lines.col.id.desc 1).eval db =
      db.lines.scanInOrder WhereClause.true_.eval lines.col.id.desc.before 1 := rfl
  have hcount : db.lines.countWhere (WhereClause.true_ (t := ChatDb.linesCodec)).eval =
      db.lines.size := TableMap.countWhere_true _
  have hpos := config.kept.property.1
  rw [hscan] at hid
  unfold sayLine
  db_wp
  rw [hid]
  db_wp
  split
  · next oldest _ hasc =>
    db_wp
    obtain ⟨⟨k₀, hget₀⟩, _⟩ := TableMap.mem_scanInOrder (hasc ▸ List.mem_cons_self ..)
    have hk₀ : oldest.id = k₀ := (TableMap.everyEntry_iff_get _ _).mp hinv.2.1 k₀ oldest hget₀
    subst hk₀
    -- The new id is above every stored one, so it is not the oldest's.
    have hne₀ : (oldest.id == id) = false := by
      refine beq_eq_false_iff_ne.mpr fun heq => ?_
      cases hs : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
          lines.col.id.desc.before 1 with
      | nil => exact absurd hs (TableMap.scanInOrder_ne_nil hget₀ rfl _ (by decide))
      | cons last rest =>
        rw [hs] at hid
        have h1 := nextLineId_some hid
        have h2 := latest_greatest hs hget₀
        rw [heq] at h2
        omega
    have hgone : ((db.lines.deleteReturning oldest.id).snd.upsert id { id, body := line.val }).get
        oldest.id = none := by
      simp only [TableMap.get_upsert, hne₀, Bool.false_eq_true, ↓reduceIte]
      exact (TableMap.get_deleteReturning_snd _ _ _).trans (by simp)
    refine ⟨fun hge => ⟨by simp, fun k hk => ?_, fun _ => ⟨oldest.id, oldest, hget₀,
        fun _ _ h => oldest_least hasc h, hgone⟩⟩,
      fun hlt => ⟨by simp, fun k hk => .inl ?_, fun hge => absurd (hcount ▸ hge) hlt⟩⟩
    · have hne : (k == id) = false := beq_eq_false_iff_ne.mpr hk
      by_cases hko : k = oldest.id
      · subst hko
        exact .inr ⟨hgone, by omega, ⟨oldest, hget₀, fun _ _ h => oldest_least hasc h⟩⟩
      · refine .inl ?_
        have hko' : (k == oldest.id) = false := beq_eq_false_iff_ne.mpr hko
        simp only [TableMap.get_upsert, hne, Bool.false_eq_true, ↓reduceIte]
        exact (TableMap.get_deleteReturning_snd _ _ _).trans (by simp [hko'])
    · have hne : (k == id) = false := beq_eq_false_iff_ne.mpr hk
      simp only [TableMap.get_upsert, hne, Bool.false_eq_true, ↓reduceIte]
  · next hnone =>
    db_wp
    -- No oldest line: the room is empty, so it does not hold `config.kept`.
    have hempty : ¬ config.kept.val ≤ db.lines.size := by
      intro hge
      have hlen := TableMap.length_scanInOrder db.lines
        (WhereClause.true_ (t := ChatDb.linesCodec)).eval lines.col.id.asc.before 1
      cases hs : db.lines.scanInOrder (WhereClause.true_ (t := ChatDb.linesCodec)).eval
          lines.col.id.asc.before 1 with
      | nil =>
        rw [hs, hcount] at hlen
        simp at hlen
        omega
      | cons o t => exact hnone o t hs
    refine ⟨fun _ => ⟨by simp, fun k hk => .inl ?_, fun h => absurd h hempty⟩,
      fun _ => ⟨by simp, fun k hk => .inl ?_, fun h => absurd h hempty⟩⟩
    all_goals
      have hne : (k == id) = false := beq_eq_false_iff_ne.mpr hk
      simp only [TableMap.get_upsert, hne, Bool.false_eq_true, ↓reduceIte]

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
