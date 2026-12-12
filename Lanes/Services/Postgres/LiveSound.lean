/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Live
public import Lanes.Db.VersionSound
public import Lanes.Proof.Utf8

/-! # Soundness of PostgreSQL live change announcements: exact roundtrip within `changes_max`, span-preserving coarsening above it, `unread` turning into `lost`, and snapshot-safe pruning -/

@[expose] public section

namespace Lanes.Postgres.Live

open Lanes.Db Lanes.Db.Sql Lanes.Db.Live

/-- A change whose table name is non-empty and contains neither wire delimiter (`'|'` nor `';'`). -/
def Clean (c : Change) : Prop :=
  c.table ≠ "" ∧ '|' ∉ c.table.toList ∧ ';' ∉ c.table.toList

private theorem splitChar_intercalate (sep : String) (ch : Char) (hsep : sep.toList = [ch])
    (ss : List String) (h : ∀ s ∈ ss, ch ∉ s.toList) (hne : ss ≠ []) :
    splitChar (sep.intercalate ss) ch = ss := by
  unfold splitChar
  rw [String.toList_intercalate, hsep]
  have hmem : ∀ l ∈ ss.map String.toList, ch ∉ l := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    exact h s hs
  rw [List.splitOn_intercalate ch hmem (by simpa using hne), List.map_map]
  simp [Function.comp_def]

private theorem int_repr_char_ok (i : Int) {c : Char} (hc : c ∈ (toString i).toList) :
    c = '-' ∨ c.isDigit = true := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite] at hc
  split at hc
  · right
    rw [show i.toNat.repr = toString i.toNat from rfl,
      Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with h | h
    · left; simpa using h
    · right
      rw [show (-i).toNat.repr = toString (-i).toNat from rfl,
        Nat.toString_eq_ofList_toDigits, String.toList_ofList] at h
      exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

private theorem cell_no_delims (v : Option Value) :
    '|' ∉ (cell v).toList ∧ ';' ∉ (cell v).toList := by
  cases v with
  | none => decide
  | some v =>
    cases v with
    | null => decide
    | bool b => cases b <;> decide
    | int i =>
      have h : ∀ ch ∈ (cell (some (.int i))).toList, ch ≠ '|' ∧ ch ≠ ';' := by
        intro ch hch
        simp only [cell, show (s!"i{i.toInt}" : String) = "i" ++ toString i.toInt from rfl,
          String.toList_append, List.mem_append] at hch
        rcases hch with h | h
        · have : ch = 'i' := by simpa using h
          subst this; decide
        · rcases int_repr_char_ok i.toInt h with rfl | hd
          · decide
          · constructor <;> (intro heq; subst heq; simp at hd)
      exact ⟨fun hm => (h '|' hm).1 rfl, fun hm => (h ';' hm).2 rfl⟩
    | bytes b =>
      have h : ∀ ch ∈ (cell (some (.bytes b))).toList, ch ≠ '|' ∧ ch ≠ ';' := by
        intro ch hch
        simp only [cell, b64, String.toList_append, List.mem_append] at hch
        rcases hch with h | h
        · have : ch = 'b' := by simpa using h
          subst this; decide
        · have ha := Base64.allowed_of_mem_encode .rawUrl b h
          have hne : ∀ v : Fin 64, Base64.Encoding.rawUrl.alphabet.char v ≠ '|' ∧
              Base64.Encoding.rawUrl.alphabet.char v ≠ ';' := by decide
          rcases ha with ⟨v, hv⟩ | ⟨_, rfl⟩
          · exact ⟨fun heq => (hne v).1 (hv.trans heq), fun heq => (hne v).2 (hv.trans heq)⟩
          · decide
      exact ⟨fun hm => (h '|' hm).1 rfl, fun hm => (h ';' hm).2 rfl⟩
    | text t =>
      have h : ∀ ch ∈ (cell (some (.text t))).toList, ch ≠ '|' ∧ ch ≠ ';' := by
        intro ch hch
        simp only [cell, b64, String.toList_append, List.mem_append] at hch
        rcases hch with h | h
        · have : ch = 't' := by simpa using h
          subst this; decide
        · have ha := Base64.allowed_of_mem_encode .rawUrl t.toUTF8 h
          have hne : ∀ v : Fin 64, Base64.Encoding.rawUrl.alphabet.char v ≠ '|' ∧
              Base64.Encoding.rawUrl.alphabet.char v ≠ ';' := by decide
          rcases ha with ⟨v, hv⟩ | ⟨_, rfl⟩
          · exact ⟨fun heq => (hne v).1 (hv.trans heq), fun heq => (hne v).2 (hv.trans heq)⟩
          · decide
      exact ⟨fun hm => (h '|' hm).1 rfl, fun hm => (h ';' hm).2 rfl⟩

theorem cell?_cell (v : Option Value) : cell? (cell v) = some v := by
  cases v with
  | none => rfl
  | some v =>
    cases v with
    | null => rfl
    | bool b => cases b <;> rfl
    | int i =>
      have hlist : (cell (some (.int i))).toList = 'i' :: (i.toInt.repr).toList := by
        change ("i" ++ i.toInt.repr).toList = 'i' :: (i.toInt.repr).toList
        simp
      simp only [cell?, hlist, String.ofList_toList, Int.toInt?_repr, Option.map_some,
        Int64.ofInt_toInt]
    | bytes b =>
      have hlist : (cell (some (.bytes b))).toList = 'b' :: (Base64.encode .rawUrl b).toList := by
        simp [cell, b64]
      simp only [cell?, hlist, String.ofList_toList, Base64.decode_encode, Option.map_some]
    | text t =>
      have hlist : (cell (some (.text t))).toList = 't' :: (Base64.encode .rawUrl t.toUTF8).toList := by
        simp [cell, b64]
      simp only [cell?, hlist, String.ofList_toList, Base64.decode_encode,
        String.toUTF8_eq_toByteArray, fromUTF8?_toByteArray, Option.bind_eq_bind, Option.bind_some]

private theorem mapM_cell?_cell (cells : List (Option Value)) :
    (cells.map cell).mapM cell? = some cells := by
  induction cells with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, List.mapM_cons, cell?_cell, ih, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

theorem change?_change {c : Change} (hc : '|' ∉ c.table.toList) :
    change? (change c) = some c := by
  unfold change change?
  have hno : ∀ s ∈ c.table :: c.cells.map cell, '|' ∉ s.toList := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact hc
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hmem
      exact (cell_no_delims v).1
  rw [splitChar_intercalate "|" '|' rfl _ hno (by simp)]
  simp only [mapM_cell?_cell, Option.bind_eq_bind, Option.bind_some]

private theorem change_no_semi {c : Change} (hc : ';' ∉ c.table.toList) :
    ';' ∉ (change c).toList := by
  unfold change
  rw [String.toList_intercalate]
  intro hmem
  have hsep : ';' ∉ ("|" : String).toList := by decide
  have hparts : ∀ l ∈ (c.table :: c.cells.map cell).map String.toList, ';' ∉ l := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_cons.mp hs with rfl | hcell
    · exact hc
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcell
      exact (cell_no_delims v).2
  have haux : ∀ (ls : List (List Char)), (∀ l ∈ ls, ';' ∉ l) → ';' ∉ ("|".toList).intercalate ls := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simpa using hls a List.mem_cons_self
      | cons b rest' =>
        rw [List.intercalate_cons_cons]
        intro hm
        rcases List.mem_append.mp hm with ha | htail
        · rcases List.mem_append.mp ha with ha' | hs
          · exact hls a List.mem_cons_self ha'
          · exact hsep hs
        · exact ih (fun l hl => hls l (List.mem_cons_of_mem _ hl)) htail
  exact haux _ hparts hmem

private theorem change_ne_empty {c : Change} (hc : c.table ≠ "") : change c ≠ "" := by
  intro heq
  have hlen : (change c).toList = [] := by simp [heq]
  unfold change at hlen
  rw [String.toList_intercalate] at hlen
  cases hcells : c.cells with
  | nil =>
    simp only [hcells, List.map_nil, List.map_cons, List.intercalate_singleton] at hlen
    exact hc (String.ext (by simpa using hlen))
  | cons v rest =>
    simp only [hcells, List.map_cons, List.intercalate_cons_cons, List.append_eq_nil_iff] at hlen
    exact hc (String.ext (by simpa using hlen.1.1))

private theorem changes?_prefixed (body : String) :
    changes? (changesVersion ++ body) =
      ((splitChar body ';').filter (!·.isEmpty)).mapM change? := by
  have hlist : (changesVersion ++ body).toList = 'v' :: '1' :: ':' :: body.toList := by
    simp [changesVersion]
  simp only [changes?, hlist, String.ofList_toList]

theorem changes?_nil : changes? changesVersion = some [] := by
  have hsp : splitChar "" ';' = [""] := by
    unfold splitChar
    have : ("" : String).toList.splitOn ';' = [[]] :=
      List.splitOn_eq_singleton (by simp)
    rw [this]; rfl
  have h := changes?_prefixed ""
  rw [String.append_empty] at h
  simp [h, hsp]

/-- `unread` never decodes, so a reader turns it into `lost`. -/
theorem changes?_unread : changes? unread = none := by
  decide

private theorem intercalate_nil (sep : String) : sep.intercalate [] = "" := by
  apply String.ext
  rw [String.toList_intercalate]
  simp

/-- Within `changes_max`, an announced row decodes back to the exact changes written. -/
theorem changes?_changes_exact {cs : List Change} (hclean : ∀ c ∈ cs, Clean c)
    (hfit : (changesVersion ++ ";".intercalate (cs.map change)).utf8ByteSize ≤ changes_max) :
    changes? (changes cs) = some cs := by
  unfold changes
  simp only [hfit, ↓reduceIte]
  cases cs with
  | nil =>
    rw [List.map_nil, intercalate_nil, String.append_empty]
    exact changes?_nil
  | cons c rest =>
    rw [changes?_prefixed]
    have hno : ∀ s ∈ (c :: rest).map change, ';' ∉ s.toList := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      exact change_no_semi (hclean x hx).2.2
    rw [splitChar_intercalate ";" ';' rfl _ hno (by simp)]
    have hne : ∀ s ∈ (c :: rest).map change, (!s.isEmpty) = true := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      simp only [Bool.not_eq_true', String.isEmpty_eq_false_iff]
      exact change_ne_empty (hclean x hx).1
    rw [List.filter_eq_self.mpr hne]
    have hmap : ∀ (ls : List Change), (∀ x ∈ ls, '|' ∉ x.table.toList) →
        (ls.map change).mapM change? = some ls := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, change?_change (hls x List.mem_cons_self),
          ih (fun y hy => hls y (List.mem_cons_of_mem _ hy)), Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
    exact hmap (c :: rest) fun x hx => (hclean x hx).2.1

/-- Table-level changes coarsened from `cs` touch every span that `cs` touches. -/
theorem touches_table_coarsen {cs : List Change} {spans : List Span}
    (ht : Change.touches cs spans = true) :
    Change.touches ((cs.map (·.table)).eraseDups.map fun t => { table := t, cells := [] }) spans = true := by
  simp only [Change.touches, List.any_eq_true] at ht ⊢
  obtain ⟨c, hc, sp, hsp, hmeets⟩ := ht
  refine ⟨{ table := c.table, cells := [] }, ?_, sp, hsp, ?_⟩
  · exact List.mem_map.mpr ⟨c.table, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩
  · cases sp with
    | key t k =>
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq] at hmeets ⊢
      refine ⟨hmeets.1, ?_⟩
      simp [Change.cell]
    | range t conds =>
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq] at hmeets ⊢
      refine ⟨hmeets.1, ?_⟩
      simp [Change.cell]
    | wholeTable t =>
      exact hmeets

/-- Past `changes_max` for the full encoding, if the table list fits, the announced row decodes to
the coarsened table-level changes. -/
theorem changes?_changes_coarsened {cs : List Change} (hclean : ∀ c ∈ cs, Clean c)
    (hbig : ¬ (changesVersion ++ ";".intercalate (cs.map change)).utf8ByteSize ≤ changes_max)
    (hfit : (changesVersion ++ ";".intercalate ((cs.map (·.table)).eraseDups)).utf8ByteSize ≤ changes_max) :
    changes? (changes cs) =
      some ((cs.map (·.table)).eraseDups.map fun t => { table := t, cells := [] }) := by
  unfold changes
  simp only [hbig, hfit, ↓reduceIte]
  have hne_tables : (cs.map (·.table)).eraseDups ≠ [] := by
    intro hemp
    have hcs : cs = [] := by
      cases cs with
      | nil => rfl
      | cons c rest =>
        have hmem : c.table ∈ ((c :: rest).map (·.table)).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c, List.mem_cons_self, rfl⟩)
        rw [hemp] at hmem
        cases hmem
    subst hcs
    rw [List.map_nil, intercalate_nil, String.append_empty] at hbig
    exact hbig (by decide)
  rw [changes?_prefixed]
  have hno : ∀ s ∈ (cs.map (·.table)).eraseDups, ';' ∉ s.toList := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hs)
    exact (hclean c hc).2.2
  rw [splitChar_intercalate ";" ';' rfl _ hno hne_tables]
  have hnonempty : ∀ s ∈ (cs.map (·.table)).eraseDups, (!s.isEmpty) = true := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hs)
    simp only [Bool.not_eq_true', String.isEmpty_eq_false_iff]
    exact (hclean c hc).1
  rw [List.filter_eq_self.mpr hnonempty]
  have hmap : ∀ (ts : List String), (∀ t ∈ ts, '|' ∉ t.toList) →
      ts.mapM change? = some (ts.map fun t => { table := t, cells := [] }) := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      have ht : change? t = some { table := t, cells := [] } := by
        have hch : change { table := t, cells := [] } = t := by
          apply String.ext
          unfold change
          rw [String.toList_intercalate]
          simp
        have h := change?_change (c := { table := t, cells := [] }) (hts t List.mem_cons_self)
        rw [hch] at h
        exact h
      simp only [List.mapM_cons, List.map_cons, ht,
        ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)), Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
  exact hmap _ fun t ht => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ht)
    exact (hclean c hc).2.1

/-- **Every announced row either decodes cleanly without missing any touched span (exact within
`changes_max`, or table-coarsened), or decodes to `none` (turning into `lost`).** -/
theorem changes?_changes_sound {cs : List Change} (hclean : ∀ c ∈ cs, Clean c) :
    (changes? (changes cs) = some cs) ∨
      (∃ ds, changes? (changes cs) = some ds ∧
        ∀ spans, Change.touches cs spans = true → Change.touches ds spans = true) ∨
      changes? (changes cs) = none := by
  by_cases h1 : (changesVersion ++ ";".intercalate (cs.map change)).utf8ByteSize ≤ changes_max
  · exact .inl (changes?_changes_exact hclean h1)
  · by_cases h2 : (changesVersion ++ ";".intercalate ((cs.map (·.table)).eraseDups)).utf8ByteSize ≤ changes_max
    · exact .inr (.inl ⟨_, changes?_changes_coarsened hclean h1 h2, fun _ ht => touches_table_coarsen ht⟩)
    · refine .inr (.inr ?_)
      unfold changes
      simp only [h1, h2, ↓reduceIte]
      exact changes?_unread

/-- Coarsening a read's changes past `told_max` misses no span touched by `cs`. -/
theorem Reader.told_touches (cfg : Reader.Config) {cs : List Change} {spans : List Span}
    (ht : Change.touches cs spans = true) :
    Change.touches (Reader.told cfg cs) spans = true := by
  unfold Reader.told
  split
  · exact ht
  · exact touches_table_coarsen ht

private theorem mapM_none_of_mem {α β : Type} (f : α → Option β) {xs : List α} {x : α}
    (hx : x ∈ xs) (hnone : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.mapM_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [hnone]
    · cases hfa : f a with
      | none => simp
      | some b => simp [ih hmem]

/-- Any `unread` row causes `Reader.heard` to report `lost`. -/
theorem Reader.heard_unread_lost (cfg : Reader.Config) (r : Reader) (now_ms : Nat)
    (v : Version) {rows : List String} (hun : unread ∈ rows) :
    Reader.heard cfg r now_ms v rows = [.lost v] := by
  unfold Reader.heard
  rw [mapM_none_of_mem changes? hun changes?_unread]
  simp

/-! ## Snapshot-safe excess-row pruning soundness -/

/-- When `rows` is already within `keep`, `pruneExcessModel` leaves the table untouched. -/
theorem pruneExcessModel_idempotent_within_keep (keep snapXmin curXid : Nat)
    (held : AnnouncedRow → Bool) {rows : List AnnouncedRow} (hle : rows.length ≤ keep) :
    pruneExcessModel keep snapXmin curXid rows held = rows := by
  simp [pruneExcessModel, hle]

/-- **No silent drops**: for every row `r ∈ rows`, either `r` remains in `pruneExcessModel` OR
(`r.xid < snapXmin` AND the `unread` tombstone `{ xid := curXid, changes := unread }` is present in
the post-prune table). -/
theorem pruneExcessModel_no_silent_drop (keep snapXmin curXid : Nat)
    (held : AnnouncedRow → Bool) {rows : List AnnouncedRow} {r : AnnouncedRow} (hmem : r ∈ rows) :
    r ∈ pruneExcessModel keep snapXmin curXid rows held ∨
      (r.xid < snapXmin ∧ held r = false ∧
        { xid := curXid, changes := unread } ∈ pruneExcessModel keep snapXmin curXid rows held) := by
  unfold pruneExcessModel
  by_cases hle : rows.length ≤ keep
  · left; simp [hle, hmem]
  · simp only [hle, ↓reduceIte]
    let sorted := rows.mergeSort (fun a b => decide (a.xid ≥ b.xid))
    let cutoff? := sorted[keep - 1]?.map (·.xid)
    let isDoomed (x : AnnouncedRow) : Bool :=
      match cutoff? with
      | some cut => decide (x.xid ≤ cut) && decide (x.xid < snapXmin) && !held x
      | none => false
    by_cases hdoom : isDoomed r = true
    · have hany : rows.any isDoomed = true := List.any_eq_true.mpr ⟨r, hmem, hdoom⟩
      have hlt : r.xid < snapXmin ∧ held r = false := by
        dsimp only [isDoomed] at hdoom
        cases hcut : cutoff? with
        | none => simp [hcut] at hdoom
        | some cut =>
          rw [hcut] at hdoom
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdoom
          exact ⟨hdoom.1.2, hdoom.2⟩
      right
      refine ⟨hlt.1, hlt.2, ?_⟩
      change { xid := curXid, changes := unread } ∈
        if rows.any isDoomed then rows.filter (!isDoomed ·) ++ [{ xid := curXid, changes := unread }] else rows
      simp [hany]
    · left
      have hnd : (!isDoomed r) = true := by
        cases hd : isDoomed r with
        | false => rfl
        | true => exact absurd hd hdoom
      change r ∈
        if rows.any isDoomed then rows.filter (!isDoomed ·) ++ [{ xid := curXid, changes := unread }] else rows
      by_cases hany : rows.any isDoomed = true
      · simp only [hany, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, hnd⟩)
      · simp [hany, hmem]

/-- **Snapshot safety of `pruneExcessModel`**: no row with `snapXmin ≤ r.xid` (i.e., any row that
could still be unseen by an in-progress transaction `T_slow` whose snapshot has `xmin ≥ snapXmin`)
is ever deleted by `pruneExcessModel`. -/
theorem pruneExcessModel_preserves_in_progress (keep snapXmin curXid : Nat)
    (held : AnnouncedRow → Bool) {rows : List AnnouncedRow} {r : AnnouncedRow} (hmem : r ∈ rows)
    (hge : snapXmin ≤ r.xid) :
    r ∈ pruneExcessModel keep snapXmin curXid rows held := by
  rcases pruneExcessModel_no_silent_drop keep snapXmin curXid held hmem with hin | ⟨hlt, _⟩
  · exact hin
  · omega

/-- **Held rows stay**: a row another prune holds (`FOR UPDATE SKIP LOCKED` skips it) is never
deleted, so concurrent prunes never wait on each other and skipping loses nothing. -/
theorem pruneExcessModel_keeps_held (keep snapXmin curXid : Nat)
    (held : AnnouncedRow → Bool) {rows : List AnnouncedRow} {r : AnnouncedRow} (hmem : r ∈ rows)
    (hheld : held r = true) :
    r ∈ pruneExcessModel keep snapXmin curXid rows held := by
  rcases pruneExcessModel_no_silent_drop keep snapXmin curXid held hmem with hin | ⟨_, hfree, _⟩
  · exact hin
  · simp [hheld] at hfree

/-- **End-to-end reader soundness under excess pruning**: if `pruneExcessModel` drops any row
`r ∈ rows`, then any reader scanning the post-prune table whose prior snapshot `v_last` did not see
the prune transaction `curXid` (`v_last.sees curXid = false`) observes `unread` and emits
`[.lost v_now]` (forcing resync rather than silently dropping invalidations). -/
theorem pruneExcessModel_reader_sound (cfg : Reader.Config) (reader : Reader)
    (now_ms keep snapXmin curXid : Nat) (held : AnnouncedRow → Bool) (v_last v_now : Version)
    {rows : List AnnouncedRow} {r : AnnouncedRow}
    (hmem : r ∈ rows)
    (hpruned : r ∉ pruneExcessModel keep snapXmin curXid rows held)
    (hunseen : v_last.sees curXid = false) :
    let post := pruneExcessModel keep snapXmin curXid rows held
    let scanned := (post.filter fun row => !v_last.sees row.xid).map (·.changes)
    Reader.heard cfg reader now_ms v_now scanned = [.lost v_now] := by
  have hnd := pruneExcessModel_no_silent_drop keep snapXmin curXid held hmem
  have htomb : { xid := curXid, changes := unread } ∈ pruneExcessModel keep snapXmin curXid rows held :=
    (hnd.resolve_left hpruned).2.2
  apply Reader.heard_unread_lost
  refine List.mem_map.mpr ⟨{ xid := curXid, changes := unread }, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨htomb, by simp [hunseen]⟩

/-! ## One writer-side prune in flight an instance -/

/-- **Single flight**: a write begins a prune only when none is in flight, and leaves one in
flight; while one is in flight no write begins another. -/
theorem Pruner.wrote_begins_only_idle (every : Nat) (p : Pruner)
    (h : (p.wrote every).1 = true) :
    (∃ w, p = .idle w) ∧ (p.wrote every).2 = .pruning 0 := by
  cases p with
  | idle w =>
    refine ⟨⟨w, rfl⟩, ?_⟩
    by_cases hw : w + 1 < every
    · simp [Pruner.wrote, hw] at h
    · simp only [Pruner.wrote, hw, ↓reduceIte]
  | pruning w => simp [Pruner.wrote] at h

/-- **Progress**: an idle pruner `every` writes after its last prune began begins one. -/
theorem Pruner.wrote_begins_at_interval (every w : Nat) (hw : every ≤ w + 1) :
    (Pruner.idle w).wrote every = (true, .pruning 0) := by
  simp [Pruner.wrote, Nat.not_lt.mpr hw]

/-- **Bounded**: the writes a pruner counts never pass the interval. -/
theorem Pruner.wrote_writes_le (every : Nat) (p : Pruner) (hp : p.writes ≤ every) :
    ((p.wrote every).2).writes ≤ every := by
  cases p with
  | idle w => by_cases hw : w + 1 < every <;> simp [Pruner.wrote, Pruner.writes, hw] <;> omega
  | pruning w => simp only [Pruner.wrote, Pruner.writes]; exact Nat.min_le_right _ _

/-- **Freshness safety of `Reader.prune`**: every row `k` deleted by `Reader.prune m`
(`m.sees k = true`) is already seen by every version `v` at least `m` (`v.atLeast m = true`), so
fresh readers never lose unseen commits to `Reader.prune`. -/
theorem Reader.prune_safe_for_fresh {m v : Version} {k : Nat}
    (hle : v.atLeast m = true) (hseen : m.sees k = true) :
    v.sees k = true :=
  Version.atLeast_sees hle hseen

end Lanes.Postgres.Live
