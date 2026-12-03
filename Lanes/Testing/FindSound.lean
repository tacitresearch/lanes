/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.FindDb
public import Lanes.Db.Sound

/-! A counterexample found refutes `Preserves`, and a search that ended without one leaves none within its bounds. -/

@[expose] public section

namespace Lanes.Find

open Db

/-- **A counterexample is a real one**: the handler does not preserve the invariant. -/
theorem Counterexample.refutes {Q A : Type} {h : Handler Q A} {cs : List (Clause Db)}
    (e : Counterexample h cs) : ¬ Preserves h (All cs) :=
  fun hp => e.breaks (hp e.ctx e.request e.before e.answer e.after e.holds e.runs)

namespace Group

/-- Each row not decided is kept when `keep` takes it. -/
def complete (keep : String → Row → Bool) (g : Group) : Group :=
  { g with cells := g.cells.map fun c => { c with kept := some (c.kept.getD (keep g.table.name c.row)) } }

end Group

namespace Node

def complete (keep : String → Row → Bool) (n : Node) : Node := n.map (·.complete keep)

/-- No two rows of a table have one primary key, or one value of a unique index. -/
def Keyed (n : Node) : Prop :=
  ∀ g ∈ n, ∀ r ∈ g.rows, ∀ r' ∈ g.rows, r = r' ∨ Group.clash g.table r r' = false

end Node

theorem rows_sublist (keep : String → Row → Bool) (g : Group) :
    g.rows.Sublist (g.complete keep).rows := by
  obtain ⟨t, cells⟩ := g
  simp only [Group.rows, Group.complete]
  induction cells with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨r, k⟩ := c
    cases k with
    | none =>
      simp only [List.map_cons, List.filterMap_cons]
      cases keep t.name r <;> simp_all [List.Sublist.cons]
    | some b => cases b <;> simp_all

theorem size_le (keep : String → Row → Bool) (n : Node) : n.size ≤ (n.complete keep).size := by
  induction n with
  | nil => simp [Node.size, Node.complete]
  | cons g gs ih =>
    have := (rows_sublist keep g).length_le
    simp only [Node.size, Node.complete, List.map_cons, List.sum_cons] at *
    omega

theorem db_of_size (keep : String → Row → Bool) (n : Node) (h : n.size = (n.complete keep).size) :
    n.db = (n.complete keep).db := by
  suffices n.map (fun g => (g.table.name, g.rows))
      = (n.complete keep).map (fun g => (g.table.name, g.rows)) by
    simp only [Node.db, this]
  induction n with
  | nil => rfl
  | cons g gs ih =>
    have hle := (rows_sublist keep g).length_le
    have hrest := size_le keep gs
    simp only [Node.size, Node.complete, List.map_cons, List.sum_cons] at *
    rw [(rows_sublist keep g).eq_of_length (by omega), ih (by omega)]
    rfl

/-! ## Deciding a row -/

theorem splitCells_some {p : Row → Bool} {name : String} {cells : List Cell} {r : Row}
    {yes no : List Cell} (h : splitCells p cells = some (r, yes, no)) (keep : String → Row → Bool) :
    (if keep name r then yes else no).map
        (fun c => { c with kept := some (c.kept.getD (keep name c.row)) })
      = cells.map (fun c => { c with kept := some (c.kept.getD (keep name c.row)) })
    ∧ ∃ c ∈ cells, c.row = r ∧ c.kept = none := by
  induction cells generalizing yes no with
  | nil => cases h
  | cons c cs ih =>
    simp only [splitCells] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, c, List.mem_cons_self, rfl, hc.1⟩
      cases hk : keep name c.row <;> simp [hk, hc.1]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨r', yes', no', hs, rfl, rfl, rfl⟩ := h
      obtain ⟨heq, c', hc', hr, hn⟩ := ih hs
      refine ⟨?_, c', List.mem_cons_of_mem _ hc', hr, hn⟩
      cases hk : keep name r' <;> simp_all

theorem splitCells_none {p : Row → Bool} {cells : List Cell} (h : splitCells p cells = none) :
    ∀ c ∈ cells, p c.row = true → c.kept ≠ none := by
  induction cells with
  | nil => simp
  | cons c cs ih =>
    simp only [splitCells] at h
    split at h
    · cases h
    · next hc =>
      simp only [Option.map_eq_none_iff] at h
      intro c' hm hp
      rcases List.mem_cons.mp hm with rfl | hm
      · intro hn; simp [hn, hp] at hc
      · exact ih h c' hm hp

theorem split_some {keyed : Bool} {p : String → Row → Bool} {n : Node} {yes : Option Node} {no : Node}
    (h : split keyed p n = some (yes, no)) (keep : String → Row → Bool)
    (hk : keyed = true → (n.complete keep).Keyed) :
    no.complete keep = n.complete keep ∨ ∃ y, yes = some y ∧ y.complete keep = n.complete keep := by
  induction n generalizing yes no with
  | nil => cases h
  | cons g gs ih =>
    simp only [split] at h
    split at h
    · next r ys ns hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hyes, rfl⟩ := h
      obtain ⟨heq, c, hc, rfl, hn⟩ := splitCells_some (name := g.table.name) hs keep
      cases hkeep : keep g.table.name c.row with
      | false => left; simp_all [Node.complete, Group.complete]
      | true =>
        right
        refine ⟨{ g with cells := ys } :: gs, ?_, by simp_all [Node.complete, Group.complete]⟩
        rw [← hyes, ite_eq_left]
        cases keyed with
        | false => rfl
        | true =>
          have hK := hk rfl (g.complete keep) (by simp [Node.complete])
          simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
            Bool.not_eq_true']
          intro r' hr'
          refine hK r' ((rows_sublist keep g).subset hr') c.row ?_
          simp only [Group.rows, Group.complete, List.mem_filterMap, List.mem_map]
          exact ⟨_, ⟨c, hc, rfl⟩, by simp [hn, hkeep]⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨yes', no', hs, rfl, rfl⟩ := h
      rcases ih hs (fun hy g' hg' => hk hy g' (List.mem_cons_of_mem _ hg')) with heq | ⟨y, rfl, heq⟩
      · left; simp_all [Node.complete]
      · right; exact ⟨g :: y, rfl, by simp_all [Node.complete]⟩

theorem split_none {keyed : Bool} {p : String → Row → Bool} {n : Node} (h : split keyed p n = none) :
    ∀ g ∈ n, ∀ c ∈ g.cells, p g.table.name c.row = true → c.kept ≠ none := by
  induction n with
  | nil => simp
  | cons g gs ih =>
    simp only [split] at h
    split at h
    · cases h
    · next hs =>
      simp only [Option.map_eq_none_iff] at h
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact splitCells_none hs
      · exact ih h g' hg'

theorem complete_of_decided (keep : String → Row → Bool) (n : Node)
    (h : ∀ g ∈ n, ∀ c ∈ g.cells, c.kept ≠ none) : n.complete keep = n := by
  rw [Node.complete, List.map_congr_left (g := id) fun g hg => ?_, List.map_id]
  rw [Group.complete, List.map_congr_left (g := id) fun c hc => ?_, List.map_id]
  · rfl
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (h g hg c hc)
    obtain ⟨r, k⟩ := c
    simp_all

/-! ## A transaction that ends without a write on what is decided -/

theorem rows_filter (keep : String → Row → Bool) (n : Node) (name : String) (p : Row → Bool)
    (h : ∀ g ∈ n, ∀ c ∈ g.cells, g.table.name = name → p c.row = true → c.kept ≠ none) :
    ((n.complete keep).db.rows name).filter p = (n.db.rows name).filter p := by
  simp only [Db.rows, Node.db]
  induction n with
  | nil => rfl
  | cons g gs ih =>
    simp only [Node.complete, List.map_cons, List.lookup] at *
    have hn : (g.complete keep).table.name = g.table.name := rfl
    rw [hn]
    split
    · next heq =>
      have hname : g.table.name = name := (beq_iff_eq.mp heq).symm
      have hg := fun c hc => h g List.mem_cons_self c hc hname
      simp only [Option.getD_some, Group.rows, Group.complete]
      generalize g.cells = cells at hg
      induction cells with
      | nil => rfl
      | cons c cs ihc =>
        have := hg c List.mem_cons_self
        have ihc := ihc fun c hc => hg c (List.mem_cons_of_mem _ hc)
        obtain ⟨r, k⟩ := c
        cases k with
        | none =>
          have hp : p r = false := by
            cases hp : p r with
            | false => rfl
            | true => exact absurd rfl (this hp)
          cases hk : keep g.table.name r <;> simp [hk, hp, ihc, -List.filterMap_map]
        | some b => cases b <;> simp [List.filter_cons, ihc, -List.filterMap_map]
    · exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem holds_complete (keep : String → Row → Bool) (n : Node) (name : String) :
    (n.complete keep).db.holds name = n.db.holds name := by
  simp only [Node.complete, Node.db, Db.holds, List.map_map, List.any_map]
  rfl

theorem look_ends {α : Type} (keep : String → Row → Bool) (n : Node) (t : Txn α)
    (h : look n t n.db = .ends) {a : α} {db' : Db}
    (hrun : t.run (n.complete keep).db = .ok (a, db')) : db' = (n.complete keep).db := by
  induction t with
  | pure a => simp at hrun; exact hrun.2.symm
  | abort why => simp at hrun
  | op o k ih =>
    simp only [look] at h
    split at h
    · cases h
    · next hw =>
      split at h
      · cases h
      · next hany =>
        have hw : o.writes = false := by simpa using hw
        have hsees : ∀ g ∈ n, ∀ c ∈ g.cells, g.table.name = o.table.name →
            sees o o.table.name c.row = true → c.kept ≠ none := by
          intro g hg c hc hname hs hnone
          refine hany (List.any_eq_true.mpr ⟨g, hg, List.any_eq_true.mpr ⟨c, hc, ?_⟩⟩)
          simp [hnone, hname, hs]
        have hrows := rows_filter keep n o.table.name (sees o o.table.name) hsees
        obtain ⟨r, db₁, ha, hk⟩ := Txn.run_op_ok_inv hrun
        have hdb := Op.apply_read o hw ha
        subst hdb
        have hsame : o.apply n.db = .ok (r, n.db) := by
          simp only [Op.apply, hw] at ha ⊢
          split at ha
          · next hv =>
            rw [holds_complete] at hv
            simp only [hv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_true] at ha ⊢
            rw [← ha]
            cases o with
            | get t key =>
              have he : sees (.get t key) t.name = t.hasKey key := by funext r; simp [sees, Op.table]
              simp only [Op.table, he] at hrows
              change (n.db.rows t.name).find? _ = ((n.complete keep).db.rows t.name).find? _
              rw [← List.head?_filter, ← List.head?_filter, hrows]
            | getForUpdate t key =>
              have he : sees (.getForUpdate t key) t.name = t.hasKey key := by funext r; simp [sees, Op.table]
              simp only [Op.table, he] at hrows
              change (n.db.rows t.name).find? _ = ((n.complete keep).db.rows t.name).find? _
              rw [← List.head?_filter, ← List.head?_filter, hrows]
            | scan s =>
              have he : sees (.scan s) s.table.name = s.matches := by funext r; simp [sees, Op.table]
              simp only [Op.table, he] at hrows
              change s.run (n.db.rows s.table.name) = s.run ((n.complete keep).db.rows s.table.name)
              simp only [Scan.run, hrows]
            | count s =>
              have he : sees (.count s) s.table.name = s.matches := by funext r; simp [sees, Op.table]
              simp only [Op.table, he] at hrows
              change ((n.db.rows s.table.name).filter s.matches).length =
                (((n.complete keep).db.rows s.table.name).filter s.matches).length
              simp only [hrows]
            | scanCols s cols =>
              have he : sees (.scanCols s cols) s.table.name = s.matches := by funext r; simp [sees, Op.table]
              simp only [Op.table, he] at hrows
              change (s.run (n.db.rows s.table.name)).map _ = (s.run ((n.complete keep).db.rows s.table.name)).map _
              simp only [Scan.run, hrows]
            | _ => cases hw
          · cases ha
        rw [hsame] at h
        exact ih r h hk

/-! ## The search -/

namespace Problem

variable {Q A : Type} (p : Problem Q A)

/-- The transaction does not break the invariant from this database. -/
def Keeps (q : Q) (c : Handler.Ctx p.handler.ids) (db : Db) : Prop :=
  All p.clauses db → ∀ a db', (p.handler.txnAt c q).run db = .ok (a, db') → All p.clauses db'

theorem leaf_keeps {q : Q} {c : Handler.Ctx p.handler.ids} {db : Db} {t : p.Found}
    (h : (p.leaf q c db t).over = false) : p.Keeps q c db := by
  intro hall a db' hrun
  simp only [leaf, hall, ↓reduceDIte] at h
  split at h
  · next a' after hr =>
    split at h
    · next hb => rw [hr] at hrun; cases hrun; exact hb
    · simp [Tally.over] at h
  · next hr => rw [hr] at hrun; cases hrun

theorem explore_over {q : Q} {c : Handler.Ctx p.handler.ids} {size fuel : Nat} {goal : Goal} {n : Node}
    {t : p.Found} (h : t.over = true) : (p.explore q c size fuel goal n t).over = true := by
  cases fuel with
  | zero => simp [explore, Tally.over]
  | succ fuel => simp [explore, h]

theorem over_of_explore {q : Q} {c : Handler.Ctx p.handler.ids} {size fuel : Nat} {goal : Goal}
    {n : Node} {t : p.Found} (h : (p.explore q c size fuel goal n t).over = false) : t.over = false := by
  cases ht : t.over with
  | false => rfl
  | true => rw [explore_over p ht] at h; cases h

theorem explore_keeps (keep : String → Row → Bool) (q : Q) (c : Handler.Ctx p.handler.ids)
    (size fuel : Nat) (goal : Goal) (n : Node) (t : p.Found)
    (hsize : (n.complete keep).size = size) (hk : p.keyed = true → (n.complete keep).Keyed)
    (h : (p.explore q c size fuel goal n t).over = false) : p.Keeps q c (n.complete keep).db := by
  induction fuel generalizing goal n t with
  | zero => simp [explore, Tally.over] at h
  | succ fuel ih =>
    have ht := over_of_explore p h
    simp only [explore, ht, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next hs => rw [hs] at h; cases h
    split at h
    · next hs =>
      rw [← db_of_size keep n (by rw [hsize]; exact beq_iff_eq.mp hs)]
      exact leaf_keeps p h
    · next hs =>
      split at h
      · next yes no hsp =>
        rcases split_some hsp keep hk with heq | ⟨y, rfl, heq⟩
        · rw [← heq]
          exact ih goal no _ (heq ▸ hsize) (heq ▸ hk) h
        · rw [← heq]
          exact ih goal y _ (heq ▸ hsize) (heq ▸ hk) (over_of_explore p h)
      · next hsp =>
        split at h
        · have hdec := complete_of_decided keep n fun g hg c hc => split_none hsp g hg c hc rfl
          rw [hdec] at hsize
          simp [hsize] at hs
        · split at h
          · exact ih _ n _ hsize hk h
          · exact ih _ n _ hsize hk h
          · next hl =>
            intro hall a db' hrun
            rw [look_ends keep n _ hl hrun]
            exact hall

/-- **None within these bounds means none exists within them.** A search that found no
counterexample and did not stop: from every database of at most `rows_max` of the candidate
rows, whose keys are keys when `keyed`, every request and context tried keeps the invariant. -/
theorem search_none (hfound : p.search.found = none) (hstop : p.search.stopped = false)
    (keep : String → Row → Bool) (hsize : (Node.complete keep p.tables).size ≤ p.rows_max)
    (hk : p.keyed = true → (Node.complete keep p.tables).Keyed) {q : Q} (hq : q ∈ p.requests)
    {c : Handler.Ctx p.handler.ids} (hc : c ∈ p.contexts) :
    p.Keeps q c (Node.complete keep p.tables).db := by
  have h : p.search.over = false := by simp [Tally.over, hfound, hstop]
  have inner : ∀ size q t, ((p.contexts.foldl (init := t) fun t c =>
      p.explore q c size p.fuel begin p.tables t)).over = false → _ :=
    fun size q t h => foldl_over (fun _ _ h => over_of_explore p h) h
  have middle : ∀ size t, ((p.requests.foldl (init := t) fun t q => p.contexts.foldl (init := t)
      fun t c => p.explore q c size p.fuel begin p.tables t)).over = false → _ :=
    fun size t h => foldl_over (fun t q h => (inner size q t h).1) h
  obtain ⟨-, hs⟩ := foldl_over (fun t size h => (middle size t h).1) h
  obtain ⟨t, ht⟩ := hs _ (List.mem_range.mpr (Nat.lt_succ_of_le hsize))
  obtain ⟨t, ht⟩ := (middle _ _ ht).2 q hq
  obtain ⟨t, ht⟩ := (inner _ _ _ ht).2 c hc
  exact p.explore_keeps keep q c _ _ _ _ _ rfl hk ht

end Problem

end Lanes.Find
