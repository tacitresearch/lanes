/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Fixtures.Todo
import Lanes.Proofs

/-!
The invariant of the to-do list, proved per transaction: a user's to-dos are unique by title, and
to-dos by id (`Unique`). Each transaction of the checked handler keeps it (`preserves`): `add`
inserts only after a lookup by `by_title` found nothing, `complete` replaces a to-do by one with
its owner and title, `remove` deletes, and `list` is a query, which keeps every invariant. Each
is a `wp` statement that `txn_wp` rewrites to one about rows. The proof reads nothing of the id
an `add` is given, so it holds for every context. So every database the store model allows after
every run satisfies it (`unique_always`, through `Db.invariant`): with lost `COMMIT`s, calls
taking effect late, and the machine's retries.
-/

namespace LanesTests.Fixtures.Todo

open Lanes.Db

/-- A user's to-dos are unique by title, and to-dos by id. -/
def Unique (db : Db) : Prop := TitlesUnique db ∧ IdsUnique db

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · rw [hx, hy]
    · exact absurd (List.mem_map.mpr ⟨y, hy, by rw [← hf, hx]⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨x, hx, by rw [hf, hy]⟩) h.1
    · exact nodup_map_inj h.2 hx hy hf

theorem ofRow_eq {r : Row} {t : Todo} (h : todos.ofRow r = some t) : r = todos.toRow t :=
  Columns.toRow_of_ofRow _ h

/-- The rows of the table after a write to it. -/
theorem rows_after {o : Op} {db : Db} {r : o.Ret} {db' : Db} (h : o.apply db = .ok (r, db'))
    (hw : o.writes = true) (ht : o.table = todos.table) :
    db'.rows todos.table.name = (o.onRows (db.rows todos.table.name)).2 := by
  rw [Op.rows_apply o h, ht]
  simp [hw]

theorem insert_preserves (id owner : Int64) (title : String) {db : Db}
    (hfree : ∀ r ∈ db.rows todos.table.name, todos.byTitle.project r ≠ [.int owner, .text title])
    (hu : Unique db) {b : Bool} {db' : Db}
    (happ : (Op.insert todos.table (todos.toRow { id, owner, title })).apply db = .ok (b, db')) :
    Unique db' := by
  unfold Unique TitlesUnique IdsUnique
  rw [rows_after happ rfl rfl]
  rcases Op.insert_rows todos.table (todos.toRow { id, owner, title }) (db.rows todos.table.name)
    with heq | ⟨hperm, hkeys⟩
  · rw [heq]; exact hu
  · refine ⟨(hperm.map _).nodup_iff.mpr ?_, (hperm.map _).nodup_iff.mpr ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hu.1⟩
      obtain ⟨x, hx, hpx⟩ := List.mem_map.mp hm
      exact hfree x hx (hpx.trans rfl)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hu.2⟩
      obtain ⟨x, hx, hkx⟩ := List.mem_map.mp hm
      exact hkeys x hx hkx

theorem add_preserves (id owner : Int64) (title : String) {db : Db} (hu : Unique db) :
    (add true id owner title).wp (fun _ db' => Unique db') db := by
  txn_wp [add, insertNew]
  · exact hu
  · rename_i hfound
    intro b db' happ
    split <;> try trivial
    refine insert_preserves id owner title (fun r hr hp => ?_) hu happ
    have := Scan.run_eq_nil _ (List.map_eq_nil_iff.mp hfound) Nat.one_pos r hr
    rw [← Bool.not_eq_true, Scan.matches_lookup _ _ _ _ rfl] at this
    exact this hp

/-- A to-do replaced by one of the same id, owner and title keeps the invariant. -/
theorem update_preserves {db : Db} (hu : Unique db) {t t' : Todo} (hid : t'.id = t.id)
    (howner : t'.owner = t.owner) (htitle : t'.title = t.title)
    (hmem : todos.toRow t ∈ db.rows todos.table.name) {r : Bool} {db' : Db}
    (happ : (Op.update todos.table (todos.toRow t')).apply db = .ok (r, db')) : Unique db' := by
  unfold Unique TitlesUnique IdsUnique
  rw [rows_after happ rfl rfl]
  rcases Op.update_rows todos.table (todos.toRow t') (db.rows todos.table.name) with heq | heq
  · rw [heq]; exact hu
  · rw [heq, List.map_map, List.map_map]
    have same : ∀ x ∈ db.rows todos.table.name,
        todos.table.hasKey (todos.table.keyOf (todos.toRow t')) x = true → x = todos.toRow t := by
      intro x hx hk
      refine nodup_map_inj hu.2 hx hmem ?_
      simpa [Table.hasKey, todos, Table.keyOf, hid] using hk
    constructor
    · rw [List.map_congr_left (l := db.rows todos.table.name) (g := todos.byTitle.project) fun x hx => by
        by_cases hk : todos.table.hasKey (todos.table.keyOf (todos.toRow t')) x = true
        · simp only [Function.comp_apply, hk, ↓reduceIte]
          rw [same x hx hk]
          simp [todos, Index.project, todos.byTitle, howner, htitle]
        · simp only [Function.comp_apply, hk, Bool.false_eq_true, ↓reduceIte]]
      exact hu.1
    · rw [List.map_congr_left (l := db.rows todos.table.name) (g := todos.table.keyOf) fun x hx => by
        by_cases hk : todos.table.hasKey (todos.table.keyOf (todos.toRow t')) x = true
        · simp only [Function.comp_apply, hk, ↓reduceIte]
          rw [same x hx hk]
          simp [todos, Table.keyOf, hid]
        · simp only [Function.comp_apply, hk, Bool.false_eq_true, ↓reduceIte]]
      exact hu.2

theorem complete_preserves (owner id : Int64) {db : Db} (hu : Unique db) :
    (complete owner id).wp (fun _ db' => Unique db') db := by
  txn_wp [complete]
  refine fun _ => ⟨fun _ => hu, fun r hr t ht => ?_⟩
  split
  · exact fun _ _ happ => update_preserves (t := t) (t' := { t with done := true }) hu rfl rfl rfl
      (ofRow_eq ht ▸ List.mem_of_find?_eq_some hr) happ
  · exact hu

theorem remove_preserves (owner id : Int64) {db : Db} (hu : Unique db) :
    (remove owner id).wp (fun _ db' => Unique db') db := by
  txn_wp [remove]
  refine fun _ => ⟨fun _ => hu, fun r hr t ht => ?_⟩
  split
  · intro _ _ happ
    unfold Unique TitlesUnique IdsUnique
    rw [rows_after happ rfl rfl, Op.delete_rows]
    exact ⟨hu.1.sublist (List.filter_sublist.map _), hu.2.sublist (List.filter_sublist.map _)⟩
  · exact hu

/-- Every transaction of the checked handler keeps the invariant, whatever id it is given. A
query keeps every invariant, so `list` has no case. -/
theorem preserves : Preserves (handler true) Unique :=
  Preserves.of_queries (queries true) fun c q hq db hu => by
    cases q with
    | add owner title => exact add_preserves _ owner title hu
    | complete owner id => exact complete_preserves owner id hu
    | remove owner id => exact remove_preserves owner id hu
    | list owner => cases hq

theorem unique_empty : Unique (Db.empty schema) := by
  simp [Unique, TitlesUnique, IdsUnique, Db.empty, Db.rows, schema]

/-- **A user's to-dos are unique by title in every database the store may hold**, after every
run the store model allows at `SERIALIZABLE` with the checked handler: lost `COMMIT`s, failures,
calls taking effect late, every call still outstanding taking effect, and whatever ids the calls
are given. -/
theorem unique_always {σ : Lanes.Signature} (cfg : Lanes.Db.Config) (port : Port σ Request Answer)
    (ctxs : Call Request → List (Handler.Ctx (handler true).ids)) {events : List (Lanes.Event σ)}
    {s : Lanes.Db.State Request Answer}
    (hrun : (outside cfg (handler true) (Db.empty schema) port ctxs).after events = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand (handler true) ctxs w.fuel, Unique w'.db :=
  invariant cfg port unique_empty preserves hrun

end LanesTests.Fixtures.Todo
