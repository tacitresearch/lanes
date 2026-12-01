/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Leases
public import Lanes.Db.Wp

/-! What the transactions of `Lanes/Db/Leases.lean` keep, and what each answer means. -/

@[expose] public section

namespace Lanes.Db.Leases

/-! ## Reading a row by key -/

/-- The row of `key` in `t`, read back. -/
def readAt {α : Type} (t : TableOf α) (db : Db) (key : Row) : Option α :=
  ((db.rows t.table.name).find? (t.table.hasKey key)).bind t.ofRow

def counterIn (db : Db) (k : String) : Option Counter := readAt counters db [.text k]

def holdAt (db : Db) (k : String) (slot : Int64) : Option Hold := readAt holds db [.text k, .int slot]

/-- Every hold of a key is in one of its first `slots key` slots. -/
def Bounded (slots : String → Nat) (db : Db) : Prop :=
  holds.Every (fun h => h.slot ∈ (List.range (slots h.key)).map Int64.ofNat) db

/-- Every hold's token is at most its key's `served`. -/
def HoldsServed (db : Db) : Prop :=
  holds.Every (fun h => (counterIn db h.key).any (h.token ≤ ·.served)) db

/-- Every waiter's ticket is after its key's `served` and at most its `last`. -/
def WaitsQueued (db : Db) : Prop :=
  waits.Every (fun w => (counterIn db w.key).any fun c => c.served < w.ticket && w.ticket ≤ c.last) db

/-- Every counter's `served` is at most its `last`. -/
def Ordered (db : Db) : Prop := counters.Every (fun c => c.served ≤ c.last) db

/-- No two rows of the table have one primary key. -/
def Apart (t : Table) (rows : List Row) : Prop := (rows.map t.keyOf).Nodup

/-- No two holds are of one slot of one key, and no two waiters of one ticket of one key. -/
def Distinct (db : Db) : Prop :=
  Apart holds.table (db.rows holds.table.name) ∧ Apart waits.table (db.rows waits.table.name)

/-- The five, together. -/
def Inv (slots : String → Nat) (db : Db) : Prop :=
  Bounded slots db ∧ HoldsServed db ∧ WaitsQueued db ∧ Ordered db ∧ Distinct db

instance (slots : String → Nat) : DecidablePred (Bounded slots) := fun db => holds.decidableEvery _ db
instance : DecidablePred HoldsServed := fun db => holds.decidableEvery _ db
instance : DecidablePred WaitsQueued := fun db => waits.decidableEvery _ db
instance : DecidablePred Ordered := fun db => counters.decidableEvery _ db
instance : DecidablePred Distinct := fun _ => by unfold Distinct Apart; infer_instance
instance (slots : String → Nat) : DecidablePred (Inv slots) := fun _ => instDecidableAnd

/-- No key's counter goes back. -/
def Grows (db db' : Db) : Prop :=
  ∀ k c, counterIn db k = some c → ∃ c', counterIn db' k = some c' ∧ c.last ≤ c'.last ∧ c.served ≤ c'.served

/-- What a grant answered from `db` at `now_ms`, leaving `db'`, is: of its key, after every token
the key's holds had, in a slot no hold was live in, and held in `db'` under its token, which the
key's counter has served. -/
def Granted (db : Db) (key : String) (now_ms : Int64) (db' : Db) : Acquired → Prop
  | .granted g => g.key = key ∧ ((counterIn db key).getD { key, last := 0, served := 0 }).served < g.token ∧
      (holdAt db key g.slot).all (·.expires_ms ≤ now_ms) = true ∧
      (∃ h, holdAt db' key g.slot = some h ∧ h.token = g.token) ∧
      ∃ c, counterIn db' key = some c ∧ g.token ≤ c.served
  | _ => True

/-- The answer grants the waiter's ticket. -/
def GrantsTicket : Acquired → Wait → Prop
  | .granted g, w => g.key = w.key ∧ g.token = w.ticket
  | _, _ => False

/-- Every waiter live at `now_ms` in `db` is still queued in `db'`, but the one `a` grants. -/
def KeepsLive (db : Db) (now_ms : Int64) (a : Acquired) (db' : Db) : Prop :=
  ∀ x ∈ db.rows waits.table.name, ∀ w, waits.ofRow x = some w → now_ms < w.expires_ms →
    (∃ y ∈ db'.rows waits.table.name, waits.table.keyOf y = waits.table.keyOf x) ∨ GrantsTicket a w

/-! ## Tokens in `Int64` -/

theorem succ_toInt {a b : Int64} (h : a < b) : (a + 1).toInt = a.toInt + 1 := by
  have := Int64.lt_iff_toInt_lt.mp h
  have h1 := Int64.toInt_le b
  have h2 := Int64.le_toInt a
  have h3 : Int64.maxValue.toInt = 2^63 - 1 := by decide
  have h4 : Int64.minValue.toInt = -2^63 := by decide
  rw [Int64.toInt_add]; simp only [Int64.toInt_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem pred_toInt {a b : Int64} (h : b < a) : (a - 1).toInt = a.toInt - 1 := by
  have := Int64.lt_iff_toInt_lt.mp h
  have h1 := Int64.toInt_le a
  have h2 := Int64.le_toInt b
  have h3 : Int64.maxValue.toInt = 2^63 - 1 := by decide
  have h4 : Int64.minValue.toInt = -2^63 := by decide
  rw [Int64.toInt_sub]; simp only [Int64.toInt_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ne_max_lt {a : Int64} (h : a ≠ Int64.maxValue) : a < Int64.maxValue := by
  have h1 := Int64.toInt_le a
  rw [Int64.lt_iff_toInt_lt]
  rcases Int.lt_or_eq_of_le h1 with h1 | h1
  · exact h1
  · exact absurd (Int64.toInt_inj.mp h1) h

/-! ## Rows and keys -/

theorem holds_key {x : Row} {h : Hold} (hx : holds.ofRow x = some h) :
    holds.table.keyOf x = [.text h.key, .int h.slot] := by
  rw [Columns.toRow_of_ofRow _ hx]; rfl

theorem waits_key {x : Row} {w : Wait} (hx : waits.ofRow x = some w) :
    waits.table.keyOf x = [.text w.key, .int w.ticket] := by
  rw [Columns.toRow_of_ofRow _ hx]; rfl

theorem counters_key {x : Row} {c : Counter} (hx : counters.ofRow x = some c) :
    counters.table.keyOf x = [.text c.key] := by
  rw [Columns.toRow_of_ofRow _ hx]; rfl

/-! ## Rows a write leaves -/

theorem find?_filter_of {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hp : p x = true
    · simp [h x hp, hp]
    · by_cases hq : q x = true
      · simp [hq, hp, find?_filter_of h l]
      · simp [hq, hp, find?_filter_of h l]

theorem find?_insertSorted_of (t : Table) {p : Row → Bool} {r : Row} (hp : p r = false) :
    ∀ l : List Row, (t.insertSorted r l).find? p = l.find? p
  | [] => by simp [Table.insertSorted, hp]
  | x :: l => by
    unfold Table.insertSorted
    split
    · simp [hp]
    · by_cases hx : p x = true
      · simp [hx]
      · simp [hx, find?_insertSorted_of t hp l]

theorem rows_other {o : Op} {db : Db} {r : o.Ret} {db' : Db} (h : o.apply db = .ok (r, db'))
    {name : String} (hn : name ≠ o.table.name) : db'.rows name = db.rows name := by
  rw [Op.rows_apply o h]
  split
  · next hc => exact absurd hc.2 hn
  · rfl

theorem readAt_other {α : Type} (t : TableOf α) {o : Op} {db : Db} {r : o.Ret} {db' : Db}
    (h : o.apply db = .ok (r, db')) (hn : t.table.name ≠ o.table.name) (key : Row) :
    readAt t db' key = readAt t db key := by
  simp only [readAt, rows_other h hn]

theorem rows_upsert {α : Type} (t : TableOf α) (hi : t.table.indexes = []) {a : α} {db : Db}
    {b : Bool} {db' : Db} (h : (Op.upsert t.table (t.toRow a)).apply db = .ok (b, db')) :
    db'.rows t.table.name = t.table.insertSorted (t.toRow a)
      (t.table.without (t.table.keyOf (t.toRow a)) (db.rows t.table.name)) := by
  rw [Op.rows_apply _ h]
  simp [Op.writes, Op.table, Op.onRows, Table.clashes_none _ hi]

theorem rows_delete {t : Table} {k : Row} {db : Db} {b : Bool} {db' : Db}
    (h : (Op.delete t k).apply db = .ok (b, db')) : db'.rows t.name = t.without k (db.rows t.name) := by
  rw [Op.rows_apply _ h]
  simp [Op.writes, Op.table, Op.onRows]

theorem readAt_upsert {α : Type} (t : TableOf α) (hi : t.table.indexes = []) {a : α} {db : Db}
    {b : Bool} {db' : Db} (h : (Op.upsert t.table (t.toRow a)).apply db = .ok (b, db')) (key : Row) :
    readAt t db' key = if t.table.keyOf (t.toRow a) = key then some a else readAt t db key := by
  simp only [readAt, rows_upsert t hi h]
  split
  · next hk => subst hk; rw [t.table.find_insertSorted_without rfl]; simp [t.ofRow_toRow]
  · next hk =>
    have hp : t.table.hasKey key (t.toRow a) = false := by simpa [Table.hasKey] using hk
    rw [find?_insertSorted_of _ hp, Table.without, find?_filter_of]
    intro x hx
    simp only [Table.hasKey, beq_iff_eq] at hx
    simp [Table.hasKey, hx, Ne.symm hk]

theorem readAt_delete {α : Type} (t : TableOf α) {k : Row} {db : Db} {b : Bool} {db' : Db}
    (h : (Op.delete t.table k).apply db = .ok (b, db')) (key : Row) :
    readAt t db' key = if k = key then none else readAt t db key := by
  simp only [readAt, rows_delete h, Table.without]
  split
  · next hk =>
    subst hk
    rw [List.find?_eq_none.mpr (fun x hx => by simpa using (List.mem_filter.mp hx).2)]
    rfl
  · next hk =>
    rw [find?_filter_of]
    intro x hx
    simp only [Table.hasKey, beq_iff_eq] at hx
    simp [Table.hasKey, hx, Ne.symm hk]

theorem readAt_mem {α : Type} {t : TableOf α} {db : Db} {key : Row} {a : α}
    (h : readAt t db key = some a) :
    ∃ x ∈ db.rows t.table.name, t.ofRow x = some a ∧ t.table.keyOf x = key := by
  simp only [readAt, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ha⟩ := h
  exact ⟨x, List.mem_of_find?_eq_some hx, ha, by simpa [Table.hasKey] using List.find?_some hx⟩

/-- No row of the table has the key. -/
def Absent {α : Type} (t : TableOf α) (db : Db) (key : Row) : Prop :=
  ∀ x ∈ db.rows t.table.name, t.table.keyOf x ≠ key

theorem get_wp {α : Type} (t : TableOf α) {key : Row} {post : Option α → Db → Prop} {db : Db}
    (h : ∀ o, o = readAt t db key → (o = none → Absent t db key) → post o db) :
    (t.get key).wp post db := by
  rw [TableOf.wp_get]
  intro _
  refine ⟨fun hn => h none (by simp [readAt, hn]) fun _ x hx hk => ?_,
    fun r hr a ha => h (some a) (by simp [readAt, hr, ha]) (by simp)⟩
  have := List.find?_eq_none.mp hn x hx
  simp [Table.hasKey, hk] at this

theorem Every.congr {α : Type} {t : TableOf α} {P : α → Prop} {db db' : Db}
    (hrows : db'.rows t.table.name = db.rows t.table.name) (h : t.Every P db) : t.Every P db' :=
  fun x hx => h x (hrows ▸ hx)

theorem Every.mono {α : Type} {t : TableOf α} {P Q : α → Prop} {db : Db} (h : t.Every P db)
    (hPQ : ∀ x ∈ db.rows t.table.name, ∀ a, t.ofRow x = some a → P a → Q a) : t.Every Q db :=
  fun x hx a ha => hPQ x hx a ha (h x hx a ha)

theorem apart_onRows (o : Op) (rows : List Row) (h : Apart o.table rows) : Apart o.table (o.onRows rows).2 := by
  cases o <;> simp only [Op.table] at h ⊢
  case get t k => exact h
  case scan s => exact h
  case insert t r =>
    simp only [Op.onRows]
    split
    · exact h
    · next hc =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at hc
      unfold Apart
      rw [((t.insertSorted_perm r rows).map _).nodup_iff, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h⟩
      obtain ⟨x, hx, hk⟩ := List.mem_map.mp hm
      have := hc.1 x hx
      simp [Table.hasKey, hk] at this
  case update t r =>
    simp only [Op.onRows]
    split
    · exact h
    · unfold Apart
      have e : rows.map (fun x => t.keyOf (if t.hasKey (t.keyOf r) x = true then r else x))
          = rows.map t.keyOf := by
        apply List.map_congr_left
        intro x _
        split
        · next hk => simp only [Table.hasKey, beq_iff_eq] at hk; exact hk.symm
        · rfl
      rw [List.map_map]
      exact (show (rows.map (t.keyOf ∘ fun x => if t.hasKey (t.keyOf r) x = true then r else x)) = rows.map t.keyOf from e) ▸ h
  case upsert t r =>
    simp only [Op.onRows]
    split
    · exact h
    · unfold Apart
      rw [((t.insertSorted_perm r _).map _).nodup_iff, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, (List.filter_sublist.map _).nodup h⟩
      obtain ⟨x, hx, hk⟩ := List.mem_map.mp hm
      have := (List.mem_filter.mp hx).2
      simp [Table.hasKey, hk] at this
  case delete t k => exact (List.filter_sublist.map _).nodup h

theorem apart_apply {t : Table} {o : Op} {db : Db} {r : o.Ret} {db' : Db} (h : o.apply db = .ok (r, db'))
    (ht : o.table.name = t.name → o.table = t) (ha : Apart t (db.rows t.name)) : Apart t (db'.rows t.name) := by
  rw [Op.rows_apply o h]
  split
  · next hc =>
    obtain rfl := ht hc.2.symm
    rw [← hc.2]
    exact apart_onRows _ _ ha
  · exact ha

/-! ## The reads of an acquire -/

theorem counter_wp {key : String} {post : Counter → Db → Prop} {db : Db}
    (h : ∀ c, c = (counterIn db key).getD { key, last := 0, served := 0 } →
      (counterIn db key = none → Absent counters db [.text key]) → post c db) :
    (counter key).wp post db := by
  unfold counter
  simp only [Txn.bind_eq, Txn.wp_bind, Txn.pure_eq]
  exact get_wp _ fun o ho hn => by subst ho; exact h _ rfl hn

theorem slotsOf_wp {key : String} :
    ∀ (xs : List Nat) {post : List (Int64 × Option Hold) → Db → Prop} {db : Db},
      post (xs.map fun i => (Int64.ofNat i, holdAt db key (Int64.ofNat i))) db →
      (xs.mapM fun i => do return (Int64.ofNat i, ← holds.get [.text key, .int (Int64.ofNat i)])).wp post db
  | [], post, db, h => by simpa [Txn.wp] using h
  | i :: xs, post, db, h => by
    simp only [List.mapM_cons, Txn.bind_eq, Txn.wp_bind, Txn.pure_eq]
    exact get_wp _ fun o ho _ => slotsOf_wp xs (by subst ho; simpa [Txn.wp, holdAt] using h)

/-- Every waiter of `key` is after `s`. -/
def Above (db : Db) (key : String) (s : Int64) : Prop :=
  waits.Every (fun w => w.key = key → s < w.ticket) db

theorem above_next {db : Db} {key : String} {s upto : Int64} (hs : s < upto) (h : Above db key s)
    {rows : List Row} (hsub : ∀ x ∈ rows, x ∈ db.rows waits.table.name)
    (hk : ∀ x ∈ rows, waits.table.keyOf x ≠ [.text key, .int (s + 1)]) {db' : Db}
    (hrows : db'.rows waits.table.name = rows) : Above db' key (s + 1) := by
  intro x hx w hw hkey
  rw [hrows] at hx
  have hlt := h x (hsub x hx) w hw hkey
  have hne : w.ticket ≠ s + 1 := fun he => hk x hx (by rw [waits_key hw, hkey, he])
  have h1 := succ_toInt hs
  rw [Int64.lt_iff_toInt_lt] at hlt ⊢
  have : w.ticket.toInt ≠ (s + 1).toInt := fun he => hne (Int64.toInt_inj.mp he)
  omega

theorem names_ne : holds.table.name ≠ waits.table.name ∧ holds.table.name ≠ counters.table.name ∧
    waits.table.name ≠ counters.table.name := by decide

theorem eq_of_nodup_map {α β : Type} {f : α → β} {x y : α} :
    ∀ {l : List α}, (l.map f).Nodup → x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, hx, _, _ => by cases hx
  | a :: l, hn, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with ex | lx <;> rcases List.mem_cons.mp hy with ey | ly
    · rw [ex, ey]
    · rw [ex] at he; exact absurd (he ▸ List.mem_map_of_mem ly) hn.1
    · rw [ey] at he; exact absurd (he.symm ▸ List.mem_map_of_mem lx) hn.1
    · exact eq_of_nodup_map hn.2 lx ly he

/-- Every waiter live at `now_ms` in `db` is a row of `db'`. -/
def LiveIn (db : Db) (now_ms : Int64) (db' : Db) : Prop :=
  ∀ x ∈ db.rows waits.table.name, ∀ w, waits.ofRow x = some w → now_ms < w.expires_ms →
    x ∈ db'.rows waits.table.name

theorem skip_wp {key : String} {upto now_ms : Int64} :
    ∀ (fuel : Nat) (s : Int64) {db : Db} {post : Int64 → Db → Prop}, Above db key s →
      Apart waits.table (db.rows waits.table.name) →
      (∀ s' db', db'.rows holds.table.name = db.rows holds.table.name →
        db'.rows counters.table.name = db.rows counters.table.name →
        (db'.rows waits.table.name).Sublist (db.rows waits.table.name) →
        Above db' key s' → s ≤ s' → (s ≤ upto → s' ≤ upto) → LiveIn db now_ms db' → post s' db') →
      (skip key upto now_ms fuel s).wp post db
  | 0, s, db, post, ha, _, h =>
    h s db rfl rfl (List.Sublist.refl _) ha (Int64.le_refl _) id fun x hx _ _ _ => hx
  | fuel + 1, s, db, post, ha, hap, h => by
    unfold skip
    split
    · next hs =>
      have hle : s ≤ s + 1 := by
        rw [Int64.le_iff_toInt_le, succ_toInt hs]; omega
      have hup : s + 1 ≤ upto := by
        rw [Int64.le_iff_toInt_le, succ_toInt hs]; rw [Int64.lt_iff_toInt_lt] at hs; omega
      have next : ∀ db₁, Above db₁ key (s + 1) → db₁.rows holds.table.name = db.rows holds.table.name →
          db₁.rows counters.table.name = db.rows counters.table.name →
          (db₁.rows waits.table.name).Sublist (db.rows waits.table.name) → LiveIn db now_ms db₁ →
          (skip key upto now_ms fuel (s + 1)).wp post db₁ := fun db₁ ha₁ e1 e2 e3 e4 =>
        skip_wp fuel (s + 1) ha₁ (e3.map _ |>.nodup hap) fun s' db' f1 f2 f3 f4 f5 f6 f7 =>
          h s' db' (f1.trans e1) (f2.trans e2) (f3.trans e3) f4
            (Int64.le_trans hle f5) (fun _ => f6 hup) fun x hx w hw hl => f7 x (e4 x hx w hw hl) w hw hl
      simp only [Txn.bind_eq, Txn.wp_bind]
      refine get_wp _ fun o ho hn => ?_
      cases o with
      | none =>
        exact next db (above_next hs ha (fun _ hx => hx) (hn rfl) rfl) rfl rfl (List.Sublist.refl _)
          fun x hx _ _ _ => hx
      | some w =>
        simp only
        split
        · exact h s db rfl rfl (List.Sublist.refl _) ha (Int64.le_refl _) (fun _ => Int64.le_of_lt hs)
            fun x hx _ _ _ => hx
        · next hexp =>
          simp only [Txn.wp_bind, TableOf.wp_delete]
          intro b db₁ happ
          have hw := rows_delete happ
          obtain ⟨r, hr, hrw, hrk⟩ := readAt_mem ho.symm
          refine next db₁ (above_next hs ha (rows := waits.table.without _ _) ?_ ?_ hw)
            (rows_other happ names_ne.1) (rows_other happ (Ne.symm names_ne.2.2)) ?_ ?_
          · exact fun x hx => (List.mem_filter.mp hx).1
          · intro x hx hk
            simpa [Table.without, Table.hasKey, hk] using (List.mem_filter.mp hx).2
          · rw [hw]; exact List.filter_sublist
          · intro x hx wx hwx hl
            rw [hw]
            refine List.mem_filter.mpr ⟨hx, ?_⟩
            by_cases hk : waits.table.keyOf x = [.text key, .int (s + 1)]
            · have hxr : x = r := eq_of_nodup_map hap hx hr (hk.trans hrk.symm)
              subst hxr
              rw [hrw] at hwx
              cases hwx
              exact absurd hl hexp
            · simp [Table.hasKey, hk]
    · next hs =>
      exact h s db rfl rfl (List.Sublist.refl _) ha (Int64.le_refl _) (fun hle => hle) fun x hx _ _ _ => hx

/-! ## The counter written last -/

theorem counter_keyOf (c : Counter) : counters.table.keyOf (counters.toRow c) = [.text c.key] :=
  counters_key (counters.ofRow_toRow c)

theorem counterIn_upsert {c : Counter} {db : Db} {b : Bool} {db' : Db}
    (h : (Op.upsert counters.table (counters.toRow c)).apply db = .ok (b, db')) (k : String) :
    counterIn db' k = if c.key = k then some c else counterIn db k := by
  simp only [counterIn, readAt_upsert counters rfl h, counter_keyOf]
  by_cases hk : c.key = k <;> simp [hk]

theorem counterIn_congr {db db' : Db} (h : db'.rows counters.table.name = db.rows counters.table.name)
    (k : String) : counterIn db' k = counterIn db k := by
  simp only [counterIn, readAt, h]

/-- What a hold must be for the counter `c'` of `K` to be written and the others kept. -/
def HoldOk (f : String → Option Counter) (K : String) (c' : Counter) (h : Hold) : Prop :=
  if h.key = K then h.token ≤ c'.served else (f h.key).any (h.token ≤ ·.served) = true

def WaitOk (f : String → Option Counter) (K : String) (c' : Counter) (w : Wait) : Prop :=
  if w.key = K then c'.served < w.ticket ∧ w.ticket ≤ c'.last
  else (f w.key).any (fun c => c.served < w.ticket && w.ticket ≤ c.last) = true

/-- A database on which writing `c'` as the counter of `K` gives one the invariant holds of. -/
def Good (slots : String → Nat) (f : String → Option Counter) (K : String) (c' : Counter) (db : Db) : Prop :=
  Bounded slots db ∧ holds.Every (HoldOk f K c') db ∧ waits.Every (WaitOk f K c') db ∧ Ordered db ∧
    Distinct db ∧ c'.served ≤ c'.last

theorem upsert_keeps {slots : String → Nat} {db₀ : Db} {c' : Counter} {db : Db}
    {b : Bool} {db' : Db} (hf : ∀ k, counterIn db k = counterIn db₀ k)
    (hg : Good slots (counterIn db₀) c'.key c' db)
    (hge : ∀ c, counterIn db₀ c'.key = some c → c.last ≤ c'.last ∧ c.served ≤ c'.served)
    (happ : (Op.upsert counters.table (counters.toRow c')).apply db = .ok (b, db')) :
    Inv slots db' ∧ Grows db₀ db' := by
  obtain ⟨hB, hH, hW, hO, hA, hc⟩ := hg
  have e1 := rows_other happ names_ne.2.1
  have e2 := rows_other happ names_ne.2.2
  refine ⟨⟨Every.congr e1 hB, ?_, ?_, TableOf.Every.upsert counters hO hc happ, by
    unfold Distinct; rw [e1, e2]; exact hA⟩, fun k c hk => ?_⟩
  · refine Every.congr e1 (Every.mono hH fun _ _ h _ hok => ?_)
    rw [counterIn_upsert happ, hf]
    unfold HoldOk at hok
    split at hok
    · next hk => simp [hk, hok]
    · next hk => simp [Ne.symm hk, hok]
  · refine Every.congr e2 (Every.mono hW fun _ _ w _ hok => ?_)
    rw [counterIn_upsert happ, hf]
    unfold WaitOk at hok
    split at hok
    · next hk => simp [hk, hok]
    · next hk => simp [Ne.symm hk, hok]
  · rw [counterIn_upsert happ, hf]
    by_cases hkk : c'.key = k
    · subst hkk; exact ⟨c', by simp, hge c hk⟩
    · exact ⟨c, by simp [hkk, hk], Int64.le_refl _, Int64.le_refl _⟩

theorem grows_congr {db₀ db : Db} (h : db.rows counters.table.name = db₀.rows counters.table.name) :
    Grows db₀ db := fun k c hk => ⟨c, by rw [counterIn_congr h, hk], Int64.le_refl _, Int64.le_refl _⟩

theorem getD_of {db : Db} {K : String} {c : Counter} (h : counterIn db K = some c) :
    (counterIn db K).getD { key := K, last := 0, served := 0 } = c := by simp [h]

/-- The counter an acquire read, and what the invariant says of the rows of its key. -/
theorem read_counter {slots : String → Nat} {db : Db} {K : String} (hI : Inv slots db) :
    let c := (counterIn db K).getD { key := K, last := 0, served := 0 }
    c.key = K ∧ c.served ≤ c.last ∧ holds.Every (fun h => h.key = K → h.token ≤ c.served) db ∧
      waits.Every (fun w => w.key = K → c.served < w.ticket ∧ w.ticket ≤ c.last) db := by
  obtain ⟨-, hH, hW, hO, -⟩ := hI
  cases hc : counterIn db K with
  | none =>
    refine ⟨rfl, Int64.le_refl _, fun x hx h hh hk => ?_, fun x hx w hw hk => ?_⟩
    · have := hH x hx h hh; simp only at this; rw [hk, hc] at this; simp at this
    · have := hW x hx w hw; simp only at this; rw [hk, hc] at this; simp at this
  | some c =>
    obtain ⟨x, hx, hxc, hkx⟩ := readAt_mem hc
    refine ⟨?_, hO x hx c hxc, fun y hy h hh hk => ?_, fun y hy w hw hk => ?_⟩
    · have := counters_key hxc; rw [hkx] at this; simpa using this.symm
    · have := hH y hy h hh; simp only at this; rw [hk, hc] at this; simpa using this
    · have := hW y hy w hw; simp only at this; rw [hk, hc] at this; simpa using this

theorem good_start {slots : String → Nat} {db₀ db₁ : Db} {K : String} {c' : Counter} {s : Int64}
    (hI : Inv slots db₀)
    (e1 : db₁.rows holds.table.name = db₀.rows holds.table.name)
    (e3 : (db₁.rows waits.table.name).Sublist (db₀.rows waits.table.name))
    (ha : Above db₁ K s)
    (hserved : ((counterIn db₀ K).getD { key := K, last := 0, served := 0 }).served ≤ c'.served)
    (hw : ∀ t, s < t → t ≤ ((counterIn db₀ K).getD { key := K, last := 0, served := 0 }).last →
      c'.served < t ∧ t ≤ c'.last)
    (hord : c'.served ≤ c'.last) (hO : Ordered db₁) :
    Good slots (counterIn db₀) K c' db₁ := by
  obtain ⟨_, _, hHK, hWK⟩ := read_counter (K := K) hI
  obtain ⟨hB, hH, hW, -, hA⟩ := hI
  have e3m : ∀ x ∈ db₁.rows waits.table.name, x ∈ db₀.rows waits.table.name := fun _ hx => e3.subset hx
  refine ⟨Every.congr e1 hB, Every.congr e1 (Every.mono hH fun x hx h hh hok => ?_),
    fun x hx w hw' => ?_, hO, ⟨by unfold Apart; rw [e1]; exact hA.1, (e3.map _).nodup hA.2⟩, hord⟩
  · unfold HoldOk
    split
    · next hk => exact Int64.le_trans (hHK x hx h hh hk) hserved
    · exact hok
  · unfold WaitOk
    split
    · next hk => exact hw _ (ha x hx w hw' hk) (hWK x (e3m x hx) w hw' hk).2
    · exact hW x (e3m x hx) w hw'

theorem lt_succ {a : Int64} (h : a ≠ Int64.maxValue) : a < a + 1 := by
  rw [Int64.lt_iff_toInt_lt, succ_toInt (ne_max_lt h)]; omega

theorem hold_keyOf (h : Hold) : holds.table.keyOf (holds.toRow h) = [.text h.key, .int h.slot] :=
  holds_key (holds.ofRow_toRow h)

theorem grantAt_keeps {slots : String → Nat} {db₀ db : Db} {key holder : String} {slot token expires_ms : Int64}
    {c : Counter} (hf : ∀ k, counterIn db k = counterIn db₀ k) (hkey : c.key = key)
    (hg : Good slots (counterIn db₀) key { c with served := token } db)
    (hge : ∀ c₀, counterIn db₀ key = some c₀ → c₀.last ≤ c.last ∧ c₀.served ≤ token)
    (hslot : slot ∈ (List.range (slots key)).map Int64.ofNat) :
    (grantAt key holder slot token expires_ms c).wp
      (fun a db' => Inv slots db' ∧ Grows db₀ db' ∧ a = .granted ⟨key, slot, token⟩ ∧
        db'.rows waits.table.name = db.rows waits.table.name ∧
        (∃ h, holdAt db' key slot = some h ∧ h.token = token) ∧
        counterIn db' key = some { c with served := token }) db := by
  unfold grantAt
  simp only [Txn.bind_eq, Txn.wp_bind, TableOf.wp_upsert, Txn.pure_eq, Txn.wp_pure]
  intro b db₁ h₁ b' db₂ h₂
  subst hkey
  obtain ⟨hB, hH, hW, hO, hA, hc⟩ := hg
  have e2 := rows_other h₁ (Ne.symm names_ne.1)
  have e3 := rows_other h₁ (Ne.symm names_ne.2.1)
  have hu := upsert_keeps (db₀ := db₀) (fun k => (counterIn_congr e3 k).trans (hf k))
    ⟨TableOf.Every.upsert holds hB hslot h₁, TableOf.Every.upsert holds hH (a := ⟨c.key, slot, token, holder, expires_ms⟩) (by simp [HoldOk]) h₁,
      Every.congr e2 hW, Every.congr e3 hO,
      ⟨apart_apply h₁ (fun _ => rfl) hA.1, by unfold Apart; rw [e2]; exact hA.2⟩, hc⟩ hge h₂
  refine ⟨hu.1, hu.2, trivial, (rows_other h₂ names_ne.2.2).trans e2, ⟨⟨c.key, slot, token, holder, expires_ms⟩, ?_, rfl⟩, ?_⟩
  · simp only [holdAt]
    rw [readAt_other holds h₂ names_ne.2.1, readAt_upsert holds rfl h₁, hold_keyOf]
    simp
  · rw [counterIn_upsert h₂]; simp

/-- What an acquire leaves: the invariant, no counter gone back, a grant as `Granted` says, and
every live waiter but the one it grants. -/
def AcqPost (slots : String → Nat) (db : Db) (key : String) (now_ms : Int64) (a : Acquired) (db' : Db) : Prop :=
  Inv slots db' ∧ Grows db db' ∧ Granted db key now_ms db' a ∧ KeepsLive db now_ms a db'

theorem keeps_of {db db₁ db' : Db} {now_ms : Int64} {a : Acquired} (hl : LiveIn db now_ms db₁)
    (hk : ∀ y ∈ db₁.rows waits.table.name, ∃ z ∈ db'.rows waits.table.name,
      waits.table.keyOf z = waits.table.keyOf y) : KeepsLive db now_ms a db' :=
  fun x hx w hw hlive => .inl (hk x (hl x hx w hw hlive))

theorem kept_refl {db db' : Db} (h : db'.rows waits.table.name = db.rows waits.table.name) :
    ∀ y ∈ db.rows waits.table.name, ∃ z ∈ db'.rows waits.table.name, waits.table.keyOf z = waits.table.keyOf y :=
  fun y hy => ⟨y, h ▸ hy, rfl⟩

theorem kept_insert {r : Row} {db : Db} {b : Bool} {db' : Db}
    (h : (Op.insert waits.table r).apply db = .ok (b, db')) :
    ∀ y ∈ db.rows waits.table.name, y ∈ db'.rows waits.table.name := by
  intro y hy
  rw [Op.rows_apply _ h]
  simp only [Op.writes, Op.table, true_and, ↓reduceIte]
  rcases Op.insert_rows waits.table r (db.rows waits.table.name) with he | ⟨hp, -⟩
  · rw [he]; exact hy
  · exact hp.mem_iff.mpr (List.mem_cons_of_mem _ hy)

theorem kept_update {r : Row} {db : Db} {b : Bool} {db' : Db}
    (h : (Op.update waits.table r).apply db = .ok (b, db')) :
    ∀ y ∈ db.rows waits.table.name, ∃ z ∈ db'.rows waits.table.name, waits.table.keyOf z = waits.table.keyOf y := by
  intro y hy
  rw [Op.rows_apply _ h]
  simp only [Op.writes, Op.table, true_and, ↓reduceIte]
  rcases Op.update_rows waits.table r (db.rows waits.table.name) with he | he
  · rw [he]; exact ⟨y, hy, rfl⟩
  · rw [he]
    refine ⟨if waits.table.hasKey (waits.table.keyOf r) y then r else y, List.mem_map_of_mem hy, ?_⟩
    split
    · next hk => simp only [Table.hasKey, beq_iff_eq] at hk; exact hk.symm
    · rfl

theorem free_spec {now_ms : Int64} {xs : List Nat} {db : Db} {key : String} {slot : Int64}
    (h : free now_ms (xs.map fun i => (Int64.ofNat i, holdAt db key (Int64.ofNat i))) = some slot) :
    (holdAt db key slot).all (·.expires_ms ≤ now_ms) = true := by
  simp only [free, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hpred := List.find?_some hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  simpa using hpred

theorem free_mem {now_ms : Int64} {xs : List Nat} {g : Nat → Option Hold} {slot : Int64}
    (h : free now_ms (xs.map fun i => (Int64.ofNat i, g i)) = some slot) : slot ∈ xs.map Int64.ofNat := by
  simp only [free, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  exact List.mem_map_of_mem hi

theorem range_sub {n m : Nat} (h : n ≤ m) {slot : Int64} (hs : slot ∈ (List.range n).map Int64.ofNat) :
    slot ∈ (List.range m).map Int64.ofNat := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  exact List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi) h))

theorem toInt_le {a b : Int64} : a ≤ b ↔ a.toInt ≤ b.toInt := Int64.le_iff_toInt_le
theorem toInt_lt {a b : Int64} : a < b ↔ a.toInt < b.toInt := Int64.lt_iff_toInt_lt

theorem take_keeps {cfg : Config} {slots : String → Nat} {key holder : String} {n : Nat}
    {expires_ms now_ms : Int64} {queue : Bool} {db : Db} (hI : Inv slots db) (hn : n ≤ slots key)
    (hmax : ((counterIn db key).getD { key, last := 0, served := 0 }).last ≠ Int64.maxValue) :
    (take cfg key holder expires_ms now_ms queue ((counterIn db key).getD { key, last := 0, served := 0 })
      ((List.range n).map fun i => (Int64.ofNat i, holdAt db key (Int64.ofNat i)))).wp
      (AcqPost slots db key now_ms) db := by
  obtain ⟨hkey, hord, -, hWK⟩ := read_counter (K := key) hI
  have hge : ∀ c₀, counterIn db key = some c₀ → (counterIn db key).getD { key, last := 0, served := 0 } = c₀ :=
    fun _ h => getD_of h
  generalize hc : (counterIn db key).getD { key, last := 0, served := 0 } = c at *
  have hsucc := succ_toInt (ne_max_lt hmax)
  have hO := hI.2.2.2.1
  unfold take
  simp only [Txn.bind_eq, Txn.wp_bind]
  refine skip_wp _ _ (fun x hx w hw hk => (hWK x hx w hw hk).1) hI.2.2.2.2.2
    fun s db₁ e1 e2 e3 ha hle hup e4 => ?_
  have hup := hup hord
  have hO₁ : Ordered db₁ := Every.congr e2 hO
  have hf₁ : ∀ k, counterIn db₁ k = counterIn db k := counterIn_congr e2
  rw [toInt_le] at hle hup hord
  split
  · next slot hslot =>
    split at hslot
    · next hs =>
      subst hs
      refine Txn.wp_mono (grantAt_keeps hf₁ hkey ?_ ?_ (range_sub hn (free_mem hslot)))
        fun a db' ⟨h1, h2, h3, hw', ⟨hold, hh, ht⟩, hc'⟩ => ⟨h1, h2, ?_, keeps_of e4 (kept_refl hw')⟩
      · refine good_start hI e1 e3 ha ?_ ?_ ?_ hO₁ <;> simp only [toInt_le, toInt_lt, hc]
        · omega
        · intro t h1 h2; omega
        · omega
      · intro c₀ h₀; rw [← hge c₀ h₀]; simp only [toInt_le]; omega
      · subst h3
        exact ⟨rfl, by simp only [hc, toInt_lt]; omega, free_spec hslot, ⟨hold, hh, ht⟩, _, hc',
          Int64.le_refl _⟩
    · cases hslot
  · split
    · txn_wp
      intro b db₂ h₂ b' db₃ h₃
      have g := good_start (c' := { key, last := c.last + 1, served := s }) hI e1 e3 ha
        (by simp only [toInt_le, hc]; omega) (by simp only [toInt_le, toInt_lt, hc]; intro t h1 h2; omega)
        (by simp only [toInt_le]; omega) hO₁
      obtain ⟨hB, hH, hW, -, hA, hcs⟩ := g
      have e1' := rows_other h₂ names_ne.1
      have e3' := rows_other h₃ names_ne.2.2
      refine (fun hu => ⟨hu.1, hu.2, trivial, keeps_of e4 fun y hy => ⟨y, e3' ▸ kept_insert h₂ y hy, rfl⟩⟩)
        (upsert_keeps (db₀ := db)
        (fun k => (counterIn_congr (rows_other h₂ (Ne.symm names_ne.2.2)) k).trans (hf₁ k)) ⟨Every.congr e1' hB,
          Every.congr e1' hH, TableOf.Every.insert waits hW ?_ h₂,
          Every.congr (rows_other h₂ (Ne.symm names_ne.2.2)) hO₁,
          ⟨by unfold Apart; rw [e1']; exact hA.1, apart_apply h₂ (fun _ => rfl) hA.2⟩, hcs⟩
        (fun c₀ h₀ => ?_) h₃)
      · simp only [WaitOk, ↓reduceIte, toInt_le, toInt_lt]
        omega
      · rw [← hge c₀ h₀]; simp only [toInt_le]; omega
    · txn_wp
      intro b db₂ h₂
      refine (fun hu => ⟨hu.1, hu.2, trivial, keeps_of e4 (kept_refl (rows_other h₂ names_ne.2.2))⟩)
        (upsert_keeps (db₀ := db) hf₁ ?_ (fun c₀ h₀ => ?_) h₂)
      · rw [show ({ c with served := s } : Counter).key = key from hkey]
        refine good_start hI e1 e3 ha ?_ ?_ ?_ hO₁ <;> simp only [toInt_le, toInt_lt, hc]
        · omega
        · intro t h1 h2; omega
        · omega
      · have h₀ : counterIn db key = some c₀ := by rwa [hkey] at h₀
        rw [← hge c₀ h₀]; simp only [toInt_le]; omega

theorem readAt_key_waits {db : Db} {k : String} {t : Int64} {w : Wait}
    (h : readAt waits db [.text k, .int t] = some w) : w.key = k ∧ w.ticket = t := by
  obtain ⟨x, -, hx, hk⟩ := readAt_mem h
  rw [waits_key hx] at hk
  simpa using hk

theorem turn_keeps {cfg : Config} {slots : String → Nat} {key holder : String} {n : Nat}
    {ticket expires_ms now_ms : Int64} {db : Db} (hI : Inv slots db) (hn : n ≤ slots key) :
    (turn cfg key holder ticket expires_ms now_ms ((counterIn db key).getD { key, last := 0, served := 0 })
      ((List.range n).map fun i => (Int64.ofNat i, holdAt db key (Int64.ofNat i)))).wp
      (AcqPost slots db key now_ms) db := by
  obtain ⟨hkey, hord, -, hWK⟩ := read_counter (K := key) hI
  have hge : ∀ c₀, counterIn db key = some c₀ → (counterIn db key).getD { key, last := 0, served := 0 } = c₀ :=
    fun _ h => getD_of h
  generalize hc : (counterIn db key).getD { key, last := 0, served := 0 } = c at *
  have hO := hI.2.2.2.1
  have same : AcqPost slots db key now_ms .lost db :=
    ⟨hI, grows_congr rfl, trivial, keeps_of (fun x hx _ _ _ => hx) (kept_refl rfl)⟩
  unfold turn
  simp only [Txn.bind_eq, Txn.wp_bind]
  refine get_wp _ fun o ho _ => ?_
  cases o with
  | none => exact same
  | some w =>
    obtain ⟨hwk, hwt⟩ := readAt_key_waits ho.symm
    simp only
    split
    · next hok =>
      obtain ⟨-, hlt, hlast⟩ := hok
      have hpred := pred_toInt hlt
      rw [toInt_lt] at hlt; rw [toInt_le] at hlast
      have hstart : c.served ≤ ticket - 1 := by rw [toInt_le]; omega
      rw [Txn.wp_bind]
      refine skip_wp _ _ (fun x hx w hw hk => (hWK x hx w hw hk).1) hI.2.2.2.2.2
        fun s db₁ e1 e2 e3 ha hle hup e4 => ?_
      have hup := hup hstart
      have hO₁ : Ordered db₁ := Every.congr e2 hO
      have hf₁ : ∀ k, counterIn db₁ k = counterIn db k := counterIn_congr e2
      rw [toInt_le] at hle hup
      split
      · next slot hslot =>
        split at hslot
        · next hs =>
          subst hs
          simp only [TableOf.wp_delete, Txn.wp_bind]
          intro b db₂ h₂
          have e1' := rows_other h₂ names_ne.1
          have e2' := rows_other h₂ (Ne.symm names_ne.2.2)
          have hw₂ := rows_delete h₂
          have ha₂ : Above db₂ key ticket := by
            have := above_next (s := ticket - 1) (upto := ticket) (by rw [toInt_lt]; omega) ha
              (rows := waits.table.without _ _) (fun x hx => (List.mem_filter.mp hx).1)
              (fun x hx hk => by
                simp only [Int64.sub_add_cancel] at hk
                simpa [Table.without, Table.hasKey, hk] using (List.mem_filter.mp hx).2) hw₂
            simpa using this
          have hsub : (db₂.rows waits.table.name).Sublist (db.rows waits.table.name) := by
            rw [hw₂]; exact List.filter_sublist.trans e3
          refine Txn.wp_mono (grantAt_keeps (fun k => (counterIn_congr e2' k).trans (hf₁ k)) hkey ?_ ?_
            (range_sub hn (free_mem hslot))) fun a db' ⟨h1, h2, h3, hw', ⟨hold, hh, ht⟩, hc'⟩ =>
              ⟨h1, h2, ?_, fun x hx wx hwx hl => ?_⟩
          · refine good_start hI (e1'.trans e1) hsub ha₂ ?_ ?_ ?_ (Every.congr e2' hO₁) <;>
              simp only [toInt_le, toInt_lt, hc]
            · omega
            · intro t h1 h2; omega
            · omega
          · intro c₀ h₀; rw [← hge c₀ h₀]; simp only [toInt_le]; omega
          · subst h3
            exact ⟨rfl, by simp only [hc, toInt_lt]; omega, free_spec hslot, ⟨hold, hh, ht⟩, _, hc',
              Int64.le_refl _⟩
          · have hx₁ := e4 x hx wx hwx hl
            by_cases hk : waits.table.keyOf x = [.text key, .int ticket]
            · subst h3
              right
              rw [waits_key hwx] at hk
              simp only [List.cons.injEq, Value.text.injEq, Value.int.injEq, and_true] at hk
              exact ⟨hk.1.symm, hk.2.symm⟩
            · left
              refine ⟨x, ?_, rfl⟩
              rw [hw', hw₂]
              exact List.mem_filter.mpr ⟨hx₁, by simp [Table.hasKey, hk]⟩
        · cases hslot
      · txn_wp
        intro b db₂ h₂ b' db₃ h₃
        have e1' := rows_other h₂ names_ne.1
        have e2' := rows_other h₂ (Ne.symm names_ne.2.2)
        have e3' := rows_other h₃ names_ne.2.2
        have g := good_start (c' := { c with served := s }) hI e1 e3 ha
          (by simp only [toInt_le, hc]; omega) (by simp only [toInt_le, toInt_lt, hc]; intro t h1 h2; omega)
          (by simp only [toInt_le]; omega) hO₁
        obtain ⟨hB, hH, hW, -, hA, hcs⟩ := g
        refine (fun hu => ⟨hu.1, hu.2, trivial, keeps_of e4 fun y hy => ?_⟩) (upsert_keeps (db₀ := db)
          (fun k => (counterIn_congr e2' k).trans (hf₁ k)) ?_ (fun c₀ h₀ => ?_) h₃)
        · rw [show ({ c with served := s } : Counter).key = key from hkey]
          refine ⟨Every.congr e1' hB, Every.congr e1' hH, TableOf.Every.update waits hW ?_ h₂,
            Every.congr e2' hO₁, ⟨by unfold Apart; rw [e1']; exact hA.1, apart_apply h₂ (fun _ => rfl) hA.2⟩, hcs⟩
          simp only [WaitOk, hwk, hwt, ↓reduceIte, toInt_le, toInt_lt]
          omega
        · have h₀ : counterIn db key = some c₀ := by rwa [hkey] at h₀
          rw [← hge c₀ h₀]; simp only [toInt_le]; omega
        · obtain ⟨z, hz, hzk⟩ := kept_update h₂ y hy
          exact ⟨z, e3' ▸ hz, hzk⟩
    · exact same

theorem own_mem {holder : String} {now_ms : Int64} {db : Db} {key : String} {xs : List Nat} {h : Hold}
    (hown : own holder now_ms (xs.map fun i => (Int64.ofNat i, holdAt db key (Int64.ofNat i))) = some h) :
    ∃ x ∈ db.rows holds.table.name, holds.ofRow x = some h := by
  simp only [own, List.findSome?_map] at hown
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hown
  simp only [Function.comp, Option.filter_eq_some_iff] at hi
  obtain ⟨x, hx, hxh, -⟩ := readAt_mem hi.1
  exact ⟨x, hx, hxh⟩

theorem extend_keeps {slots : String → Nat} {db : Db} {h : Hold} (hI : Inv slots db)
    (hh : ∃ x ∈ db.rows holds.table.name, holds.ofRow x = some h) (expires_ms : Int64) :
    (holds.update { h with expires_ms }).wp
      (fun _ db' => Inv slots db' ∧ Grows db db' ∧ db'.rows waits.table.name = db.rows waits.table.name) db := by
  obtain ⟨hB, hH, hW, hO, hA⟩ := hI
  obtain ⟨x, hx, hxh⟩ := hh
  rw [TableOf.wp_update]
  intro b db' happ
  have e2 := rows_other happ (Ne.symm names_ne.1)
  have e3 := rows_other happ (Ne.symm names_ne.2.1)
  have hf := counterIn_congr e3
  refine ⟨⟨TableOf.Every.update holds hB (a := { h with expires_ms }) (hB x hx h hxh) happ, ?_, ?_,
    Every.congr e3 hO, ⟨apart_apply happ (fun _ => rfl) hA.1, by unfold Apart; rw [e2]; exact hA.2⟩⟩,
    grows_congr e3, e2⟩
  · have := TableOf.Every.update holds hH (a := { h with expires_ms }) (hH x hx h hxh) happ
    exact Every.mono this fun _ _ _ _ hp => by simpa only [hf] using hp
  · exact Every.mono (Every.congr e2 hW) fun _ _ _ _ hp => by simpa only [hf] using hp

/-- **An acquire keeps the invariant**, of a key whose acquires ask for at most `slots key`; no
counter goes back, and a grant is as `Granted` says. -/
theorem acquire_keeps {cfg : Config} {slots : String → Nat} {key holder : String} {n ttl_ms : Nat}
    {now_ms : Int64} {mode : Mode} {db : Db} (hn : n ≤ slots key) (hI : Inv slots db) :
    (acquire cfg key holder n ttl_ms now_ms mode).wp (AcqPost slots db key now_ms) db := by
  unfold acquire
  simp only [Txn.bind_eq, Txn.pure_eq]
  rw [Txn.wp_ite]
  split
  · simp [Txn.wp_bind, Txn.wp_abort]
  · rw [Txn.wp_bind]
    refine counter_wp fun c hc _ => ?_
    rw [Txn.wp_ite]
    split
    · simp [Txn.wp_bind, Txn.wp_abort]
    · next hmax =>
      subst hc
      rw [Txn.wp_bind]
      refine slotsOf_wp _ ?_
      split
      · next h hown =>
        rw [Txn.wp_bind]
        exact Txn.wp_mono (extend_keeps hI (own_mem hown) _) fun _ _ h =>
          ⟨h.1, h.2.1, trivial, keeps_of (fun x hx _ _ _ => hx) (kept_refl h.2.2)⟩
      · split
        · exact take_keeps hI hn hmax
        · exact take_keeps hI hn hmax
        · exact turn_keeps hI hn

theorem current_wp {g : Grant} {now_ms : Int64} {post : Option Hold → Db → Prop} {db : Db}
    (h : post ((holdAt db g.key g.slot).filter fun h => h.token == g.token && decide (now_ms < h.expires_ms)) db) :
    (current g now_ms).wp post db := by
  unfold current
  simp only [Txn.bind_eq, Txn.wp_bind, Txn.pure_eq]
  exact get_wp _ fun o ho _ => by subst ho; exact h

theorem holdAt_mem {db : Db} {k : String} {slot : Int64} {h : Hold} (hh : holdAt db k slot = some h) :
    ∃ x ∈ db.rows holds.table.name, holds.ofRow x = some h := by
  obtain ⟨x, hx, hxh, -⟩ := readAt_mem hh
  exact ⟨x, hx, hxh⟩

theorem renew_keeps {cfg : Config} {slots : String → Nat} {g : Grant} {ttl_ms : Nat} {now_ms : Int64}
    {db : Db} (hI : Inv slots db) :
    (renew cfg g ttl_ms now_ms).wp (fun _ db' => Inv slots db' ∧ Grows db db') db := by
  unfold renew
  simp only [Txn.bind_eq, Txn.pure_eq]
  rw [Txn.wp_ite]
  split
  · simp [Txn.wp_bind, Txn.wp_abort]
  · rw [Txn.wp_bind]
    refine current_wp ?_
    split
    · next h hh =>
      obtain ⟨hh, -⟩ := Option.filter_eq_some_iff.mp hh
      exact Txn.wp_mono (extend_keeps hI (holdAt_mem hh) _) fun _ _ h => ⟨h.1, h.2.1⟩
    · exact ⟨hI, grows_congr rfl⟩

theorem release_keeps {slots : String → Nat} {g : Grant} {db : Db} (hI : Inv slots db) :
    (release g).wp (fun _ db' => Inv slots db' ∧ Grows db db') db := by
  unfold release
  simp only [Txn.bind_eq, Txn.pure_eq, Txn.wp_bind]
  refine get_wp _ fun o _ _ => ?_
  cases o with
  | none => exact ⟨hI, grows_congr rfl⟩
  | some h =>
    simp only
    split
    · rw [TableOf.wp_delete]
      intro b db' happ
      obtain ⟨hB, hH, hW, hO, hA⟩ := hI
      have e2 := rows_other happ (Ne.symm names_ne.1)
      have e3 := rows_other happ (Ne.symm names_ne.2.1)
      have hf := counterIn_congr e3
      refine ⟨⟨TableOf.Every.delete holds hB happ, ?_, ?_, Every.congr e3 hO,
        ⟨apart_apply happ (fun _ => rfl) hA.1, by unfold Apart; rw [e2]; exact hA.2⟩⟩, grows_congr e3⟩
      · exact Every.mono (TableOf.Every.delete holds hH happ) fun _ _ _ _ hp => by simpa only [hf] using hp
      · exact Every.mono (Every.congr e2 hW) fun _ _ _ _ hp => by simpa only [hf] using hp
    · exact ⟨hI, grows_congr rfl⟩

/-- Every request, at every context, from a database the invariant holds of, keeps it and moves
no counter back. -/
theorem handler_keeps (cfg : Config) (slots : String → Nat) (c : Handler.Ctx (handler cfg slots).ids)
    (q : Req) {db : Db} (hI : Inv slots db) :
    ((handler cfg slots).txnAt c q).wp (fun _ db' => Inv slots db' ∧ Grows db db') db := by
  cases q with
  | acquire key holder ttl_ms mode =>
    exact (Txn.wp_map _ _ _ _).mpr (Txn.wp_mono (acquire_keeps (Nat.le_refl _) hI) fun _ _ h => ⟨h.1, h.2.1⟩)
  | renew g ttl_ms => exact (Txn.wp_map _ _ _ _).mpr (renew_keeps hI)
  | release g => exact (Txn.wp_map _ _ _ _).mpr (release_keeps hI)

/-- **The leases' requests keep the invariant.** -/
theorem preserves (cfg : Config) (slots : String → Nat) : Preserves (handler cfg slots) (Inv slots) :=
  Preserves.of_wp fun c q _ hI => Txn.wp_mono (handler_keeps cfg slots c q hI) fun _ _ h => h.1

/-- **Tokens never go back.** No request moves a key's counter back: its last token and the
tickets it has served only grow. -/
theorem grows (cfg : Config) (slots : String → Nat) (c : Handler.Ctx (handler cfg slots).ids) (q : Req)
    {db : Db} {a : Ans} {db' : Db} (hI : Inv slots db) (hrun : ((handler cfg slots).txnAt c q).run db = .ok (a, db')) :
    Grows db db' :=
  ((Txn.wp_iff _ _ db).mp (handler_keeps cfg slots c q hI) a db' hrun).2

/-! ## What the invariant means -/

/-- The rows of the holds of `k`. -/
def holdsOf (db : Db) (k : String) : List Row :=
  (db.rows holds.table.name).filter fun x => (holds.ofRow x).any (·.key == k)

/-- **At most `slots k` holders.** A key has at most `slots k` holds, live or expired. -/
theorem holders_le {slots : String → Nat} {db : Db} (hI : Inv slots db) (k : String) :
    (holdsOf db k).length ≤ slots k := by
  obtain ⟨hB, -, -, -, hA⟩ := hI
  have hn : ((holdsOf db k).map holds.table.keyOf).Nodup :=
    (List.filter_sublist.map _).nodup hA.1
  have hsub : (holdsOf db k).map holds.table.keyOf ⊆
      (List.range (slots k)).map fun i => [Value.text k, .int (Int64.ofNat i)] := by
    intro key hkey
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hkey
    obtain ⟨hxr, hxk⟩ := List.mem_filter.mp hx
    cases hh : holds.ofRow x with
    | none => simp [hh] at hxk
    | some h =>
      simp only [hh, Option.any_some, beq_iff_eq] at hxk
      have hb := hB x hxr h hh
      simp only [hxk] at hb
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hb
      rw [holds_key hh]
      exact List.mem_map.mpr ⟨i, hi, by rw [he, hxk]⟩
  simpa using hn.length_le_of_subset hsub

/-- **First come, first served.** Every hold's token is below every waiter's ticket of its key:
no waiter is passed by one who came after it. -/
theorem served_in_order {slots : String → Nat} {db : Db} (hI : Inv slots db) {x y : Row} {h : Hold} {w : Wait}
    (hx : x ∈ db.rows holds.table.name) (hh : holds.ofRow x = some h)
    (hy : y ∈ db.rows waits.table.name) (hw : waits.ofRow y = some w) (hk : h.key = w.key) :
    h.token < w.ticket := by
  obtain ⟨-, hH, hW, -, -⟩ := hI
  have h1 := hH x hx h hh
  have h2 := hW y hy w hw
  simp only [hk] at h1
  cases hc : counterIn db w.key with
  | none => simp [hc] at h1
  | some c =>
    simp only [hc, Option.any_some, decide_eq_true_eq, Bool.and_eq_true] at h1 h2
    exact Int64.lt_of_le_of_lt h1 h2.1

/-- A grant's hold, current at `now_ms`. -/
def Current (db : Db) (g : Grant) (now_ms : Int64) : Prop :=
  ∃ h, holdAt db g.key g.slot = some h ∧ h.token = g.token ∧ now_ms < h.expires_ms

theorem wp_true {α : Type} (t : Txn α) (db : Db) : t.wp (fun _ _ => True) db :=
  (Txn.wp_iff _ _ _).mpr fun _ _ _ => trivial

/-- **Only a current token writes.** A transaction fenced by a grant that commits an answer from
its body ran on a database in which the grant's hold was current. -/
theorem fenced_current {α : Type} {g : Grant} {now_ms : Int64} {body : Txn α} {db : Db} {a : α} {db' : Db}
    (h : (fenced g now_ms body).run db = .ok (some a, db')) : Current db g now_ms := by
  have hwp : (fenced g now_ms body).wp (fun r _ => r.isSome → Current db g now_ms) db := by
    unfold fenced
    simp only [Txn.bind_eq, Txn.wp_bind, Txn.pure_eq]
    refine current_wp ?_
    split
    · next hold hcur =>
      obtain ⟨hh, hp⟩ := Option.filter_eq_some_iff.mp hcur
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      exact Txn.wp_mono (wp_true _ _) fun _ _ _ _ => ⟨hold, hh, hp⟩
    · simp [Txn.wp]
  exact (Txn.wp_iff _ _ db).mp hwp _ _ h rfl

/-- **A lease has one holder.** Of a key of one slot, a current grant's hold is the key's only
one: its token is the latest. -/
theorem lease_only {slots : String → Nat} {db : Db} (hI : Inv slots db) {g : Grant} {now_ms : Int64}
    (hone : slots g.key = 1) (hc : Current db g now_ms) {y : Row} (hy : y ∈ db.rows holds.table.name)
    {h' : Hold} (hh' : holds.ofRow y = some h') (hk : h'.key = g.key) : h'.token = g.token := by
  obtain ⟨hold, hat, htok, -⟩ := hc
  obtain ⟨hB, -, -, -, hA⟩ := hI
  obtain ⟨x, hx, hxh, hkx⟩ := readAt_mem hat
  rw [holds_key hxh] at hkx
  simp only [List.cons.injEq, Value.text.injEq, Value.int.injEq, and_true] at hkx
  have hs := hB x hx hold hxh
  have hs' := hB y hy h' hh'
  simp only [hkx.1, hone, hk] at hs hs'
  simp only [List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hs hs'
  have hxy : x = y := eq_of_nodup_map hA.1 hx hy (by rw [holds_key hxh, holds_key hh', hkx.1, hk, hs, hs'])
  subst hxy
  rw [hxh] at hh'
  cases hh'
  exact htok

/-- **A grant takes no live hold, its token is the key's newest, and it holds.** An acquire that
answers a grant from a database the invariant holds of grants a slot that no hold was live in at
`now_ms`, under a token after every token a hold of its key had; afterwards the slot holds that
token, and the key's counter has served it. -/
theorem acquire_granted {cfg : Config} {slots : String → Nat} {key holder : String} {n ttl_ms : Nat}
    {now_ms : Int64} {mode : Mode} {db : Db} {g : Grant} {db' : Db} (hn : n ≤ slots key) (hI : Inv slots db)
    (h : (acquire cfg key holder n ttl_ms now_ms mode).run db = .ok (.granted g, db')) :
    g.key = key ∧ (holdAt db key g.slot).all (·.expires_ms ≤ now_ms) = true ∧
      (∀ x ∈ db.rows holds.table.name, ∀ h, holds.ofRow x = some h → h.key = key → h.token < g.token) ∧
      (∃ h, holdAt db' key g.slot = some h ∧ h.token = g.token) ∧
      ∃ c, counterIn db' key = some c ∧ g.token ≤ c.served := by
  obtain ⟨-, -, ⟨hk, hlt, hfree, hheld, hserved⟩, -⟩ := (Txn.wp_iff _ _ db).mp (acquire_keeps hn hI) _ _ h
  obtain ⟨-, -, hHK, -⟩ := read_counter (K := key) hI
  exact ⟨hk, hfree, fun x hx h hh hkey => Int64.lt_of_le_of_lt (hHK x hx h hh hkey) hlt, hheld, hserved⟩

theorem Grows.trans {a b c : Db} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  intro k x hx
  obtain ⟨y, hy, h1, h2⟩ := h₁ k x hx
  obtain ⟨z, hz, h3, h4⟩ := h₂ k y hy
  exact ⟨z, hz, Int64.le_trans h1 h3, Int64.le_trans h2 h4⟩

/-- **Grants of a key come in the order of their tokens.** A grant, then any requests that move no
counter back (`grows`), then another grant of the same key: the second's token is greater. -/
theorem grants_increase {cfg : Config} {slots : String → Nat} {key holder holder' : String} {n n' ttl ttl' : Nat}
    {now now' : Int64} {mode mode' : Mode} {db₁ db₂ db₃ db₄ : Db} {g g' : Grant}
    (hn : n ≤ slots key) (hn' : n' ≤ slots key) (hI₁ : Inv slots db₁) (hI₃ : Inv slots db₃)
    (h₁ : (acquire cfg key holder n ttl now mode).run db₁ = .ok (.granted g, db₂)) (hg : Grows db₂ db₃)
    (h₂ : (acquire cfg key holder' n' ttl' now' mode').run db₃ = .ok (.granted g', db₄)) :
    g.token < g'.token := by
  obtain ⟨-, -, -, -, c, hc, hle⟩ := acquire_granted hn hI₁ h₁
  obtain ⟨-, -, ⟨-, hlt, -⟩, -⟩ := (Txn.wp_iff _ _ db₃).mp (acquire_keeps hn' hI₃) _ _ h₂
  obtain ⟨c', hc', -, hs⟩ := hg key c hc
  rw [hc'] at hlt
  exact Int64.lt_of_le_of_lt (Int64.le_trans hle hs) hlt

/-- **No waiter is skipped.** An acquire at `now_ms` from a database the invariant holds of leaves
every waiter live at `now_ms` queued, but the one it grants. -/
theorem acquire_keeps_waiters {cfg : Config} {slots : String → Nat} {key holder : String} {n ttl_ms : Nat}
    {now_ms : Int64} {mode : Mode} {db : Db} {a : Acquired} {db' : Db} (hn : n ≤ slots key) (hI : Inv slots db)
    (h : (acquire cfg key holder n ttl_ms now_ms mode).run db = .ok (a, db')) : KeepsLive db now_ms a db' :=
  ((Txn.wp_iff _ _ db).mp (acquire_keeps hn hI) _ _ h).2.2.2

/-- **A stale token changes nothing.** A fenced transaction that answers `none` leaves the
database as it was. -/
theorem fenced_stale {α : Type} {g : Grant} {now_ms : Int64} {body : Txn α} {db : Db} {db' : Db}
    (h : (fenced g now_ms body).run db = .ok (none, db')) : db' = db := by
  have hwp : (fenced g now_ms body).wp (fun r db' => r = none → db' = db) db := by
    unfold fenced
    simp only [Txn.bind_eq, Txn.wp_bind, Txn.pure_eq]
    refine current_wp ?_
    split
    · exact (Txn.wp_map _ _ _ _).mpr (Txn.wp_mono (wp_true _ _) fun _ _ _ h => by cases h)
    · simp [Txn.wp]
  exact (Txn.wp_iff _ _ db).mp hwp _ _ h rfl

end Lanes.Db.Leases
