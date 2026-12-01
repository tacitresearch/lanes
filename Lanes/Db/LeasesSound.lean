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

/-- The four, together. -/
def Inv (slots : String → Nat) (db : Db) : Prop :=
  Bounded slots db ∧ HoldsServed db ∧ WaitsQueued db ∧ Ordered db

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

theorem skip_wp {key : String} {upto now_ms : Int64} :
    ∀ (fuel : Nat) (s : Int64) {db : Db} {post : Int64 → Db → Prop}, Above db key s →
      (∀ s' db', db'.rows holds.table.name = db.rows holds.table.name →
        db'.rows counters.table.name = db.rows counters.table.name →
        (∀ x ∈ db'.rows waits.table.name, x ∈ db.rows waits.table.name) →
        Above db' key s' → s ≤ s' → (s ≤ upto → s' ≤ upto) → post s' db') →
      (skip key upto now_ms fuel s).wp post db
  | 0, s, db, post, ha, h => h s db rfl rfl (fun _ hx => hx) ha (Int64.le_refl _) id
  | fuel + 1, s, db, post, ha, h => by
    unfold skip
    split
    · next hs =>
      have hle : s ≤ s + 1 := by
        rw [Int64.le_iff_toInt_le, succ_toInt hs]; omega
      have hup : s + 1 ≤ upto := by
        rw [Int64.le_iff_toInt_le, succ_toInt hs]; rw [Int64.lt_iff_toInt_lt] at hs; omega
      have next : ∀ db₁, Above db₁ key (s + 1) → db₁.rows holds.table.name = db.rows holds.table.name →
          db₁.rows counters.table.name = db.rows counters.table.name →
          (∀ x ∈ db₁.rows waits.table.name, x ∈ db.rows waits.table.name) →
          (skip key upto now_ms fuel (s + 1)).wp post db₁ := fun db₁ ha₁ e1 e2 e3 =>
        skip_wp fuel (s + 1) ha₁ fun s' db' f1 f2 f3 f4 f5 f6 =>
          h s' db' (f1.trans e1) (f2.trans e2) (fun x hx => e3 x (f3 x hx)) f4
            (Int64.le_trans hle f5) fun _ => f6 hup
      simp only [Txn.bind_eq, Txn.wp_bind]
      refine get_wp _ fun o ho hn => ?_
      cases o with
      | none =>
        exact next db (above_next hs ha (fun _ hx => hx) (hn rfl) rfl) rfl rfl fun _ hx => hx
      | some w =>
        simp only
        split
        · exact h s db rfl rfl (fun _ hx => hx) ha (Int64.le_refl _) fun _ => Int64.le_of_lt hs
        · simp only [Txn.wp_bind, TableOf.wp_delete]
          intro b db₁ happ
          have hw := rows_delete happ
          refine next db₁ (above_next hs ha (rows := waits.table.without _ _) ?_ ?_ hw)
            (rows_other happ names_ne.1) (rows_other happ (Ne.symm names_ne.2.2)) ?_
          · exact fun x hx => (List.mem_filter.mp hx).1
          · intro x hx hk
            simpa [Table.without, Table.hasKey, hk] using (List.mem_filter.mp hx).2
          · rw [hw]; exact fun x hx => (List.mem_filter.mp hx).1
    · next hs =>
      exact h s db rfl rfl (fun _ hx => hx) ha (Int64.le_refl _) fun hle =>
        hle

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
    c'.served ≤ c'.last

theorem upsert_keeps {slots : String → Nat} {c' : Counter} {db : Db} {b : Bool} {db' : Db}
    (hg : Good slots (counterIn db) c'.key c' db)
    (happ : (Op.upsert counters.table (counters.toRow c')).apply db = .ok (b, db')) :
    Inv slots db' := by
  obtain ⟨hB, hH, hW, hO, hc⟩ := hg
  have e1 := rows_other happ names_ne.2.1
  have e2 := rows_other happ names_ne.2.2
  refine ⟨Every.congr e1 hB, ?_, ?_, TableOf.Every.upsert counters hO hc happ⟩
  · refine Every.congr e1 (Every.mono hH fun _ _ h _ hok => ?_)
    rw [counterIn_upsert happ]
    unfold HoldOk at hok
    split at hok
    · next hk => simp [hk, hok]
    · next hk => simp [Ne.symm hk, hok]
  · refine Every.congr e2 (Every.mono hW fun _ _ w _ hok => ?_)
    rw [counterIn_upsert happ]
    unfold WaitOk at hok
    split at hok
    · next hk => simp [hk, hok]
    · next hk => simp [Ne.symm hk, hok]

/-- The counter an acquire read, and what the invariant says of the rows of its key. -/
theorem read_counter {slots : String → Nat} {db : Db} {K : String} (hI : Inv slots db) :
    let c := (counterIn db K).getD { key := K, last := 0, served := 0 }
    c.key = K ∧ c.served ≤ c.last ∧ holds.Every (fun h => h.key = K → h.token ≤ c.served) db ∧
      waits.Every (fun w => w.key = K → c.served < w.ticket ∧ w.ticket ≤ c.last) db := by
  obtain ⟨-, hH, hW, hO⟩ := hI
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
    (e3 : ∀ x ∈ db₁.rows waits.table.name, x ∈ db₀.rows waits.table.name)
    (ha : Above db₁ K s)
    (hserved : ((counterIn db₀ K).getD { key := K, last := 0, served := 0 }).served ≤ c'.served)
    (hw : ∀ t, s < t → t ≤ ((counterIn db₀ K).getD { key := K, last := 0, served := 0 }).last →
      c'.served < t ∧ t ≤ c'.last)
    (hord : c'.served ≤ c'.last) (hO : Ordered db₁) :
    Good slots (counterIn db₀) K c' db₁ := by
  obtain ⟨_, _, hHK, hWK⟩ := read_counter (K := K) hI
  obtain ⟨hB, hH, hW, -⟩ := hI
  refine ⟨Every.congr e1 hB, Every.congr e1 (Every.mono hH fun x hx h hh hok => ?_),
    fun x hx w hw' => ?_, hO, hord⟩
  · unfold HoldOk
    split
    · next hk => exact Int64.le_trans (hHK x hx h hh hk) hserved
    · exact hok
  · unfold WaitOk
    split
    · next hk => exact hw _ (ha x hx w hw' hk) (hWK x (e3 x hx) w hw' hk).2
    · exact hW x (e3 x hx) w hw'

end Lanes.Db.Leases
