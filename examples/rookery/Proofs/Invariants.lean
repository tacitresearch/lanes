import Rookery.Domain
import Lanes.Proofs

/-! What the proofs of rookery's commands say of a step: `StepOk` (keeps `Valid`, removes no member)
and `SameOthers` (every other account's rows unchanged), with the lemmas that chain them. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

instance : apiKeysCodec.payload.Lawful := by unfold apiKeysCodec; infer_instance

variable (config : Config)

/-- `Valid`, each part said of the rows `get` finds: the form the step proofs take apart. -/
def Valid.Get (db : RookeryDb) : Prop :=
  ((∀ k w, db.windows.get k = some w → w.count.toInt ≤ config.maxPerWindow.toInt) ∧
    (∀ u r, db.failures.get u = some r → r.count.toInt ≤ config.maxFailures.toInt) ∧
    db.failures.size ≤ config.maxVisitors) ∧
  (∀ k p, db.posts.get k = some p → (db.members.get p.author).isSome = true) ∧
  (∀ k f, db.follows.get k = some f →
    (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true) ∧
  (∀ k m, db.members.get k = some m → m.name = k) ∧
  (∀ k s, db.sessions.get k = some s → s.id = k)

/-- `Valid` is `Valid.Get`: each `TableMap.Every` is a statement of every row `get` finds. -/
theorem valid_iff_get (db : RookeryDb) : Valid config db ↔ Valid.Get config db := by
  simp only [Valid, Bounded, WindowsWithin, FailuresBounded, FailuresCapped, PostsForeignKey,
    FollowsForeignKey, MembersKeyed, SessionsKeyed, Valid.Get, TableMap.every_iff_get,
    TableMap.everyEntry_iff_get]

/-- A window `Window.step` counts a post in is the account's own, and holds at most
`maxPerWindow` posts. -/
theorem Window.step_some {config : Config} {n : Name} {at_s : Int64} {w? : Option Window} {w : Window}
    (h : Window.step config n at_s w? = some w) :
    w.name = n ∧ w.count.toInt ≤ config.maxPerWindow.toInt := by
  unfold Window.step at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    have h63 : (Window.now config at_s w?).2 + 1 < 2 ^ 63 := by
      have := Int64.toInt_lt config.maxPerWindow; omega
    refine ⟨rfl, ?_⟩
    change (Int64.ofNat ((Window.now config at_s w?).2 + 1)).toInt ≤ config.maxPerWindow.toInt
    rw [Int64.toInt_ofNat_of_lt h63]; omega

/-- A failed log-in `FailedLogIns.step` counts is the visitor's, and, counted only while the
visitor is not locked out, keeps its window within `maxFailures`. -/
theorem FailedLogIns.step_bounded {config : Config} {key : String} {at_s : Int64}
    {r? : Option FailedLogIns} (hnot : FailedLogIns.locked config at_s r? = false) :
    (FailedLogIns.step config key at_s r?).visitor = key ∧
      (FailedLogIns.step config key at_s r?).count.toInt ≤ config.maxFailures.toInt := by
  unfold FailedLogIns.locked at hnot
  have hlt : (FailedLogIns.now config at_s r?).counted < config.maxFailures.toInt.toNat := by
    simpa using hnot
  have h63 : (FailedLogIns.now config at_s r?).counted + 1 < 2 ^ 63 := by
    have := Int64.toInt_lt config.maxFailures; omega
  refine ⟨rfl, ?_⟩
  change (Int64.ofNat ((FailedLogIns.now config at_s r?).counted + 1)).toInt ≤ config.maxFailures.toInt
  rw [Int64.toInt_ofNat_of_lt h63]; omega

/-- An upsert under a key the table holds adds no row. -/
theorem size_upsert_of_contains {K V : Type} [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (h : m.contains k = true) (v : V) : (m.upsert k v).size ≤ m.size := by
  have hlt := TableMap.size_delete_lt h
  have : (m.upsert k v).size = (m.delete k).size + 1 := by
    simp [TableMap.upsert, TableMap.size]
  omega

/-! ## Per-account isolation and inductive step predicate -/

/-- Every row not belonging to account `n` in the six tables of accounts, and every failed log-in
row but visitor `v`'s (`Visitor.key`; none for a command that is no log-in), is identical between
`db` and `db'`. Default proofs discharge untouched tables automatically when only one or two
tables are updated. -/
structure SameOthers (n : Name) (v : Option String) (db db' : RookeryDb) : Prop where
  members : ∀ k, k ≠ n → db'.members.get k = db.members.get k := by intro _ _; rfl
  posts : ∀ k, k.1 ≠ n → db'.posts.get k = db.posts.get k := by intro _ _; rfl
  follows : ∀ k, k.1 ≠ n → db'.follows.get k = db.follows.get k := by intro _ _; rfl
  windows : ∀ k, k ≠ n → db'.windows.get k = db.windows.get k := by intro _ _; rfl
  failures : ∀ k, some k ≠ v → db'.failures.get k = db.failures.get k := by intro _ _; rfl
  apiKeys : ∀ k, (∀ seq, k ≠ keyOf n seq) → db'.apiKeys.get k = db.apiKeys.get k := by intro _ _; rfl
  sessionsFwd : ∀ sid r, db.sessions.get sid = some r → r.user ≠ n.val → db'.sessions.get sid = some r := by
    intro _ _ h _; exact h
  sessionsBwd : ∀ sid r', db'.sessions.get sid = some r' → r'.user ≠ n.val → db.sessions.get sid = some r' := by
    intro _ _ h _; exact h

/-- The failed log-in row a command may change: its visitor's, for a log-in, and none for any
other command. -/
def _root_.Rookery.Op.visitor? {β : Type} : Op β → Option String
  | .logIn _ v _ => some v.key
  | _ => none

/-- Combined inductive postcondition for any transaction made as account `n` (from visitor `v`,
for a log-in): preserves `Valid`, never removes an existing member, and leaves every other
account's rows, and every other visitor's, unchanged. -/
def StepOk (n : Name) (v : Option String) (db db' : RookeryDb) : Prop :=
  Valid.Get config db' ∧
  (∀ a, (db.members.get a).isSome = true → (db'.members.get a).isSome = true) ∧
  SameOthers n v db db'

private theorem sameOthers_refl (n : Name) (v : Option String) (db : RookeryDb) :
    SameOthers n v db db := {}

private theorem sameOthers_trans {n : Name} {v : Option String} {a b c : RookeryDb}
    (h₁ : SameOthers n v a b) (h₂ : SameOthers n v b c) : SameOthers n v a c where
  members k hk := (h₂.members k hk).trans (h₁.members k hk)
  posts k hk := (h₂.posts k hk).trans (h₁.posts k hk)
  follows k hk := (h₂.follows k hk).trans (h₁.follows k hk)
  windows k hk := (h₂.windows k hk).trans (h₁.windows k hk)
  failures k hk := (h₂.failures k hk).trans (h₁.failures k hk)
  apiKeys k hk := (h₂.apiKeys k hk).trans (h₁.apiKeys k hk)
  sessionsFwd sid r ha hne := h₂.sessionsFwd sid r (h₁.sessionsFwd sid r ha hne) hne
  sessionsBwd sid r' hc hne := h₁.sessionsBwd sid r' (h₂.sessionsBwd sid r' hc hne) hne

theorem stepOk_refl {config} (n : Name) {v : Option String} {db : RookeryDb}
    (h : Valid.Get config db) : StepOk config n v db db := ⟨h, fun _ ha => ha, sameOthers_refl n v db⟩

theorem stepOk_trans {config} {n : Name} {v : Option String} {a b c : RookeryDb}
    (h₁ : StepOk config n v a b) (h₂ : StepOk config n v b c) : StepOk config n v a c :=
  ⟨h₂.1, fun x hx => h₂.2.1 x (h₁.2.1 x hx), sameOthers_trans h₁.2.2 h₂.2.2⟩

theorem wp_stepOk_bind {config} {n : Name} {v : Option String} {α β : Type}
    {t : TxnM RookeryDb RookeryError α} {f : α → TxnM RookeryDb RookeryError β} {m : Moment} {db : RookeryDb}
    (ht : t.wp (fun _ db₁ => StepOk config n v db db₁) m db)
    (hf : ∀ a db₁, StepOk config n v db db₁ → (f a).wp (fun _ db₂ => StepOk config n v db₁ db₂) m db₁) :
    (t >>= f).wp (fun _ db₂ => StepOk config n v db db₂) m db := by
  rw [DbM.bind_eq, DbM.wp_bind]
  exact DbM.wp_mono ht fun a db₁ h₁ => DbM.wp_mono (hf a db₁ h₁) fun _ _ h₂ => stepOk_trans h₁ h₂

/-- The checks the tests run (`invariants`) are `Valid` and `LastKeys`, part by part: a part
dropped from the list, or one more, breaks this. -/
theorem valid_iff_invariants (db : RookeryDb) :
    Valid config db ∧ LastKeys db ↔ ∀ i ∈ invariants config, i.holds db := by
  simp [invariants, Valid, Bounded, and_assoc]

end Rookery
