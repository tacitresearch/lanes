import Rookery.Domain
import Lanes.Proofs

/-! What the proofs of rookery's commands say of a step: `StepOk` (keeps `Valid`, removes no member)
and `SameOthers` (every other account's rows unchanged), with the lemmas that chain them. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

instance : apiKeysCodec.payload.Lawful := by unfold apiKeysCodec; infer_instance

variable (config : Config)

/-- The checks test `Valid` part by part: it holds exactly when each of `invariants` does. -/
theorem valid_iff_invariants (db : RookeryDb) :
    Valid config db ↔ ∀ i ∈ invariants config, i.holds db := by
  simp [invariants, Valid, Bounded, and_assoc]

/-! ## Per-account isolation and inductive step predicate -/

/-- Every row not belonging to account `n` in all seven tables is identical between `db`
and `db'`. Default proofs discharge untouched tables automatically when only one or two tables
are updated. -/
structure SameOthers (n : String) (db db' : RookeryDb) : Prop where
  members : ∀ k, k ≠ n → db'.members.get k = db.members.get k := by intro _ _; rfl
  posts : ∀ k, k.1 ≠ n → db'.posts.get k = db.posts.get k := by intro _ _; rfl
  follows : ∀ k, k.1 ≠ n → db'.follows.get k = db.follows.get k := by intro _ _; rfl
  windows : ∀ k, k ≠ n → db'.windows.get k = db.windows.get k := by intro _ _; rfl
  failures : ∀ k, k ≠ n → db'.failures.get k = db.failures.get k := by intro _ _; rfl
  apiKeys : ∀ k, (∀ seq, k ≠ keyOf n seq) → db'.apiKeys.get k = db.apiKeys.get k := by intro _ _; rfl
  sessionsFwd : ∀ sid r, db.sessions.get sid = some r → r.user ≠ n → db'.sessions.get sid = some r := by
    intro _ _ h _; exact h
  sessionsBwd : ∀ sid r', db'.sessions.get sid = some r' → r'.user ≠ n → db.sessions.get sid = some r' := by
    intro _ _ h _; exact h

/-- Combined inductive postcondition for any transaction made as account `n`: preserves `Valid`,
never removes an existing member, and leaves every other account's rows unchanged. -/
def StepOk (n : String) (db db' : RookeryDb) : Prop :=
  Valid config db' ∧
  (∀ a, (db.members.get a).isSome = true → (db'.members.get a).isSome = true) ∧
  SameOthers n db db'

private theorem sameOthers_refl (n : String) (db : RookeryDb) : SameOthers n db db := {}

private theorem sameOthers_trans {n : String} {a b c : RookeryDb}
    (h₁ : SameOthers n a b) (h₂ : SameOthers n b c) : SameOthers n a c where
  members k hk := (h₂.members k hk).trans (h₁.members k hk)
  posts k hk := (h₂.posts k hk).trans (h₁.posts k hk)
  follows k hk := (h₂.follows k hk).trans (h₁.follows k hk)
  windows k hk := (h₂.windows k hk).trans (h₁.windows k hk)
  failures k hk := (h₂.failures k hk).trans (h₁.failures k hk)
  apiKeys k hk := (h₂.apiKeys k hk).trans (h₁.apiKeys k hk)
  sessionsFwd sid r ha hne := h₂.sessionsFwd sid r (h₁.sessionsFwd sid r ha hne) hne
  sessionsBwd sid r' hc hne := h₁.sessionsBwd sid r' (h₂.sessionsBwd sid r' hc hne) hne

theorem stepOk_refl {config} (n : String) {db : RookeryDb} (h : Valid config db) :
    StepOk config n db db := ⟨h, fun _ ha => ha, sameOthers_refl n db⟩

theorem stepOk_trans {config} {n : String} {a b c : RookeryDb}
    (h₁ : StepOk config n a b) (h₂ : StepOk config n b c) : StepOk config n a c :=
  ⟨h₂.1, fun x hx => h₂.2.1 x (h₁.2.1 x hx), sameOthers_trans h₁.2.2 h₂.2.2⟩

theorem wp_stepOk_bind {config} {n : String} {α β : Type}
    {t : TxnM RookeryDb RookeryError α} {f : α → TxnM RookeryDb RookeryError β} {m : Moment} {db : RookeryDb}
    (ht : t.wp (fun _ db₁ => StepOk config n db db₁) m db)
    (hf : ∀ a db₁, StepOk config n db db₁ → (f a).wp (fun _ db₂ => StepOk config n db₁ db₂) m db₁) :
    (t >>= f).wp (fun _ db₂ => StepOk config n db db₂) m db := by
  rw [DbM.bind_eq, DbM.wp_bind]
  exact DbM.wp_mono ht fun a db₁ h₁ => DbM.wp_mono (hf a db₁ h₁) fun _ _ h₂ => stepOk_trans h₁ h₂

/-! ## The keys of the tables -/

theorem members_keyOf (v : Member) : RookeryDb.membersRef.codec.keyOf v = v.name := rfl
theorem posts_keyOf (p : Post) : RookeryDb.postsRef.codec.keyOf p = (p.author, p.id) := rfl
theorem follows_keyOf (f : Follow) : RookeryDb.followsRef.codec.keyOf f = (f.follower, f.followee) := rfl
theorem windows_keyOf (w : Window) : RookeryDb.windowsRef.codec.keyOf w = w.name := rfl
theorem sessions_keyOf (s : Auth.Rows.SessionRow) : RookeryDb.sessionsRef.codec.keyOf s = s.id := rfl

end Rookery
