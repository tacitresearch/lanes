import Proofs.Steps

/-! Rookery's commands keep `Valid` and change only their account's rows, in every run of the store and as SQL. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-! ## Headline domain theorems -/

theorem valid_empty : Valid config RookeryDb.empty :=
  ⟨⟨fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
    fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩,
   fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩

theorem cmdHandler_preserves_valid : CmdPreserves (cmdHandler config).run (Valid config) :=
  fun c m _ h => DbM.wp_mono (cmd_stepOk config c m h) fun _ _ hok => hok.1

/-- A command that commits leaves every other account's rows as they were. -/
theorem others_kept {β : Type} (c : Cmd β) (m : Moment) (ids : Nat → Int64) (i i' : Nat)
    {db db' : RookeryDb} {r : β} (hvalid : Valid config db)
    (hrun : ((cmdHandler config).run c).run m ids i db = .ok (r, db', i')) :
    SameOthers c.name.val db db' :=
  (DbM.wp_sound _ _ _ _ (cmd_stepOk config c m hvalid) ids i r db' i' hrun).2.2

/-- All-runs domain validity across `DbM.Semantics.spec`. -/
theorem valid_always : (DbM.Semantics.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => Valid config w.db) :=
  DbM.Semantics.invariant (valid_empty config) (cmdHandler_preserves_valid config)

/-- Bounds across all runs: `WindowsWithin` and `FailuresBounded`. -/
theorem bounded_always : (DbM.Semantics.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => Bounded config w.db) :=
  fun w hr => (valid_always config w hr).1

/-- Foreign-key invariant (`posts → members`): every post's author exists in `members`. -/
theorem postsForeignKey_always : (DbM.Semantics.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => PostsForeignKey w.db) :=
  fun w hr => (valid_always config w hr).2.1

/-- Foreign-key invariant (`follows → members`): both endpoints of every follow edge exist in `members`. -/
theorem followsForeignKey_always : (DbM.Semantics.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => FollowsForeignKey w.db) :=
  fun w hr => (valid_always config w hr).2.2.1

/-- Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`. -/
theorem logIn_against (at_s : Int64) (n : String) (checked : Checked) (m : Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : RookeryDb} {r : LogInResult}
    (hrun : (logInTxn config at_s n checked).run m ids i db = .ok (r, db', i')) :
    (db.members.get n).map (·.hash) = checked.stored := by
  have hwp : (logInTxn config at_s n checked).wp (fun _ _ => (db.members.get n).map (·.hash) = checked.stored) m db := by
    unfold logInTxn memberWithTxn; db_wp; intro heq
    exact DbM.wp_mono (DbM.wp_true _ m db) fun _ _ _ => by simpa [RookeryDb.membersRef_getMap] using heq
  exact DbM.wp_sound _ _ _ _ hwp ids i r db' i' hrun

/-- A sign-up that commits leaves each member row as it was or with the hash it was given. -/
theorem signUp_hash (n hash : String) (bot : Bool) (m : Moment) (ids : Nat → Int64) (i i' : Nat)
    {db db' : RookeryDb} (hrun : (signUpTxn config n hash bot).run m ids i db = .ok ((), db', i')) :
    ∀ k row, db'.members.get k = some row → db.members.get k = some row ∨ row.hash = hash := by
  have hwp : (signUpTxn config n hash bot).wp (fun _ db' => ∀ k row, db'.members.get k = some row →
      db.members.get k = some row ∨ row.hash = hash) m db := by
    unfold signUpTxn
    db_wp [wp_discard, RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, members_keyOf]
    intro _ _ k row hget
    rw [TableMap.get_insert_snd] at hget
    by_cases hk : k = n
    · subst hk; simp only [beq_self_eq_true, ↓reduceIte] at hget
      split at hget
      · exact .inl hget
      · simp only [Option.some.injEq] at hget; subst hget; exact .inr rfl
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte, ite_self] at hget
      exact .inl hget
  exact DbM.wp_sound _ _ _ _ hwp ids i () db' i' hrun

/-- Idempotent API replay: replaying a committed `apiChangeTxn` for `(n, seq, op)` returns the
recorded answer without modifying `db'`. -/
theorem api_again (at_s at_s' : Int64) (n : String) (mem mem' : Member) (seq : Int64)
    (op : Action) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : ActReply}
    (h : (apiChangeTxn config at_s n mem seq op).run m ids i db = .ok (rem, db', i')) :
    (apiChangeTxn config at_s' n mem' seq op).run m' ids' i₂ db' = .ok (rem, db', i₂) := by
  unfold apiChangeTxn at h ⊢
  exact apiKeysCodec.once_replay (keyOf n seq) op.text _ _ RookeryError.reusedSeq RookeryError.reusedSeq m m'
    ids ids' i i' i₂ h

/-- Idempotency key reuse rejection: running `apiChangeTxn` under a committed `(n, seq)` for an
action `op'` with `op'.text ≠ op.text` aborts with `.reusedSeq`. -/
theorem api_reused (at_s at_s' : Int64) (n : String) (mem mem' : Member) (seq : Int64)
    (op op' : Action) (hne : op'.text ≠ op.text)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : ActReply}
    (h : (apiChangeTxn config at_s n mem seq op).run m ids i db = .ok (rem, db', i')) :
    (apiChangeTxn config at_s' n mem' seq op').run m' ids' i₂ db' = .error .reusedSeq := by
  unfold apiChangeTxn at h ⊢
  exact apiKeysCodec.once_mismatch (keyOf n seq) op.text op'.text hne _ _ RookeryError.reusedSeq RookeryError.reusedSeq
    m m' ids ids' i i' i₂ h

/-! ## Whole-program SQL simulation (`App.Spec.invariant_sql`) -/

/-- Every raw database the store reaches, running as SQL every transaction rookery writes with
(`spec`), stores a `Valid` `RookeryDb`. -/
theorem social_invariant_sql :
    (DbM.Semantics.sqlSpec (spec config).alphabet (Db.Sql.State.empty RookeryDb.schema)).Invariant
      (fun w => ∃ s : RookeryDb, DbState.Stores w.db s ∧ Valid config s) :=
  App.Spec.invariant_sql RookeryDb.stores_empty (valid_empty config)
    (.of_commands rfl rfl (cmdHandler_preserves_valid config))

end Rookery
