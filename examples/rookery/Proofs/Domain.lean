import Proofs.Steps

/-! # Rookery's commands keep `Valid` and change only their account's rows, in every database the
store reaches as SQL; a log-in commits against the hash it checked; an API change retried is
answered as recorded -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-! ## `Valid` in every database the store reaches -/

/-- The empty database, which rookery starts from, is `Valid`. -/
theorem first_keeps : Valid config RookeryDb.empty :=
  (valid_iff_get config _).mpr
    ⟨⟨fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
      fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩,
     fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
     fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
     fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
     fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩

/-- Every command keeps `Valid`. -/
theorem cmd_preserves : CmdPreserves (cmdHandler config).run (Valid config) :=
  fun c m _ h => DbM.wp_mono (cmd_stepOk config c m ((valid_iff_get config _).mp h))
    fun _ _ hok => (valid_iff_get config _).mpr hok.1

/-- **A command changes only its account's rows.** A command that commits leaves every other
account's rows as they were, in all seven tables. -/
theorem others_kept {β : Type} (c : Cmd β) (m : Moment) (ids : Nat → Int64) (i i' : Nat)
    {db db' : RookeryDb} {r : β} (hvalid : Valid config db)
    (hrun : ((cmdHandler config).run c).run m ids i db = .ok (r, db', i')) :
    SameOthers c.name db db' :=
  (DbM.wp_sound _ _ _ _ (cmd_stepOk config c m ((valid_iff_get config _).mp hvalid)) ids i r db' i'
    hrun).2.2

/-- Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`. -/
theorem logIn_against (at_s : Int64) (n : Name) (checked : Checked) (m : Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : RookeryDb} {r : LogInResult}
    (hrun : (logInTxn config at_s n checked).run m ids i db = .ok (r, db', i')) :
    (db.members.get n).map (·.hash) = checked.stored := by
  have hwp : (logInTxn config at_s n checked).wp (fun _ _ => (db.members.get n).map (·.hash) = checked.stored) m db := by
    unfold logInTxn memberWithTxn; db_wp; intro heq
    exact DbM.wp_mono (DbM.wp_true _ m db) fun _ _ _ => by simpa [RookeryDb.membersRef_getMap] using heq
  exact DbM.wp_sound _ _ _ _ hwp ids i r db' i' hrun

/-- A sign-up that commits leaves each member row as it was or with the hash it was given. -/
theorem signUp_hash (n : Name) (hash : PasswordHash) (kind : Kind) (m : Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : RookeryDb} {r : SignUpReply}
    (hrun : (signUpTxn config n hash kind).run m ids i db = .ok (r, db', i')) :
    ∀ k row, db'.members.get k = some row → db.members.get k = some row ∨ row.hash = hash := by
  have hwp : (signUpTxn config n hash kind).wp (fun _ db' => ∀ k row, db'.members.get k = some row →
      db.members.get k = some row ∨ row.hash = hash) m db := by
    unfold signUpTxn
    db_wp
    refine ⟨fun _ _ _ h => .inl h, fun _ => ⟨fun _ _ _ h => .inl h, fun _ k row hget => ?_⟩⟩
    rw [TableMap.get_insert_snd] at hget
    by_cases hk : k = n
    · subst hk; simp only [beq_self_eq_true, ↓reduceIte] at hget
      split at hget
      · exact .inl hget
      · simp only [Option.some.injEq] at hget; subst hget; exact .inr rfl
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte, ite_self] at hget
      exact .inl hget
  exact DbM.wp_sound _ _ _ _ hwp ids i r db' i' hrun

/-- Idempotent API replay: replaying a committed `apiChangeTxn` for `(n, seq, op)` on the database
that commit left (`db'`) returns the recorded answer without modifying it. Only that immediate
replay is covered: a replay after other commits, even with the key's row unchanged, is not. -/
theorem api_again (at_s at_s' : Int64) (n : Name) (mem mem' : Member) (seq : Int64)
    (op : Action) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : ActReply}
    (h : (apiChangeTxn config at_s n mem seq op).run m ids i db = .ok (rem, db', i')) :
    (apiChangeTxn config at_s' n mem' seq op).run m' ids' i₂ db' = .ok (rem, db', i₂) := by
  unfold apiChangeTxn at h ⊢
  exact apiKeysCodec.once_replay (keyOf n seq) op.text _ _ RookeryError.reusedSeq RookeryError.reusedSeq m m'
    ids ids' i i' i₂ h

/-- Idempotency key reuse rejection: running `apiChangeTxn` under a committed `(n, seq)` for an
action `op'` with `op'.text ≠ op.text` aborts with `.reusedSeq`. -/
theorem api_reused (at_s at_s' : Int64) (n : Name) (mem mem' : Member) (seq : Int64)
    (op op' : Action) (hne : op'.text ≠ op.text)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : ActReply}
    (h : (apiChangeTxn config at_s n mem seq op).run m ids i db = .ok (rem, db', i')) :
    (apiChangeTxn config at_s' n mem' seq op').run m' ids' i₂ db' = .error .reusedSeq := by
  unfold apiChangeTxn at h ⊢
  exact apiKeysCodec.once_mismatch (keyOf n seq) op.text op'.text hne _ _ RookeryError.reusedSeq RookeryError.reusedSeq
    m m' ids ids' i i' i₂ h

/-! ## Whole-program SQL simulation (`App.Writes.Always`) -/

/-- **`Valid` always holds.** Every raw database the store reaches, running as SQL any transaction
rookery writes with (`writes`), with retries, aborts, commits not answered and crashes, stores a
`Valid` `RookeryDb`: windows and failed log-ins within their bounds, posts and follows naming
accounts, and `members` and `sessions` keyed by their rows. -/
theorem valid_always : (writes config).Always (Valid config) :=
  App.Writes.always RookeryDb.stores_empty (first_keeps config)
    (.of_commands rfl rfl (cmd_preserves config))

end Rookery
