import Lanes.Proofs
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
  ⟨⟨TableMap.every_empty _, TableMap.every_empty _, Nat.zero_le _⟩, TableMap.every_empty _,
    TableMap.every_empty _, nofun, nofun⟩

/-- Every command keeps `Valid`. -/
theorem cmd_preserves : CmdPreserves (cmdHandler config).run (Valid config) :=
  fun c m _ h => DbM.wp_mono (cmd_stepOk config c m ((valid_iff_get config _).mp h))
    fun _ _ hok => (valid_iff_get config _).mpr hok.1

/-- **A command changes only its account's rows.** A command that commits leaves every other
account's rows as they were, in the six tables of accounts, and every failed log-in row but its
visitor's when it is a log-in, and every one when it is not. -/
theorem others_kept {β : Type} (c : Cmd β) (m : Moment) (ids : Nat → Int64) (i i' : Nat)
    {db db' : RookeryDb} {r : β} (hvalid : Valid config db)
    (hrun : ((cmdHandler config).run c).run m ids i db = .ok (r, db', i')) :
    SameOthers c.name c.op.visitor? db db' :=
  (DbM.wp_sound _ _ _ _ (cmd_stepOk config c m ((valid_iff_get config _).mp hvalid)) ids i r db' i'
    hrun).2.2

/-- Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`. -/
theorem logIn_against (at_s : Int64) (n : Name) (visitor : Visitor) (checked : Checked) (m : Moment)
    (ids : Nat → Int64) (i i' : Nat) {db db' : RookeryDb} {r : LogInResult}
    (hrun : (logInTxn config at_s n visitor checked).run m ids i db = .ok (r, db', i')) :
    (db.members.get n).map (·.hash) = checked.stored := by
  have hwp : (logInTxn config at_s n visitor checked).wp
      (fun _ _ => (db.members.get n).map (·.hash) = checked.stored) m db := by
    unfold logInTxn memberWithTxn; db_wp; intro heq
    have hheq : (db.members.get n).map (·.hash) = checked.stored := by
      simpa [RookeryDb.membersRef_getMap] using heq
    exact ⟨fun _ => hheq, fun _ =>
      ⟨fun _ => hheq, fun _ => DbM.wp_mono (DbM.wp_true _ m db) fun _ _ _ => hheq⟩⟩
  exact DbM.wp_sound _ _ _ _ hwp ids i r db' i' hrun

/-- **A visitor locked out is refused.** A log-in from a visitor whose window holds
`maxFailures` failures at `at_s` (`FailedLogIns.locked`) that commits answers `.refused .locked`
and writes nothing, whatever the password and the account: the lock is the visitor's, not the
account's. -/
theorem logIn_locked (at_s : Int64) (n : Name) (visitor : Visitor) (checked : Checked) (m : Moment)
    {db : RookeryDb} (hlocked : FailedLogIns.locked config at_s (db.failures.get visitor.key) = true) :
    (logInTxn config at_s n visitor checked).wp
      (fun res db' => res = .refused .locked ∧ db' = db) m db := by
  unfold logInTxn memberWithTxn
  db_wp
  exact fun _ h => absurd hlocked h

/-- **A right password counts nothing and clears nothing.** A log-in whose password was right
that commits a session leaves every row of the failures table as it was, so that a visitor who
logs in to an account of its own between guesses at another's keeps its count. -/
theorem logIn_right_keeps_failures (at_s : Int64) (n : Name) (visitor : Visitor)
    (stored : PasswordHash) (rehash : Option PasswordHash) (m : Moment) {db : RookeryDb}
    (hvalid : Valid config db) :
    (logInTxn config at_s n visitor (.right stored rehash)).wp
      (fun res db' => (res matches .loggedIn _) = true → ∀ k, db'.failures.get k = db.failures.get k)
      m db := by
  have h := (valid_iff_get config db).mp hvalid
  unfold logInTxn memberWithTxn
  db_wp
  intro _ _ _
  have post : ∀ (a : LogInResult) d, StepOk config n none db d →
      (match a with | .loggedIn _ => true | _ => false) = true →
        ∀ k, d.failures.get k = db.failures.get k :=
    fun _ _ hs _ k => hs.2.2.failures k nofun
  cases hg : db.members.get n with
  | none => db_wp; simp
  | some mem =>
    have hname : mem.name = n := h.2.2.2.1 n mem hg
    cases rehash with
    | none =>
      exact DbM.wp_mono (wp_stepOk_bind (openSessionTxn_stepOk at_s n m h) fun _ _ h₂ => by
        db_wp; exact stepOk_refl n h₂.1) post
    | some hash =>
      exact DbM.wp_mono (wp_stepOk_bind (by db_wp; exact members_replace_stepOk h { mem with hash } hname)
        fun _ _ h₂ => wp_stepOk_bind (openSessionTxn_stepOk at_s n m h₂.1) fun _ _ h₃ => by
          db_wp; exact stepOk_refl n h₃.1) post

/-- The prune of failed log-ins keeps `Valid`: it only takes rows off. -/
theorem pruneFailures_preserves (cutoff_ms : Int64) :
    (pruneFailures cutoff_ms).Preserves (Valid config) := by
  intro m db hv
  have h := (valid_iff_get config db).mp hv
  unfold pruneFailures
  db_wp
  refine (valid_iff_get config _).mpr ⟨⟨h.1.1, fun u r hr => h.1.2.1 u r (TableMap.get_deleteWhere_mem hr).1,
    Nat.le_trans (List.length_filter_le _ _) h.1.2.2⟩, h.2⟩

/-- **The prune takes off exactly the windows begun before its cutoff**: a visitor's row stays when
its window began at the cutoff's second or after, and every other table is as it was. -/
theorem pruneFailures_takes (cutoff_ms : Int64) {m : Moment} {db : RookeryDb} :
    (pruneFailures cutoff_ms).wpTotal (fun _ db' =>
      (∀ k, db'.failures.get k =
        (db.failures.get k).filter fun r => !decide (r.start_s < cutoff_ms / 1000)) ∧
      { db' with failures := db.failures } = db) m db := by
  unfold pruneFailures
  db_wp
  intro k
  rw [TableMap.get_deleteWhere_snd]
  cases db.failures.get k with
  | none => rfl
  | some r =>
    show (if decide (r.start_s < cutoff_ms / 1000) = true then none else some r) =
      Option.filter (fun r => !decide (r.start_s < cutoff_ms / 1000)) (some r)
    by_cases h : r.start_s < cutoff_ms / 1000 <;> simp [h, Option.filter]

/-- The prune of ended sessions keeps `Valid`: it only takes rows off. -/
theorem pruneSessions_preserves (cutoff_s : Int64) :
    (Auth.Rows.Sessions.pruneBefore (E := RookeryError) RookeryDb.sessionsRef cutoff_s).Preserves
      (Valid config) := by
  intro m db hv
  have h := (valid_iff_get config db).mp hv
  apply DbM.wpTotal_implies_wp
  rw [Auth.Rows.Sessions.wpTotal_pruneBefore RookeryDb.sessionsRef cutoff_s]
  refine (valid_iff_get config _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k s hs => ?_⟩
  have hs' : ((RookeryDb.sessionsRef.getMap db).deleteWhere
      fun r => decide (r.started_s < cutoff_s)).2.get k = some s := hs
  exact h.2.2.2.2 k s (TableMap.get_deleteWhere_mem hs').1

/-- **The session prune takes off exactly the sessions begun before `cutoff_s`**, leaving every
other table as it was. -/
theorem pruneSessions_takes (cutoff_s : Int64) {m : Moment} {db : RookeryDb} :
    (Auth.Rows.Sessions.pruneBefore (E := RookeryError) RookeryDb.sessionsRef cutoff_s).wpTotal
      (fun _ db' =>
        (∀ k, db'.sessions.get k =
          (db.sessions.get k).filter fun r => !decide (r.started_s < cutoff_s)) ∧
        { db' with sessions := db.sessions } = db) m db := by
  rw [Auth.Rows.Sessions.wpTotal_pruneBefore RookeryDb.sessionsRef cutoff_s]
  refine ⟨fun k => ?_, rfl⟩
  show ((db.sessions.deleteWhere fun r => decide (r.started_s < cutoff_s)).2.get k) = _
  rw [TableMap.get_deleteWhere_snd]
  cases db.sessions.get k with
  | none => rfl
  | some r => by_cases h : r.started_s < cutoff_s <;> simp [h, Option.filter]

/-- **Ended sessions are pruned**: `writes` holds the library's prune of the sessions begun before
its cutoff, kept `Config.session_s`, past which a session lets no one in
(`Auth.Rows.Sessions.pruneBefore_takes_ended`). -/
theorem writes_prunes_sessions :
    ∃ p ∈ (writes config).prunes, p.retention_ms = config.session_s * 1000 ∧
      ∀ cutoff_ms, p.run cutoff_ms =
        Auth.Rows.Sessions.pruneBefore RookeryDb.sessionsRef (cutoff_ms / 1000) :=
  ⟨Auth.Rows.Sessions.pruneTask config.sessions RookeryDb.sessionsRef, by simp [writes], rfl,
    fun _ => rfl⟩

/-- Everything rookery writes with keeps `Valid`: its commands and its prunes. -/
theorem writes_preserves : (writes config).Preserves (Valid config) where
  commands := cmd_preserves config
  workers := fun _ h => nomatch h
  prunes := fun p hp => by
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fun cutoff => pruneFailures_preserves config cutoff
    · exact fun cutoff => pruneSessions_preserves config (cutoff / 1000)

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
replay is covered: a replay after other commits, even with the key's row unchanged, is not, and
once a later `seq` acts, this one's key is dropped and `apiTxn` refuses it as stale. -/
theorem api_again (at_s at_s' : Int64) (n : Name) (mem mem' : Member) (seq : Seq)
    (op : Action) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : ActReply}
    (h : (apiChangeTxn config at_s n mem seq op).run m ids i db = .ok (rem, db', i')) :
    (apiChangeTxn config at_s' n mem' seq op).run m' ids' i₂ db' = .ok (rem, db', i₂) := by
  unfold apiChangeTxn at h ⊢
  exact RookeryDb.apiKeysKeys.once_replay (keyOf n seq) op.text _ _ RookeryError.reusedSeq RookeryError.reusedSeq m m'
    ids ids' i i' i₂ h

/-- Idempotency key reuse rejection: running `apiChangeTxn` under a committed `(n, seq)` for an
action `op'` with `op'.text ≠ op.text` aborts with `.reusedSeq`. -/
theorem api_reused (at_s at_s' : Int64) (n : Name) (mem mem' : Member) (seq : Seq)
    (op op' : Action) (hne : op'.text ≠ op.text)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : ActReply}
    (h : (apiChangeTxn config at_s n mem seq op).run m ids i db = .ok (rem, db', i')) :
    (apiChangeTxn config at_s' n mem' seq op').run m' ids' i₂ db' = .error .reusedSeq := by
  unfold apiChangeTxn at h ⊢
  exact RookeryDb.apiKeysKeys.once_mismatch (keyOf n seq) op.text op'.text hne _ _ RookeryError.reusedSeq RookeryError.reusedSeq
    m m' ids ids' i i' i₂ h

/-! ## Whole-program SQL simulation (`App.Writes.Always`) -/

/-- **`Valid` always holds.** Every raw database the store reaches, running as SQL any transaction
rookery writes with (`writes`), with retries, aborts, commits not answered and crashes, stores a
`Valid` `RookeryDb`: windows and failed log-ins within their bounds, posts and follows naming
accounts, and `members` and `sessions` keyed by their rows. -/
theorem valid_always : (writes config).Always (Valid config) :=
  App.Writes.always RookeryDb.stores_empty (first_keeps config)
    (writes_preserves config)

end Rookery
