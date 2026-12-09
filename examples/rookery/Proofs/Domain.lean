import Rookery.Domain
import Lanes.Proofs

/-! # Rookery's commands: each changes only its account's rows and keeps `Valid`, in every run of the store and as SQL -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

instance : apiKeysCodec.payload.Lawful := by unfold apiKeysCodec; infer_instance

variable (config : Config)

/-- The checks test `Valid` part by part: it holds exactly when each of `invariants` does. -/
theorem valid_iff_invariants (db : RookeryDb) :
    Valid config db ↔ ∀ i ∈ invariants config, i.holds db := by
  simp [invariants, Valid, Bounded, and_assoc]

/-! ## Per-account isolation and inductive step predicate -/

/-- Every row not belonging to account `n` in the six per-account tables is identical between `db`
and `db'`. -/
def SameOthers (n : String) (db db' : RookeryDb) : Prop :=
  (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
  (∀ k, k.1 ≠ n → db'.posts.get k = db.posts.get k) ∧
  (∀ k, k.1 ≠ n → db'.follows.get k = db.follows.get k) ∧
  (∀ k, k ≠ n → db'.windows.get k = db.windows.get k) ∧
  (∀ k, k ≠ n → db'.failures.get k = db.failures.get k) ∧
  (∀ k, (∀ seq, k ≠ keyOf n seq) → db'.apiKeys.get k = db.apiKeys.get k)

/-- Combined inductive postcondition for any transaction made as account `n`: preserves `Valid`,
never removes an existing member, and leaves every other account's rows unchanged. -/
def StepOk (n : String) (db db' : RookeryDb) : Prop :=
  Valid config db' ∧
  (∀ a, (db.members.get a).isSome = true → (db'.members.get a).isSome = true) ∧
  SameOthers n db db'

private theorem sameOthers_refl (n : String) (db : RookeryDb) : SameOthers n db db :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem sameOthers_trans {n : String} {a b c : RookeryDb}
    (h₁ : SameOthers n a b) (h₂ : SameOthers n b c) : SameOthers n a c :=
  ⟨fun k hk => (h₂.1 k hk).trans (h₁.1 k hk), fun k hk => (h₂.2.1 k hk).trans (h₁.2.1 k hk),
   fun k hk => (h₂.2.2.1 k hk).trans (h₁.2.2.1 k hk), fun k hk => (h₂.2.2.2.1 k hk).trans (h₁.2.2.2.1 k hk),
   fun k hk => (h₂.2.2.2.2.1 k hk).trans (h₁.2.2.2.2.1 k hk),
   fun k hk => (h₂.2.2.2.2.2 k hk).trans (h₁.2.2.2.2.2 k hk)⟩

private theorem stepOk_refl {config} (n : String) {db : RookeryDb} (h : Valid config db) :
    StepOk config n db db := ⟨h, fun _ ha => ha, sameOthers_refl n db⟩

private theorem stepOk_trans {config} {n : String} {a b c : RookeryDb}
    (h₁ : StepOk config n a b) (h₂ : StepOk config n b c) : StepOk config n a c :=
  ⟨h₂.1, fun x hx => h₂.2.1 x (h₁.2.1 x hx), sameOthers_trans h₁.2.2 h₂.2.2⟩

private theorem wp_stepOk_bind {config} {n : String} {α β : Type}
    {t : TxnM RookeryDb RookeryError α} {f : α → TxnM RookeryDb RookeryError β} {m : Moment} {db : RookeryDb}
    (ht : t.wp (fun _ db₁ => StepOk config n db db₁) m db)
    (hf : ∀ a db₁, StepOk config n db db₁ → (f a).wp (fun _ db₂ => StepOk config n db₁ db₂) m db₁) :
    (t >>= f).wp (fun _ db₂ => StepOk config n db db₂) m db := by
  rw [DbM.bind_eq, DbM.wp_bind]
  exact DbM.wp_mono ht fun a db₁ h₁ => DbM.wp_mono (hf a db₁ h₁) fun _ _ h₂ => stepOk_trans h₁ h₂

private theorem wp_stepOk_of_query {config} (n : String) {α : Type} (q : QueryM RookeryDb RookeryError α)
    {m : Moment} {db : RookeryDb} (h : Valid config db) :
    (DbM.liftQuery q).wp (fun _ db' => StepOk config n db db') m db := by
  db_wp; exact QueryM.preserves_all q (StepOk config n db) m db (stepOk_refl n h)

/-! ## Atomic table-write `StepOk` lemmas -/

private theorem members_keyOf (v : Member) : RookeryDb.membersRef.codec.keyOf v = v.name := rfl
private theorem posts_keyOf (p : Post) : RookeryDb.postsRef.codec.keyOf p = (p.author, p.id) := rfl
private theorem follows_keyOf (f : Follow) : RookeryDb.followsRef.codec.keyOf f = (f.follower, f.followee) := rfl
private theorem windows_keyOf (w : Window) : RookeryDb.windowsRef.codec.keyOf w = w.name := rfl

private theorem stepOk_sessions {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (ms : TableMap Int64 Auth.Rows.SessionRow) : StepOk config n db (RookeryDb.sessionsRef.setMap db ms) :=
  ⟨h, fun _ ha => ha, sameOthers_refl n db⟩

private theorem members_grow_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (ms : TableMap String Member)
    (hgrow : ∀ a, (db.members.get a).isSome = true → (ms.get a).isSome = true)
    (hother : ∀ k, k ≠ n → ms.get k = db.members.get k)
    (hkeyed : ∀ k m, ms.get k = some m → m.name = k) :
    StepOk config n db (RookeryDb.membersRef.setMap db ms) :=
  ⟨⟨h.1, fun k p hp => hgrow p.author (h.2.1 k p hp),
    fun k f hf => ⟨hgrow f.follower (h.2.2.1 k f hf).1, hgrow f.followee (h.2.2.1 k f hf).2⟩,
    hkeyed⟩,
   hgrow, hother, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem members_replace_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (v : Member) (hv : v.name = n) :
    StepOk config n db (RookeryDb.membersRef.setMap db (db.members.update v.name (fun _ => v)).2) := by
  rw [hv]
  exact members_grow_stepOk h _
    (fun a ha => by
      rw [TableMap.get_update_snd]
      by_cases heq : a = n
      · subst heq; simp [ha]
      · simp [beq_eq_false_iff_ne.mpr heq, ha])
    (fun k hk => by rw [TableMap.get_update_snd]; simp [beq_eq_false_iff_ne.mpr hk])
    (fun k m hm => by
      rw [TableMap.get_update_snd] at hm
      by_cases heq : k = n
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hm
        cases hg : db.members.get k <;> simp [hg] at hm
        subst hm; exact hv
      · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hm
        exact h.2.2.2 k m hm)

private theorem failures_upsert_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (r : Auth.Rows.AttemptsRow) (hb : Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts) :
    StepOk config n db (RookeryDb.failuresRef.setMap db (db.failures.upsert n r)) := by
  refine ⟨⟨⟨h.1.1, fun u row hget => ?_⟩, h.2.1, h.2.2⟩, fun _ ha => ha,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  · simp only [RookeryDb.failuresRef_setMap] at hget; rw [TableMap.get_upsert] at hget
    by_cases heq : u = n
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; subst hget; exact hb
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hget; exact h.1.2 u row hget
  · intro k hk; simp only [RookeryDb.failuresRef_setMap]; rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hk]

private theorem apiKeys_delete_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db) (seq : Int64) :
    StepOk config n db (RookeryDb.apiKeysRef.setMap db (db.apiKeys.deleteReturning (keyOf n seq)).2) :=
  ⟨h, fun _ ha => ha, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun k hk => by simp only [RookeryDb.apiKeysRef_setMap]; rw [TableMap.get_deleteReturning_snd]; simp [beq_eq_false_iff_ne.mpr (hk seq)]⟩

private theorem apiKeys_insert_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (seq : Int64) (e : Keys.KeyEntry) (he : e.key = keyOf n seq) :
    StepOk config n db (RookeryDb.apiKeysRef.setMap db (db.apiKeys.insert e.key e).2) :=
  ⟨h, fun _ ha => ha, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun k hk => by simp only [RookeryDb.apiKeysRef_setMap]; rw [TableMap.get_insert_snd, he]; simp [beq_eq_false_iff_ne.mpr (hk seq)]⟩

/-! ## Session, auth, and social transaction preservation via `db_wp` -/

private theorem closeM_stepOk {config} (n : String) (sid : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (Auth.Rows.Sessions.closeM (E := RookeryError) RookeryDb.sessionsRef sid).wp (fun _ db' => StepOk config n db db') m db := by
  rw [Auth.Rows.Sessions.wp_closeM]; exact stepOk_sessions h _

private theorem acceptsM_stepOk {config} (n : String) (sid at_s : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (Auth.Rows.Sessions.acceptsM (E := RookeryError) config.sessions RookeryDb.sessionsRef sid at_s).wp
      (fun _ db' => StepOk config n db db') m db :=
  Auth.Rows.Sessions.wp_acceptsM config.sessions RookeryDb.sessionsRef sid at_s _ m db
    (fun _ => stepOk_refl n h)
    (fun _ _ _ => ⟨stepOk_refl n h, fun _ => stepOk_sessions h _⟩)
    (fun _ _ _ => stepOk_sessions h _)

private theorem sessionTxn_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (sessionTxn config at_s n sid).wp (fun _ db' => StepOk config n db db') m db :=
  wp_stepOk_bind (acceptsM_stepOk n sid at_s m h) fun _ _ h₁ => by db_wp; exact stepOk_refl n h₁.1

private theorem openSessionTxn_stepOk {config} (at_s : Int64) (n : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (openSessionTxn config at_s n).wp (fun _ db' => StepOk config n db db') m db := by
  unfold openSessionTxn; db_wp [Auth.Rows.Sessions.wp_openM, Auth.Rows.Sessions.ofUserM]; intro id _
  have h1 := stepOk_sessions (n := n) h
    (db.sessions.insert (RookeryDb.sessionsRef.codec.keyOf { id, user := n, started_s := at_s, used_s := at_s })
      { id, user := n, started_s := at_s, used_s := at_s }).2
  exact DbM.wp_forM _ _ (fun d => StepOk config n db d) m _ h1 fun s _ db' hstep =>
    DbM.wp_mono (closeM_stepOk n s.id m hstep.1) fun _ _ h₂ => stepOk_trans hstep h₂

private theorem signUpTxn_stepOk {config} (n hash : String) (bot : Bool) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (signUpTxn config n hash bot).wp (fun _ db' => StepOk config n db db') m db := by
  unfold signUpTxn
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, members_keyOf]
  intro _ _
  refine members_grow_stepOk (n := n) h _ (fun a ha => ?_)
    (fun k hk => by rw [TableMap.get_insert_snd]; simp [beq_eq_false_iff_ne.mpr hk])
    (fun k row hrow => ?_)
  · rw [TableMap.get_insert_snd]
    by_cases heq : a = n
    · subst heq; cases hg : db.members.get a with
      | none => simp [hg] at ha
      | some _ => simp only [beq_self_eq_true, ↓reduceIte]; split <;> simp
    · simp [beq_eq_false_iff_ne.mpr heq, ha]
  · rw [TableMap.get_insert_snd] at hrow
    by_cases heq : k = n
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hrow
      split at hrow
      · exact h.2.2.2 k row hrow
      · simp only [Option.some.injEq] at hrow; subst hrow; rfl
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, ite_self] at hrow
      exact h.2.2.2 k row hrow

private theorem logInTxn_stepOk {config} (at_s : Int64) (n : String) (checked : Checked) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (logInTxn config at_s n checked).wp (fun _ db' => StepOk config n db db') m db := by
  unfold logInTxn memberWithTxn
  db_wp [Auth.Rows.Failures.wp_lockedM, RookeryDb.membersRef_getMap, RookeryDb.failuresRef_getMap]; intro _
  cases hg : db.members.get n with
  | none => db_wp; exact stepOk_refl n h
  | some mem =>
    have hname : mem.name = n := h.2.2.2 n mem hg
    db_wp; intro _
    cases checked with
    | wrong _ =>
      have hfail : (Auth.Rows.Failures.failedM (E := RookeryError) config.failures RookeryDb.failuresRef n at_s).wp
          (fun _ d => StepOk config n db d) m db := by
        db_wp [Auth.Rows.Failures.wp_failedM, RookeryDb.failuresRef_getMap]
        exact failures_upsert_stepOk h _ (Auth.Rows.Failures.failRow_bounded config.failures n _ at_s)
      exact wp_stepOk_bind hfail fun _ _ h₁ => by db_wp; exact stepOk_refl n h₁.1
    | right _ rehash =>
      have hsuc : (Auth.Rows.Failures.succeededM (E := RookeryError) config.failures RookeryDb.failuresRef n at_s).wp
          (fun _ d => StepOk config n db d) m db := by
        db_wp [Auth.Rows.Failures.wp_succeededM, RookeryDb.failuresRef_getMap]
        let cur := ((db.failures.get n).map fun r => { r with user := n }).getD (Auth.Rows.AttemptsRow.of n {})
        let nxt := Auth.Rows.Failures.succeedRow config.failures n cur at_s
        have hkey : RookeryDb.failuresCodec.keyOf nxt = n := by
          change nxt.user = n; unfold nxt Auth.Rows.Failures.succeedRow; split <;> rfl
        split
        · simpa [cur, nxt, hkey] using failures_upsert_stepOk (n := n) h nxt
            (Auth.Rows.Failures.succeedRow_bounded config.failures n cur at_s)
        · exact stepOk_refl n h
      refine wp_stepOk_bind hsuc fun _ _ h₁ => ?_
      cases rehash with
      | none => exact wp_stepOk_bind (openSessionTxn_stepOk at_s n m h₁.1) fun _ _ h₂ => by db_wp; exact stepOk_refl n h₂.1
      | some hash =>
        exact wp_stepOk_bind (by db_wp; exact members_replace_stepOk h₁.1 { mem with hash } hname)
          fun _ _ h₂ => wp_stepOk_bind (openSessionTxn_stepOk at_s n m h₂.1) fun _ _ h₃ => by db_wp; exact stepOk_refl n h₃.1

private theorem postTxn_stepOk {config} (at_s : Int64) (n body : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (postTxn config at_s n body).wp (fun _ db' => StepOk config n db db') m db := by
  unfold postTxn
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.windowsRef_getMap, posts_keyOf, windows_keyOf]
  refine ⟨fun _ => stepOk_refl n h, fun hnotnone => ?_⟩
  have hmem : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hnotnone ⊢
  let w := (db.windows.get n).getD { name := n, start_s := at_s, count := 0 }
  let sc := if w.start_s.toInt + ↑config.window_s ≤ at_s.toInt then (at_s, 0) else (w.start_s, w.count.toInt.toNat)
  refine ⟨fun _ => stepOk_refl n h, fun hlt id _ => ?_⟩
  have hlt' : ¬ config.maxPerWindow.toInt.toNat ≤ sc.2 := hlt
  have hlt63 : sc.2 + 1 < 2 ^ 63 := by have := Int64.toInt_lt config.maxPerWindow; omega
  refine ⟨⟨⟨fun k row hw => ?_, h.1.2⟩, fun k p hp => ?_, h.2.2⟩, fun _ ha => ha,
          fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [RookeryDb.windowsRef_setMap, RookeryDb.postsRef_setMap] at hw; rw [TableMap.get_upsert] at hw
    by_cases hkeq : k = n
    · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hw; subst hw
      change (Int64.ofNat (sc.2 + 1)).toInt ≤ config.maxPerWindow.toInt
      rw [Int64.toInt_ofNat_of_lt hlt63]; omega
    · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hw; exact h.1.1 k row hw
  · simp only [RookeryDb.windowsRef_setMap, RookeryDb.postsRef_setMap, RookeryDb.postsRef_getMap] at hp
    rw [TableMap.get_insert_snd] at hp
    by_cases hkeq : k = (n, id)
    · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte] at hp; split at hp
      · exact h.2.1 (n, id) p hp
      · simp only [Option.some.injEq] at hp; subst hp; exact hmem
    · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hp; exact h.2.1 k p hp
  · simp only [RookeryDb.windowsRef_setMap, RookeryDb.postsRef_setMap, RookeryDb.postsRef_getMap]; rw [TableMap.get_insert_snd]
    simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, id) from fun heq => hk (congrArg Prod.fst heq))]
  · simp only [RookeryDb.windowsRef_setMap, RookeryDb.postsRef_setMap]; rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hk]

private theorem deleteTxn_stepOk {config} (n : String) (postId : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (deleteTxn n postId).wp (fun _ db' => StepOk config n db db') m db := by
  unfold deleteTxn; db_wp
  have hdel : StepOk config n db (RookeryDb.postsRef.setMap db (db.posts.deleteReturning (n, postId)).2) :=
    ⟨⟨h.1, fun k p hp => by
        simp only [RookeryDb.postsRef_setMap] at hp; rw [TableMap.get_deleteReturning_snd] at hp
        split at hp
        · cases hp
        · exact h.2.1 k p hp, h.2.2⟩,
     fun _ ha => ha, fun _ _ => rfl, fun k hk => by
       simp only [RookeryDb.postsRef_setMap]; rw [TableMap.get_deleteReturning_snd]
       simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, postId) from fun heq => hk (congrArg Prod.fst heq))],
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨fun _ => hdel, fun _ => hdel⟩

private theorem followTxn_stepOk {config} (n whom : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (followTxn n whom).wp (fun _ db' => StepOk config n db db') m db := by
  unfold followTxn; split
  · db_wp; exact stepOk_refl n h
  · db_wp [follows_keyOf]
    refine ⟨fun _ => stepOk_refl n h, fun _ => ⟨fun _ => stepOk_refl n h, fun hboth => ?_⟩⟩
    have hme : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hboth ⊢
    have hwh : (db.members.get whom).isSome = true := by cases hg : db.members.get whom <;> simp [hg] at hboth ⊢
    refine ⟨⟨h.1, h.2.1, fun k f hf => ?_, h.2.2.2⟩, fun _ ha => ha,
            fun _ _ => rfl, fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [RookeryDb.followsRef_setMap, RookeryDb.followsRef_getMap] at hf; rw [TableMap.get_insert_snd] at hf
      by_cases hkeq : k = (n, whom)
      · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte] at hf; split at hf
        · exact h.2.2.1 (n, whom) f hf
        · simp only [Option.some.injEq] at hf; subst hf; exact ⟨hme, hwh⟩
      · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hf; exact h.2.2.1 k f hf
    · simp only [RookeryDb.followsRef_setMap, RookeryDb.followsRef_getMap]; rw [TableMap.get_insert_snd]
      simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, whom) from fun heq => hk (congrArg Prod.fst heq))]

private theorem unfollowTxn_stepOk {config} (n whom : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (unfollowTxn n whom).wp (fun _ db' => StepOk config n db db') m db := by
  unfold unfollowTxn; db_wp
  exact ⟨⟨h.1, h.2.1, fun k f hf => by
      simp only [RookeryDb.followsRef_setMap] at hf; rw [TableMap.get_deleteReturning_snd] at hf
      split at hf
      · cases hf
      · exact h.2.2.1 k f hf, h.2.2.2⟩,
    fun _ ha => ha, fun _ _ => rfl, fun _ _ => rfl, fun k hk => by
      simp only [RookeryDb.followsRef_setMap]; rw [TableMap.get_deleteReturning_snd]
      simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, whom) from fun heq => hk (congrArg Prod.fst heq))],
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem actTxn_stepOk {config} (at_s : Int64) (n : String) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (actTxn config at_s n op).wp (fun _ db' => StepOk config n db db') m db := by
  cases op with
  | post body => exact postTxn_stepOk at_s n body.val m h
  | delete pid => exact deleteTxn_stepOk n pid m h
  | follow whom => exact followTxn_stepOk n whom.val m h
  | unfollow whom => exact unfollowTxn_stepOk n whom.val m h
  | timeline cursor? => unfold actTxn; rw [DbM.wp_map]; exact wp_stepOk_of_query n (timelineQuery config n cursor?) h

private theorem apiChangeTxn_stepOk {config} (at_s : Int64) (n : String) (mem : Member) (hname : mem.name = n)
    (seq : Int64) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (apiChangeTxn config at_s n mem seq op).wp (fun _ db' => StepOk config n db db') m db := by
  unfold apiChangeTxn
  refine apiKeysCodec.wp_onceM (keyOf n seq) op.text _ _ _ m db
    (fun _ _ _ _ _ => stepOk_refl n h) fun _ => ?_
  have hbody : (do
      let reply ← actTxn config at_s n op
      if mem.lastSeq < seq then
        RookeryDb.apiKeysRef.delete_ (keyOf n mem.lastSeq)
        RookeryDb.membersRef.replace_ { mem with lastSeq := seq }
      return reply : TxnM RookeryDb RookeryError ActReply).wp (fun _ d => StepOk config n db d) m db := by
    refine wp_stepOk_bind (actTxn_stepOk at_s n op m h) fun _ db₂ h₂ => ?_
    by_cases hlt : mem.lastSeq < seq
    · simp only [hlt, ↓reduceIte]
      refine wp_stepOk_bind (by db_wp; exact apiKeys_delete_stepOk h₂.1 mem.lastSeq)
        fun _ db₃ h₃ => wp_stepOk_bind (by db_wp; exact members_replace_stepOk h₃.1 { mem with lastSeq := seq } hname)
          fun _ _ h₄ => by db_wp; exact stepOk_refl n h₄.1
    · simp only [hlt, ↓reduceIte]; db_wp; exact stepOk_refl n h₂.1
  refine DbM.wp_mono hbody fun code db₁ h₁ _ _ => ?_
  rw [apiKeysCodec_ref, RookeryDb.apiKeysRef_getMap]
  exact stepOk_trans h₁ (apiKeys_insert_stepOk h₁.1 seq
    { key := keyOf n seq, requestHash := op.text, answer := apiKeysCodec.payload.encode code,
      created_at_ms := Int64.ofNat m.now_ms } rfl)

private theorem logOutTxn_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (logOutTxn config at_s n sid).wp (fun _ db' => StepOk config n db db') m db := by
  unfold logOutTxn
  refine wp_stepOk_bind (sessionTxn_stepOk at_s n sid m h) fun ok _ h₁ => ?_
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n h₁.1
  · simp only [↓reduceIte]
    exact wp_stepOk_bind (closeM_stepOk n sid m h₁.1) fun _ _ h₂ => by db_wp; exact stepOk_refl n h₂.1

private theorem newTokenTxn_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (newTokenTxn config at_s n sid).wp (fun _ db' => StepOk config n db db') m db := by
  unfold newTokenTxn
  refine wp_stepOk_bind (sessionTxn_stepOk at_s n sid m h) fun ok db₁ h₁ => ?_
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n h₁.1
  · simp only [↓reduceIte]; db_wp [RookeryDb.membersRef_getMap]
    cases hg : db₁.members.get n with
    | none => db_wp; exact stepOk_refl n h₁.1
    | some mem =>
      db_wp; exact members_replace_stepOk h₁.1 { mem with token := mem.token + 1 } (h₁.1.2.2.2 n mem hg)

private theorem webActTxn_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (op : Action)
    (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (webActTxn config at_s n sid op).wp (fun _ db' => StepOk config n db db') m db := by
  unfold webActTxn
  refine wp_stepOk_bind (sessionTxn_stepOk at_s n sid m h) fun ok _ h₁ => ?_
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n h₁.1
  · simp only [↓reduceIte]
    exact wp_stepOk_bind (actTxn_stepOk at_s n op m h₁.1) fun _ _ h₂ => by db_wp; exact stepOk_refl n h₂.1

private theorem apiTxn_stepOk {config} (at_s : Int64) (n : String) (token seq : Int64) (op : Action)
    (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (apiTxn config at_s n token seq op).wp (fun _ db' => StepOk config n db db') m db := by
  unfold apiTxn
  cases op with
  | timeline cursor? =>
    dsimp only; rw [DbM.wp_map]; exact wp_stepOk_of_query n (apiTimelineQuery config n token cursor?) h
  | post _ | delete _ | follow _ | unfollow _ =>
    dsimp only
    unfold bearerQuery
    db_wp [RookeryDb.membersRef_getMap]
    cases hg : db.members.get n with
    | none => trivial
    | some mem =>
      have hname : mem.name = n := h.2.2.2 n mem hg
      dsimp only [Option.filter]
      split
      · trivial
      · rename_i val heq
        split at heq
        · simp only [Option.some.injEq] at heq; subst heq
          split
          · trivial
          · exact apiChangeTxn_stepOk at_s n mem hname seq _ m h
        · cases heq

/-- Every command keeps `Valid`, removes no member, and changes only the rows of its account. -/
theorem cmd_stepOk {β : Type} (c : Cmd β) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    ((cmdHandler config).run c).wp (fun _ db' => StepOk config c.name.val db db') m db := by
  obtain ⟨n, op⟩ := c
  cases op with
  | signUp hash bot => exact signUpTxn_stepOk n.val hash bot m h
  | logIn at_s checked => exact logInTxn_stepOk at_s n.val checked m h
  | logOut at_s sid => exact logOutTxn_stepOk at_s n.val sid m h
  | newToken at_s sid => exact newTokenTxn_stepOk at_s n.val sid m h
  | web at_s sid action => exact webActTxn_stepOk at_s n.val sid action m h
  | api at_s token seq action => exact apiTxn_stepOk at_s n.val token seq action m h

/-! ## Headline domain theorems -/

theorem valid_empty : Valid config RookeryDb.empty :=
  ⟨⟨fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
    fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩,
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

/-- All-runs domain validity across `DbM.Store.spec`. -/
theorem valid_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => Valid config w.db) :=
  DbM.Store.invariant (valid_empty config) (cmdHandler_preserves_valid config)

/-- Bounds across all runs: `WindowsWithin` and `FailuresBounded`. -/
theorem bounded_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => Bounded config w.db) :=
  fun w hr => (valid_always config w hr).1

/-- Foreign-key invariant (`posts → members`): every post's author exists in `members`. -/
theorem postsForeignKey_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => PostsForeignKey w.db) :=
  fun w hr => (valid_always config w hr).2.1

/-- Foreign-key invariant (`follows → members`): both endpoints of every follow edge exist in `members`. -/
theorem followsForeignKey_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => FollowsForeignKey w.db) :=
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
  exact apiKeysCodec.onceM_replay (keyOf n seq) op.text _ _ RookeryError.reusedSeq RookeryError.reusedSeq m m'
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
  exact apiKeysCodec.onceM_mismatch (keyOf n seq) op.text op'.text hne _ _ RookeryError.reusedSeq RookeryError.reusedSeq
    m m' ids ids' i i' i₂ h

/-! ## Whole-program SQL simulation (`App.Spec.invariant_sql`) -/

/-- Every raw database the store reaches, running as SQL every transaction rookery writes with
(`spec`), stores a `Valid` `RookeryDb`. -/
theorem social_invariant_sql :
    (DbM.Store.sqlSpec (spec config).alphabet (Db.Db.empty RookeryDb.schema)).Invariant
      (fun w => ∃ s : RookeryDb, Tables.Rep s w.db ∧ Valid config s) :=
  App.Spec.invariant_sql RookeryDb.rep_empty (valid_empty config)
    (.of_commands rfl rfl (cmdHandler_preserves_valid config))

end Rookery
